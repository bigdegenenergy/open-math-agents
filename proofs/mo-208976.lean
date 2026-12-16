import OMAStatements.S_mo_208976
import Mathlib.Analysis.CStarAlgebra.Matrix

open OMA.S_mo_208976

namespace OMA.P_mo_208976

open scoped Matrix.Norms.L2Operator

lemma absSq_sub_le (a b : Cpx) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (ha : Cpx.absSq a ≤ M * M) (hb : Cpx.absSq b ≤ K * K) :
    Cpx.absSq (Cpx.add a (Cpx.neg b)) ≤ (M + K) * (M + K) := by
  simp only [Cpx.absSq, Cpx.add, Cpx.neg] at *
  have h1 : (a.re * b.re + a.im * b.im) ^ 2 ≤ (M * K) ^ 2 := by
    have : (a.re * b.re + a.im * b.im) ^ 2
        ≤ (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) := by
      nlinarith [sq_nonneg (a.re * b.im - a.im * b.re)]
    calc _ ≤ _ := this
      _ ≤ (M * M) * (K * K) := mul_le_mul ha hb (by nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im]) (by positivity)
      _ = _ := by ring
  have h2 : -(M * K) ≤ a.re * b.re + a.im * b.im :=
    (abs_le_of_sq_le_sq' h1 (by positivity)).1
  nlinarith

lemma subNorm_unique {A : CStarAlgebra} {B : A.Carrier → Prop} {φ : A.Carrier → Cpx} {N N' : ℝ}
    (h : HasSubNorm A B φ N) (h' : HasSubNorm A B φ N') : N = N' :=
  le_antisymm (h.2.2 N' h'.1 h'.2.1) (h'.2.2 N h.1 h.2.1)

lemma subNorm_congr {A : CStarAlgebra} {B : A.Carrier → Prop} {f g : A.Carrier → Cpx} {N : ℝ}
    (hfg : ∀ x, B x → f x = g x) (h : HasSubNorm A B f N) : HasSubNorm A B g N :=
  ⟨h.1, fun x hx h1 => by rw [← hfg x hx]; exact h.2.1 x hx h1,
    fun M hM hb => h.2.2 M hM (fun x hx h1 => by rw [hfg x hx]; exact hb x hx h1)⟩

lemma subNorm_mono {A : CStarAlgebra} {B C : A.Carrier → Prop} {φ : A.Carrier → Cpx} {N : ℝ}
    (hBC : ∀ x, B x → C x) (hB : HasSubNorm A B φ N) (hN : HasNorm A φ N) :
    HasSubNorm A C φ N :=
  ⟨hN.1, fun x _ h1 => hN.2.1 x h1, fun M hM hb => hB.2.2 M hM (fun x hx h1 => hb x (hBC x hx) h1)⟩

lemma hasNorm_toSub {A : CStarAlgebra} {φ : A.Carrier → Cpx} {N : ℝ} (h : HasNorm A φ N) :
    HasSubNorm A (fun _ => True) φ N :=
  ⟨h.1, fun x _ h1 => h.2.1 x h1, fun M hM hb => h.2.2 M hM (fun x h1 => hb x trivial h1)⟩

lemma hasNorm_ofSub {A : CStarAlgebra} {φ : A.Carrier → Cpx} {N : ℝ}
    (h : HasSubNorm A (fun _ => True) φ N) : HasNorm A φ N :=
  ⟨h.1, fun x h1 => h.2.1 x trivial h1, fun M hM hb => h.2.2 M hM (fun x _ h1 => hb x h1)⟩

lemma decomp_toOn {A : CStarAlgebra} {φ p m : A.Carrier → Cpx} {N Np Nm : ℝ}
    (h : IsJordanDecomp A φ p m N Np Nm) : IsJordanDecompOn A (fun _ => True) φ p m N Np Nm := by
  obtain ⟨hpl, hml, hpp, hmp, hsum, hN, hNp, hNm, hEq⟩ := h
  exact ⟨⟨fun x y _ _ => hpl.1 x y, fun c x _ => hpl.2 c x⟩,
    ⟨fun x y _ _ => hml.1 x y, fun c x _ => hml.2 c x⟩,
    fun x _ => hpp x, fun x _ => hmp x, fun x _ => hsum x, hasNorm_toSub hN,
    hasNorm_toSub hNp, hasNorm_toSub hNm, hEq⟩

lemma decomp_ofOn {A : CStarAlgebra} {φ p m : A.Carrier → Cpx} {N Np Nm : ℝ}
    (h : IsJordanDecompOn A (fun _ => True) φ p m N Np Nm) : IsJordanDecomp A φ p m N Np Nm := by
  obtain ⟨hpl, hml, hpp, hmp, hsum, hN, hNp, hNm, hEq⟩ := h
  exact ⟨⟨fun x y => hpl.1 x y trivial trivial, fun c x => hpl.2 c x trivial⟩,
    ⟨fun x y => hml.1 x y trivial trivial, fun c x => hml.2 c x trivial⟩,
    fun x => hpp x trivial, fun x => hmp x trivial, fun x => hsum x trivial, hasNorm_ofSub hN,
    hasNorm_ofSub hNp, hasNorm_ofSub hNm, hEq⟩

lemma restrict {A : CStarAlgebra} {B C : A.Carrier → Prop} {φ p m : A.Carrier → Cpx}
    {N Np Nm : ℝ} (hBC : ∀ x, B x → C x) (hB : HasSubNorm A B φ N)
    (h : IsJordanDecompOn A C φ p m N Np Nm) : IsJordanDecompOn A B φ p m N Np Nm := by
  obtain ⟨hpl, hml, hpp, hmp, hsum, _, hNp, hNm, hEq⟩ := h
  refine ⟨⟨fun x y hx hy => hpl.1 x y (hBC x hx) (hBC y hy), fun c x hx => hpl.2 c x (hBC x hx)⟩,
    ⟨fun x y hx hy => hml.1 x y (hBC x hx) (hBC y hy), fun c x hx => hml.2 c x (hBC x hx)⟩,
    fun x hx => hpp x (hBC x hx), fun x hx => hmp x (hBC x hx), fun x hx => hsum x (hBC x hx), hB,
    ⟨hNp.1, fun x hx h1 => hNp.2.1 x (hBC x hx) h1, ?_⟩,
    ⟨hNm.1, fun x hx h1 => hNm.2.1 x (hBC x hx) h1, ?_⟩, hEq⟩
  · intro M hM hb
    have := hB.2.2 (M + Nm) (by linarith [hNm.1]) (fun x hx h1 => by
      rw [hsum x (hBC x hx)]
      exact absSq_sub_le _ _ _ _ hM hNm.1 (hb x hx h1) (hNm.2.1 x (hBC x hx) h1))
    linarith
  · intro M hM hb
    have := hB.2.2 (Np + M) (by linarith [hNp.1]) (fun x hx h1 => by
      rw [hsum x (hBC x hx)]
      exact absSq_sub_le _ _ _ _ hNp.1 hM (hNp.2.1 x (hBC x hx) h1) (hb x hx h1))
    linarith

lemma exists_dec (S : SeparableJordanSystem) {B : S.A.Carrier → Prop} (hF : S.InFamily B)
    (hB : HasSubNorm S.A B S.φ S.N) :
    ∃ (p m : S.A.Carrier → Cpx) (Np Nm : ℝ), IsJordanDecompOn S.A B S.φ p m S.N Np Nm := by
  obtain ⟨p, m, NB, Np, Nm, h⟩ := S.sep_exists B hF
  have e : NB = S.N := subNorm_unique h.2.2.2.2.2.1 hB
  subst e
  exact ⟨p, m, Np, Nm, h⟩

lemma coh_core (S : SeparableJordanSystem) {B1 B2 : S.A.Carrier → Prop}
    (hF1 : S.InFamily B1) (hN1 : HasSubNorm S.A B1 S.φ S.N)
    (hF2 : S.InFamily B2) (hN2 : HasSubNorm S.A B2 S.φ S.N)
    {p1 m1 p2 m2 : S.A.Carrier → Cpx} {NB1 Np1 Nm1 NB2 Np2 Nm2 : ℝ}
    (h1 : IsJordanDecompOn S.A B1 S.φ p1 m1 NB1 Np1 Nm1)
    (h2 : IsJordanDecompOn S.A B2 S.φ p2 m2 NB2 Np2 Nm2) :
    (∀ x, B1 x → B2 x → p1 x = p2 x ∧ m1 x = m2 x) ∧ Np1 = Np2 ∧ Nm1 = Nm2 := by
  have e1 : NB1 = S.N := subNorm_unique h1.2.2.2.2.2.1 hN1
  have e2 : NB2 = S.N := subNorm_unique h2.2.2.2.2.2.1 hN2
  subst e1 e2
  obtain ⟨B3, hF3, s13, s23⟩ := S.family_directed B1 B2 hF1 hF2
  have hN3 := subNorm_mono s13 hN1 S.φ_norm
  obtain ⟨p3, m3, Np3, Nm3, h3⟩ := exists_dec S hF3 hN3
  have r1 := restrict s13 hN1 h3
  have r2 := restrict s23 hN2 h3
  have u1 := S.sep_unique B1 hF1 p1 m1 p3 m3 S.N Np1 Nm1 Np3 Nm3 h1 r1
  have u2 := S.sep_unique B2 hF2 p2 m2 p3 m3 S.N Np2 Nm2 Np3 Nm3 h2 r2
  refine ⟨fun x hx1 hx2 => ⟨(u1 x hx1).1.trans (u2 x hx2).1.symm,
    (u1 x hx1).2.trans (u2 x hx2).2.symm⟩, ?_, ?_⟩
  · have a1 := subNorm_unique (subNorm_congr (fun x hx => (u1 x hx).1) h1.2.2.2.2.2.2.1)
      r1.2.2.2.2.2.2.1
    have a2 := subNorm_unique (subNorm_congr (fun x hx => (u2 x hx).1) h2.2.2.2.2.2.2.1)
      r2.2.2.2.2.2.2.1
    rw [a1, a2]
  · have a1 := subNorm_unique (subNorm_congr (fun x hx => (u1 x hx).2) h1.2.2.2.2.2.2.2.1)
      r1.2.2.2.2.2.2.2.1
    have a2 := subNorm_unique (subNorm_congr (fun x hx => (u2 x hx).2) h2.2.2.2.2.2.2.2.1)
      r2.2.2.2.2.2.2.2.1
    rw [a1, a2]

theorem part1 : ∀ S : SeparableJordanSystem,
      ∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
        IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
        (∀ (ψp ψm : S.A.Carrier → Cpx) (Mp Mm : ℝ),
          IsJordanDecomp S.A S.φ ψp ψm S.N Mp Mm →
          (∀ x, ψp x = φp x ∧ ψm x = φm x) ∧ Mp = Np ∧ Mm = Nm) ∧
        (∀ B, S.InFamily B → HasSubNorm S.A B S.φ S.N →
          ∀ (ψp ψm : S.A.Carrier → Cpx) (NB NpB NmB : ℝ),
            IsJordanDecompOn S.A B S.φ ψp ψm NB NpB NmB →
            ∀ x, B x → ψp x = φp x ∧ ψm x = φm x) := by
  intro S
  choose Bx hBF hBx hBN using S.family_cover_norm
  have hD : ∀ x, ∃ (p m : S.A.Carrier → Cpx) (Np Nm : ℝ),
      IsJordanDecompOn S.A (Bx x) S.φ p m S.N Np Nm := fun x => exists_dec S (hBF x) (hBN x)
  choose P M NP NM hPM using hD
  have coh : ∀ B, S.InFamily B → HasSubNorm S.A B S.φ S.N →
      ∀ (p m : S.A.Carrier → Cpx) (NB Np Nm : ℝ), IsJordanDecompOn S.A B S.φ p m NB Np Nm →
      ∀ x, B x → p x = P x x ∧ m x = M x x :=
    fun B hF hB p m NB Np Nm h x hx =>
      (coh_core S hF hB (hBF x) (hBN x) h (hPM x)).1 x hx (hBx x)
  have nP : ∀ x y, NP x = NP y := fun x y =>
    (coh_core S (hBF x) (hBN x) (hBF y) (hBN y) (hPM x) (hPM y)).2.1
  have nM : ∀ x y, NM x = NM y := fun x y =>
    (coh_core S (hBF x) (hBN x) (hBF y) (hBN y) (hPM x) (hPM y)).2.2
  have selfc : ∀ x y, Bx x y → P x y = P y y ∧ M x y = M y y := fun x y hy =>
    coh (Bx x) (hBF x) (hBN x) (P x) (M x) S.N (NP x) (NM x) (hPM x) y hy
  set z := S.A.zero
  have hsub := fun x => S.family_subalg (Bx x) (hBF x)
  refine ⟨fun x => P x x, fun x => M x x, NP z, NM z, ?_, ?_, ?_⟩
  · -- global decomposition
    have lin : ∀ (Q : S.A.Carrier → S.A.Carrier → Cpx),
        (∀ x, IsLinearOn S.A (Bx x) (Q x)) →
        (∀ x y, Bx x y → Q x y = Q y y) →
        (∀ x y, ∃ B, S.InFamily B ∧ HasSubNorm S.A B S.φ S.N ∧ B x ∧ B y ∧ B (S.A.add x y) ∧
          ∃ q : S.A.Carrier → Cpx, IsLinearOn S.A B q ∧
            q x = Q x x ∧ q y = Q y y ∧ q (S.A.add x y) = Q (S.A.add x y) (S.A.add x y)) →
        IsLinear S.A (fun x => Q x x) := by
      intro Q hl hs h3
      refine ⟨fun x y => ?_, fun c x => ?_⟩
      · obtain ⟨B, _, _, hx, hy, hxy, q, hq, e1, e2, e3⟩ := h3 x y
        simp only
        rw [← e1, ← e2, ← e3]
        exact hq.1 x y hx hy
      · simp only
        rw [← hs x (S.A.smul c x) ((hsub x).2.2.1 c x (hBx x))]
        exact (hl x).2 c x (hBx x)
    have h3 : ∀ x y, ∃ B, S.InFamily B ∧ HasSubNorm S.A B S.φ S.N ∧ B x ∧ B y ∧
        B (S.A.add x y) ∧ ∃ (p m : S.A.Carrier → Cpx) (Np Nm : ℝ),
          IsJordanDecompOn S.A B S.φ p m S.N Np Nm := by
      intro x y
      obtain ⟨B3, hF3, s1, s2⟩ := S.family_directed (Bx x) (Bx y) (hBF x) (hBF y)
      have hN3 := subNorm_mono s1 (hBN x) S.φ_norm
      exact ⟨B3, hF3, hN3, s1 x (hBx x), s2 y (hBx y),
        (S.family_subalg B3 hF3).2.1 x y (s1 x (hBx x)) (s2 y (hBx y)), exists_dec S hF3 hN3⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, S.φ_norm, ?_, ?_, ?_⟩
    · refine lin P (fun x => (hPM x).1) (fun x y h => (selfc x y h).1) (fun x y => ?_)
      obtain ⟨B, hF, hB, hx, hy, hxy, p, m, Np, Nm, h⟩ := h3 x y
      exact ⟨B, hF, hB, hx, hy, hxy, p, h.1, (coh B hF hB p m _ _ _ h x hx).1,
        (coh B hF hB p m _ _ _ h y hy).1, (coh B hF hB p m _ _ _ h _ hxy).1⟩
    · refine lin M (fun x => (hPM x).2.1) (fun x y h => (selfc x y h).2) (fun x y => ?_)
      obtain ⟨B, hF, hB, hx, hy, hxy, p, m, Np, Nm, h⟩ := h3 x y
      exact ⟨B, hF, hB, hx, hy, hxy, m, h.2.1, (coh B hF hB p m _ _ _ h x hx).2,
        (coh B hF hB p m _ _ _ h y hy).2, (coh B hF hB p m _ _ _ h _ hxy).2⟩
    · intro x
      have hm : Bx x (S.A.mul (S.A.star x) x) :=
        (hsub x).2.2.2.1 _ _ ((hsub x).2.2.2.2 x (hBx x)) (hBx x)
      simp only
      rw [← (selfc x _ hm).1]
      exact (hPM x).2.2.1 x (hBx x)
    · intro x
      have hm : Bx x (S.A.mul (S.A.star x) x) :=
        (hsub x).2.2.2.1 _ _ ((hsub x).2.2.2.2 x (hBx x)) (hBx x)
      simp only
      rw [← (selfc x _ hm).2]
      exact (hPM x).2.2.2.1 x (hBx x)
    · intro x
      exact (hPM x).2.2.2.2.1 x (hBx x)
    · refine ⟨(hPM z).2.2.2.2.2.2.1.1, fun x h1 => ?_, fun K hK hb => ?_⟩
      · rw [← nP x z]; exact (hPM x).2.2.2.2.2.2.1.2.1 x (hBx x) h1
      · refine (hPM z).2.2.2.2.2.2.1.2.2 K hK (fun y hy h1 => ?_)
        rw [(selfc z y hy).1]; exact hb y h1
    · refine ⟨(hPM z).2.2.2.2.2.2.2.1.1, fun x h1 => ?_, fun K hK hb => ?_⟩
      · rw [← nM x z]; exact (hPM x).2.2.2.2.2.2.2.1.2.1 x (hBx x) h1
      · refine (hPM z).2.2.2.2.2.2.2.1.2.2 K hK (fun y hy h1 => ?_)
        rw [(selfc z y hy).2]; exact hb y h1
    · exact (hPM z).2.2.2.2.2.2.2.2
  · intro ψp ψm Mp Mm hψ
    have r : ∀ x, IsJordanDecompOn S.A (Bx x) S.φ ψp ψm S.N Mp Mm := fun x =>
      restrict (fun _ _ => trivial) (hBN x) (decomp_toOn hψ)
    refine ⟨fun x => (coh _ (hBF x) (hBN x) ψp ψm _ _ _ (r x) x (hBx x)), ?_, ?_⟩
    · exact (coh_core S (hBF z) (hBN z) (hBF z) (hBN z) (r z) (hPM z)).2.1
    · exact (coh_core S (hBF z) (hBN z) (hBF z) (hBN z) (r z) (hPM z)).2.2
  · intro B hF hB ψp ψm NB NpB NmB h x hx
    exact coh B hF hB ψp ψm NB NpB NmB h x hx

theorem part2 : ∀ (A : CStarAlgebra) (φ : A.Carrier → Cpx) (N : ℝ),
      HasNorm A φ N →
      (∃ a : Nat → A.Carrier, IsNormAttainingSeq A φ N a) ∧
      (∀ (a : Nat → A.Carrier) (B : A.Carrier → Prop),
        IsNormAttainingSeq A φ N a → (∀ n, B (a n)) → HasSubNorm A B φ N) := by
  intro A φ N hN
  refine ⟨?_, ?_⟩
  · classical
    let T : Nat → ℝ := fun n => N - 1 / ((n : ℝ) + 1)
    have ex : ∀ n, ∃ x, A.norm x ≤ 1 ∧ (0 ≤ T n → T n * T n < Cpx.absSq (φ x)) := by
      intro n
      by_cases h0 : 0 ≤ T n
      · by_contra hc
        push Not at hc
        have hb : ∀ x, A.norm x ≤ 1 → Cpx.absSq (φ x) ≤ T n * T n := by
          intro x hx
          obtain ⟨_, h2⟩ := hc x hx
          exact h2
        have := hN.2.2 (T n) h0 hb
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [T] at this
        linarith
      · exact ⟨A.zero, by rw [A.norm_zero]; norm_num, fun h => absurd h h0⟩
    choose a ha1 ha2 using ex
    refine ⟨a, ha1, fun K hK hKN => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hKN)
    have hT : K < T n := by simp only [T]; linarith
    refine ⟨n, ?_⟩
    have := ha2 n (by linarith)
    nlinarith
  · intro a B ha hB
    refine ⟨hN.1, fun x _ h1 => hN.2.1 x h1, fun K hK hb => ?_⟩
    by_contra hc
    push Not at hc
    obtain ⟨n, hn⟩ := ha.2 K hK hc
    have := hb (a n) (hB n) (ha.1 n)
    linarith



abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

def toC (c : Cpx) : ℂ := ⟨c.re, c.im⟩
def ofC (z : ℂ) : Cpx := ⟨z.re, z.im⟩

lemma Cpx_ext {a b : Cpx} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; simp_all

lemma toC_mul (a b : Cpx) : toC (Cpx.mul a b) = toC a * toC b :=
  Complex.ext (by simp [toC, Cpx.mul]) (by simp [toC, Cpx.mul])
lemma toC_add (a b : Cpx) : toC (Cpx.add a b) = toC a + toC b :=
  Complex.ext (by simp [toC, Cpx.add]) (by simp [toC, Cpx.add])
lemma toC_one : toC Cpx.one = 1 := Complex.ext (by simp [toC, Cpx.one]) (by simp [toC, Cpx.one])
lemma toC_conj (a : Cpx) : toC (Cpx.conj a) = star (toC a) :=
  Complex.ext (by simp [toC, Cpx.conj, Complex.star_def]) (by simp [toC, Cpx.conj, Complex.star_def])
lemma absSq_ofC (z : ℂ) : Cpx.absSq (ofC z) = ‖z‖ * ‖z‖ := by
  rw [← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl
lemma toC_normsq (a : Cpx) : ‖toC a‖ * ‖toC a‖ = Cpx.absSq a := by
  rw [← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; rfl

noncomputable abbrev MA : CStarAlgebra where
  Carrier := M2
  zero := 0
  add := fun x y => x + y
  neg := fun x => -x
  smul := fun c x => toC c • x
  mul := fun x y => x * y
  star := fun x => star x
  norm := fun x => ‖x‖
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  neg_add_cancel := neg_add_cancel
  one_smul x := by simp only [toC_one, one_smul]
  mul_smul a b x := by simp only [toC_mul, mul_smul]
  smul_add a x y := smul_add _ _ _
  add_smul a b x := by simp only [toC_add, add_smul]
  mul_assoc := mul_assoc
  left_distrib := mul_add
  right_distrib := add_mul
  smul_mul c x y := smul_mul_assoc _ _ _
  mul_smul_right c x y := mul_smul_comm _ _ _
  star_invol := star_star
  star_add := star_add
  star_smul c x := by simp only [toC_conj, star_smul]
  star_mul := star_mul
  norm_nonneg x := norm_nonneg x
  norm_zero := norm_zero
  norm_eq_zero_iff x := norm_eq_zero
  norm_add_le := norm_add_le
  norm_smul c x := by simp only [norm_smul, ← toC_normsq]; ring
  norm_submult := norm_mul_le
  norm_star := norm_star
  norm_cstar x := CStarRing.norm_star_mul_self

def P0 : M2 := Matrix.diagonal ![1, 0]
def P1 : M2 := Matrix.diagonal ![0, 1]
def U : M2 := Matrix.diagonal ![1, -1]
def E01 : M2 := !![0, 1; 0, 0]
def E10 : M2 := !![0, 0; 1, 0]

lemma vnorm_le (a b : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖(![a, b] : Fin 2 → ℂ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i => by fin_cases i <;> simpa)

lemma nP0 : ‖P0‖ = 1 := by
  unfold P0; rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm (vnorm_le _ _ (by simp) (by simp)) ?_
  have := norm_le_pi_norm (![1, 0] : Fin 2 → ℂ) 0
  simpa using this
lemma nP1 : ‖P1‖ = 1 := by
  unfold P1; rw [Matrix.l2_opNorm_diagonal]
  refine le_antisymm (vnorm_le _ _ (by simp) (by simp)) ?_
  have := norm_le_pi_norm (![0, 1] : Fin 2 → ℂ) 1
  simpa using this
lemma nU : ‖U‖ ≤ 1 := by
  unfold U; rw [Matrix.l2_opNorm_diagonal]
  exact vnorm_le _ _ (by simp) (by simp)

lemma entry00 (x : M2) : ‖x 0 0‖ ≤ ‖x‖ := by
  have e : P0 * x * P0 = x 0 0 • P0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P0, Matrix.mul_apply, Fin.sum_univ_two]
  have h := norm_mul_le (P0 * x) P0
  rw [e, norm_smul, nP0] at h
  have h2 := norm_mul_le P0 x
  rw [nP0] at h2
  simp only [mul_one, one_mul] at h h2
  linarith

lemma entry11 (x : M2) : ‖x 1 1‖ ≤ ‖x‖ := by
  have e : P1 * x * P1 = x 1 1 • P1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P1, Matrix.mul_apply, Fin.sum_univ_two]
  have h := norm_mul_le (P1 * x) P1
  rw [e, norm_smul, nP1] at h
  have h2 := norm_mul_le P1 x
  rw [nP1] at h2
  simp only [mul_one, one_mul] at h h2
  linarith

def phi (x : MA.Carrier) : Cpx := ofC ((x : M2) 0 0 - (x : M2) 1 1)
def php (x : MA.Carrier) : Cpx := ofC ((x : M2) 0 0)
def phm (x : MA.Carrier) : Cpx := ofC ((x : M2) 1 1)

lemma lin_of (L : M2 → ℂ) (hadd : ∀ x y, L (x + y) = L x + L y)
    (hsmul : ∀ (c : ℂ) x, L (c • x) = c * L x) : IsLinear MA (fun x => ofC (L x)) := by
  refine ⟨fun x y => ?_, fun c x => ?_⟩
  · show ofC (L (x + y)) = _
    rw [hadd]; exact Cpx_ext (by simp [ofC, Cpx.add]) (by simp [ofC, Cpx.add])
  · show ofC (L (toC c • x)) = _
    rw [hsmul]; exact Cpx_ext (by simp [ofC, toC, Cpx.mul]) (by simp [ofC, toC, Cpx.mul])

lemma linOn_of {A : CStarAlgebra} {B : A.Carrier → Prop} {f : A.Carrier → Cpx}
    (h : IsLinear A f) : IsLinearOn A B f :=
  ⟨fun x y _ _ => h.1 x y, fun c x _ => h.2 c x⟩

lemma phi_lin : IsLinear MA phi :=
  lin_of (fun x => x 0 0 - x 1 1) (fun x y => by simp; ring) (fun c x => by simp; ring)
lemma php_lin : IsLinear MA php :=
  lin_of (fun x => x 0 0) (fun x y => by simp) (fun c x => by simp)
lemma phm_lin : IsLinear MA phm :=
  lin_of (fun x => x 1 1) (fun x y => by simp) (fun c x => by simp)

lemma php_pos : IsPositive MA php := by
  intro x
  show 0 ≤ (ofC ((star x * x : M2) 0 0)).re ∧ (ofC ((star x * x : M2) 0 0)).im = 0
  simp [ofC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.star_def]
  constructor
  · nlinarith [mul_self_nonneg ((x : M2) 0 0).re, mul_self_nonneg ((x : M2) 0 0).im,
      mul_self_nonneg ((x : M2) 1 0).re, mul_self_nonneg ((x : M2) 1 0).im]
  · ring

lemma phm_pos : IsPositive MA phm := by
  intro x
  show 0 ≤ (ofC ((star x * x : M2) 1 1)).re ∧ (ofC ((star x * x : M2) 1 1)).im = 0
  simp [ofC, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.star_def]
  constructor
  · nlinarith [mul_self_nonneg ((x : M2) 0 1).re, mul_self_nonneg ((x : M2) 0 1).im,
      mul_self_nonneg ((x : M2) 1 1).re, mul_self_nonneg ((x : M2) 1 1).im]
  · ring

lemma phi_sa : IsSelfAdjoint MA phi := by
  intro x
  show ofC ((star x : M2) 0 0 - (star x : M2) 1 1) = _
  simp [phi, ofC, Cpx.conj, Matrix.star_apply, Complex.star_def]
  ring

lemma subNorm_of {A : CStarAlgebra} {B : A.Carrier → Prop} {f : A.Carrier → Cpx} {n : ℝ}
    (hn : 0 ≤ n) (hb : ∀ x, B x → A.norm x ≤ 1 → Cpx.absSq (f x) ≤ n * n)
    (w : A.Carrier) (hw : B w) (hw1 : A.norm w ≤ 1) (hfw : Cpx.absSq (f w) = n * n) :
    HasSubNorm A B f n :=
  ⟨hn, hb, fun M hM h => by
    have := h w hw hw1
    rw [hfw] at this
    exact (mul_self_le_mul_self_iff hn hM).2 this⟩

lemma dec_on (B : MA.Carrier → Prop) (hU : B U) (h0 : B P0) (h1 : B P1) :
    IsJordanDecompOn MA B phi php phm 2 1 1 := by
  refine ⟨linOn_of php_lin, linOn_of phm_lin, fun x _ => php_pos x, fun x _ => phm_pos x,
    fun x _ => ?_, ?_, ?_, ?_, by norm_num⟩
  · exact Cpx_ext (by simp [phi, php, phm, ofC, Cpx.add, Cpx.neg]; ring)
      (by simp [phi, php, phm, ofC, Cpx.add, Cpx.neg]; ring)
  · refine subNorm_of (by norm_num) (fun x _ hx => ?_) U hU nU ?_
    · show Cpx.absSq (ofC ((x : M2) 0 0 - (x : M2) 1 1)) ≤ 2 * 2
      rw [absSq_ofC]
      have hx' : ‖(x : M2)‖ ≤ 1 := hx
      have a1 := entry00 x
      have a2 := entry11 x
      have a3 := norm_sub_le ((x : M2) 0 0) ((x : M2) 1 1)
      have a4 : ‖(x : M2) 0 0 - (x : M2) 1 1‖ ≤ 2 := by linarith
      nlinarith [norm_nonneg ((x : M2) 0 0 - (x : M2) 1 1)]
    · show Cpx.absSq (ofC (U 0 0 - U 1 1)) = 2 * 2
      simp [U, ofC, Cpx.absSq]; norm_num
  · refine subNorm_of (by norm_num) (fun x _ hx => ?_) P0 h0 (le_of_eq nP0) ?_
    · show Cpx.absSq (ofC ((x : M2) 0 0)) ≤ 1 * 1
      rw [absSq_ofC]
      have hx' : ‖(x : M2)‖ ≤ 1 := hx
      have a1 := entry00 x
      nlinarith [norm_nonneg ((x : M2) 0 0)]
    · show Cpx.absSq (ofC (P0 0 0)) = 1 * 1
      simp [P0, ofC, Cpx.absSq]
  · refine subNorm_of (by norm_num) (fun x _ hx => ?_) P1 h1 (le_of_eq nP1) ?_
    · show Cpx.absSq (ofC ((x : M2) 1 1)) ≤ 1 * 1
      rw [absSq_ofC]
      have hx' : ‖(x : M2)‖ ≤ 1 := hx
      have a1 := entry11 x
      nlinarith [norm_nonneg ((x : M2) 1 1)]
    · show Cpx.absSq (ofC (P1 1 1)) = 1 * 1
      simp [P1, ofC, Cpx.absSq]


lemma toC_ofC (z : ℂ) : toC (ofC z) = z := rfl

lemma sP0 : MA.mul (MA.star P0) P0 = P0 := by
  show star P0 * P0 = P0
  ext i j; fin_cases i <;> fin_cases j <;> simp [P0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
lemma sP1 : MA.mul (MA.star P1) P1 = P1 := by
  show star P1 * P1 = P1
  ext i j; fin_cases i <;> fin_cases j <;> simp [P1, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
lemma hone : MA.add P0 P1 = (1 : M2) := by
  show P0 + P1 = 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [P0, P1]
lemma norm_one' : MA.norm (1 : M2) ≤ 1 := by
  show ‖(1 : M2)‖ ≤ 1
  rw [CStarRing.norm_one]

lemma core {B : MA.Carrier → Prop} (h0 : B P0) (h1 : B P1) (hB1 : B (1 : M2))
    (hB2 : HasSubNorm MA B phi 2) {p m : MA.Carrier → Cpx} {NB Np Nm : ℝ}
    (h : IsJordanDecompOn MA B phi p m NB Np Nm) :
    p P0 = ofC 1 ∧ p P1 = ofC 0 ∧ m P0 = ofC 0 ∧ m P1 = ofC 1 := by
  obtain ⟨hpl, hml, hpp, hmp, hsum, hN, hNp, hNm, hEq⟩ := h
  have e := subNorm_unique hN hB2
  have a := hpp P0 h0; rw [sP0] at a
  have b := hpp P1 h1; rw [sP1] at b
  have c := hmp P0 h0; rw [sP0] at c
  have d := hmp P1 h1; rw [sP1] at d
  have ph0 : phi P0 = ofC 1 := Cpx_ext (by simp [phi, P0, ofC]) (by simp [phi, P0, ofC])
  have ph1 : phi P1 = ofC (-1) := Cpx_ext (by simp [phi, P1, ofC]) (by simp [phi, P1, ofC])
  have s0 := hsum P0 h0
  have s1 := hsum P1 h1
  rw [ph0] at s0
  rw [ph1] at s1
  have s0r := congrArg Cpx.re s0
  have s1r := congrArg Cpx.re s1
  simp [ofC, Cpx.add, Cpx.neg] at s0r s1r
  have np := hNp.2.1 (1 : M2) hB1 norm_one'
  have nm := hNm.2.1 (1 : M2) hB1 norm_one'
  rw [← hone, hpl.1 P0 P1 h0 h1] at np
  rw [← hone, hml.1 P0 P1 h0 h1] at nm
  simp only [Cpx.absSq, Cpx.add] at np nm
  have np' : (p P0).re + (p P1).re ≤ Np :=
    (mul_self_le_mul_self_iff (by linarith [a.1, b.1]) hNp.1).2
      (by nlinarith [mul_self_nonneg ((p P0).im + (p P1).im)])
  have nm' : (m P0).re + (m P1).re ≤ Nm :=
    (mul_self_le_mul_self_iff (by linarith [c.1, d.1]) hNm.1).2
      (by nlinarith [mul_self_nonneg ((m P0).im + (m P1).im)])
  refine ⟨Cpx_ext ?_ ?_, Cpx_ext ?_ ?_, Cpx_ext ?_ ?_, Cpx_ext ?_ ?_⟩ <;>
    simp [ofC] <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2]

def Bd (x : MA.Carrier) : Prop := x 0 1 = 0 ∧ x 1 0 = 0

lemma Bd_sub : IsCStarSubalgebra MA Bd := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show (0 : M2) 0 1 = 0 ∧ (0 : M2) 1 0 = 0
    simp
  · rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    show (x + y) 0 1 = 0 ∧ (x + y) 1 0 = 0
    simp [h1, h2, h3, h4]
  · rintro c x ⟨h1, h2⟩
    show (toC c • x) 0 1 = 0 ∧ (toC c • x) 1 0 = 0
    simp [h1, h2]
  · rintro x y ⟨h1, h2⟩ ⟨h3, h4⟩
    show (x * y) 0 1 = 0 ∧ (x * y) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, h1, h2, h3, h4]
  · rintro x ⟨h1, h2⟩
    show (star x) 0 1 = 0 ∧ (star x) 1 0 = 0
    simp [Matrix.star_apply, h1, h2]

lemma True_sub : IsCStarSubalgebra MA (fun _ => True) :=
  ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩

lemma uBd : Bd U := by simp [Bd, U]
lemma p0Bd : Bd P0 := by simp [Bd, P0]
lemma p1Bd : Bd P1 := by simp [Bd, P1]
lemma oneBd : Bd (1 : M2) := by simp [Bd]

lemma m_of_p {B : MA.Carrier → Prop} {p m : MA.Carrier → Cpx}
    (hsum : ∀ x, B x → phi x = Cpx.add (p x) (Cpx.neg (m x))) {x : M2} (hx : B x)
    (hp : p x = ofC (x 0 0)) : m x = ofC (x 1 1) := by
  have sr := congrArg Cpx.re (hsum x hx)
  have si := congrArg Cpx.im (hsum x hx)
  rw [hp] at sr si
  simp [phi, ofC, Cpx.add, Cpx.neg] at sr si
  exact Cpx_ext (by simp [ofC]; linarith) (by simp [ofC]; linarith)

lemma uniq_Bd {p m : MA.Carrier → Cpx} {NB Np Nm : ℝ}
    (h : IsJordanDecompOn MA Bd phi p m NB Np Nm) :
    ∀ x : M2, Bd x → p x = ofC (x 0 0) ∧ m x = ofC (x 1 1) := by
  have hB2 := (dec_on Bd uBd p0Bd p1Bd).2.2.2.2.2.1
  obtain ⟨c0, c1, _, _⟩ := core p0Bd p1Bd oneBd hB2 h
  intro x hx
  have ex : x = MA.add (MA.smul (ofC (x 0 0)) P0) (MA.smul (ofC (x 1 1)) P1) := by
    show x = toC (ofC (x 0 0)) • P0 + toC (ofC (x 1 1)) • P1
    ext i j; fin_cases i <;> fin_cases j <;> simp [P0, P1, toC_ofC, hx.1, hx.2]
  have m0 : Bd (MA.smul (ofC (x 0 0)) P0) := Bd_sub.2.2.1 _ _ p0Bd
  have m1 : Bd (MA.smul (ofC (x 1 1)) P1) := Bd_sub.2.2.1 _ _ p1Bd
  have hp : p x = ofC (x 0 0) := by
    conv_lhs => rw [ex]
    rw [h.1.1 _ _ m0 m1, h.1.2 _ _ p0Bd, h.1.2 _ _ p1Bd, c0, c1]
    exact Cpx_ext (by simp [ofC, Cpx.add, Cpx.mul]) (by simp [ofC, Cpx.add, Cpx.mul])
  exact ⟨hp, m_of_p h.2.2.2.2.1 hx hp⟩

lemma expand (q : MA.Carrier → Cpx) (hq : IsLinearOn MA (fun _ => True) q) (x : M2) :
    q x = Cpx.add (Cpx.add (Cpx.add (Cpx.mul (ofC (x 0 0)) (q P0))
      (Cpx.mul (ofC (x 0 1)) (q E01))) (Cpx.mul (ofC (x 1 0)) (q E10)))
      (Cpx.mul (ofC (x 1 1)) (q P1)) := by
  have ex : x = MA.add (MA.add (MA.add (MA.smul (ofC (x 0 0)) P0) (MA.smul (ofC (x 0 1)) E01))
      (MA.smul (ofC (x 1 0)) E10)) (MA.smul (ofC (x 1 1)) P1) := by
    show x = toC (ofC (x 0 0)) • P0 + toC (ofC (x 0 1)) • E01 + toC (ofC (x 1 0)) • E10
      + toC (ofC (x 1 1)) • P1
    ext i j; fin_cases i <;> fin_cases j <;> simp [P0, P1, E01, E10, toC_ofC]
  conv_lhs => rw [ex]
  simp only [hq.1 _ _ trivial trivial, hq.2 _ _ trivial]

lemma zero_of_lin (α : ℝ) (h : ∀ r : ℝ, 0 ≤ 1 + r * α) : α = 0 := by
  by_contra hα
  have e : (-2 / α) * α = -2 := by field_simp
  have := h (-2 / α)
  linarith

lemma uniq_T {p m : MA.Carrier → Cpx} {NB Np Nm : ℝ}
    (h : IsJordanDecompOn MA (fun _ => True) phi p m NB Np Nm) :
    ∀ x : M2, p x = ofC (x 0 0) ∧ m x = ofC (x 1 1) := by
  have hB2 := (dec_on (fun _ => True) trivial trivial trivial).2.2.2.2.2.1
  obtain ⟨c0, c1, _, _⟩ := core trivial trivial trivial hB2 h
  have pos : ∀ r s : ℝ,
      0 ≤ 1 + (r * (p E01).re - s * (p E01).im) + (r * (p E10).re + s * (p E10).im) ∧
      r * (p E01).im + s * (p E01).re + (r * (p E10).im + -(s * (p E10).re)) = 0 := by
    intro r s
    have hp := h.2.2.1 (!![1, (⟨r, s⟩ : ℂ); 0, 0] : M2) trivial
    rw [expand p h.1, c0, c1] at hp
    simpa [ofC, Cpx.add, Cpx.mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] using hp
  have z1 := zero_of_lin ((p E01).re + (p E10).re) (fun r => by have := (pos r 0).1; linarith)
  have z2 := zero_of_lin ((p E10).im - (p E01).im) (fun s => by have := (pos 0 s).1; linarith)
  have z3 := (pos 1 0).2
  have z4 := (pos 0 1).2
  simp only [one_mul, zero_mul, add_zero, zero_add, neg_zero] at z3 z4
  have q1 : p E01 = ofC 0 := Cpx_ext (by simp [ofC]; linarith) (by simp [ofC]; linarith)
  have q2 : p E10 = ofC 0 := Cpx_ext (by simp [ofC]; linarith) (by simp [ofC]; linarith)
  intro x
  have hp : p x = ofC (x 0 0) := by
    rw [expand p h.1, c0, c1, q1, q2]
    exact Cpx_ext (by simp [ofC, Cpx.add, Cpx.mul]) (by simp [ofC, Cpx.add, Cpx.mul])
  exact ⟨hp, m_of_p h.2.2.2.2.1 trivial hp⟩

noncomputable abbrev Sys : SeparableJordanSystem where
  A := MA
  φ := phi
  N := 2
  φ_linear := phi_lin
  φ_selfAdj := phi_sa
  φ_norm := hasNorm_ofSub (dec_on (fun _ => True) trivial trivial trivial).2.2.2.2.2.1
  InFamily := fun B => B = Bd ∨ B = fun _ => True
  family_subalg := by
    rintro B (rfl | rfl)
    · exact Bd_sub
    · exact True_sub
  family_directed := fun _ _ _ _ =>
    ⟨fun _ => True, Or.inr rfl, fun _ _ => trivial, fun _ _ => trivial⟩
  family_cover_norm := fun _ => ⟨fun _ => True, Or.inr rfl, trivial,
    (dec_on (fun _ => True) trivial trivial trivial).2.2.2.2.2.1⟩
  sep_exists := by
    rintro B (rfl | rfl)
    · exact ⟨php, phm, 2, 1, 1, dec_on Bd uBd p0Bd p1Bd⟩
    · exact ⟨php, phm, 2, 1, 1, dec_on _ trivial trivial trivial⟩
  sep_unique := by
    rintro B (rfl | rfl) p1 m1 p2 m2 NB a b c d h1 h2 x hx
    · exact ⟨(uniq_Bd h1 x hx).1.trans (uniq_Bd h2 x hx).1.symm,
        (uniq_Bd h1 x hx).2.trans (uniq_Bd h2 x hx).2.symm⟩
    · exact ⟨(uniq_T h1 x).1.trans (uniq_T h2 x).1.symm,
        (uniq_T h1 x).2.trans (uniq_T h2 x).2.symm⟩

theorem part3 : ∃ S : SeparableJordanSystem,
      (∃ x y : S.A.Carrier, S.A.mul x y ≠ S.A.mul y x) ∧
      0 < S.N ∧
      (∃ (φp φm : S.A.Carrier → Cpx) (Np Nm : ℝ),
        IsJordanDecomp S.A S.φ φp φm S.N Np Nm ∧
        (∃ x, φp x ≠ Cpx.zero) ∧ (∃ y, φm y ≠ Cpx.zero)) ∧
      (∃ B, S.InFamily B ∧ HasSubNorm S.A B S.φ S.N ∧ ∃ z, ¬ B z) := by
  refine ⟨Sys, ⟨E01, E10, ?_⟩, ?_, ⟨php, phm, 1, 1,
    decomp_ofOn (dec_on _ trivial trivial trivial), ⟨P0, ?_⟩, ⟨P1, ?_⟩⟩,
    ⟨Bd, Or.inl rfl, (dec_on Bd uBd p0Bd p1Bd).2.2.2.2.2.1, E01, ?_⟩⟩
  · show E01 * E10 ≠ E10 * E01
    intro h
    have := congrArg (fun M : M2 => M 0 0) h
    simp [E01, E10, Matrix.mul_apply, Fin.sum_univ_two] at this
  · show (0 : ℝ) < 2
    norm_num
  · intro h
    have := congrArg Cpx.re h
    simp [php, P0, ofC, Cpx.zero] at this
  · intro h
    have := congrArg Cpx.re h
    simp [phm, P1, ofC, Cpx.zero] at this
  · simp [Bd, E01]

end OMA.P_mo_208976

theorem OMA.solution : type_of% @OMA.S_mo_208976.main :=
  ⟨OMA.P_mo_208976.part1, OMA.P_mo_208976.part2, OMA.P_mo_208976.part3⟩
