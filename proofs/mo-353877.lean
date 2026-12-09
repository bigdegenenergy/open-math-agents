import OMAStatements.S_mo_353877

open OMA.S_mo_353877

namespace OMA.P_mo_353877

abbrev C := Cubic ℤ
def P (f : C) := f.b^2 - 3*f.a*f.c
def Q (f : C) := f.b*f.c - 9*f.a*f.d
def R (f : C) := f.c^2 - 3*f.b*f.d
def H (f : C) (x y : ℤ) := P f*x^2 + Q f*x*y + R f*y^2
def F (f : C) (x y : ℤ) := f.a*x^3 + f.b*x^2*y + f.c*x*y^2 + f.d*y^3
def T (f : C) (m n p s : ℤ) : C :=
  ⟨F f m p, 3*f.a*m^2*n+f.b*(m^2*s+2*m*n*p)+f.c*(2*m*p*s+n*p^2)+3*f.d*p^2*s,
    3*f.a*m*n^2+f.b*(2*m*n*s+n^2*p)+f.c*(m*s^2+2*n*p*s)+3*f.d*p*s^2, F f n s⟩
lemma TF (f : C) (m n p s x y : ℤ) :
    F (T f m n p s) x y = F f (m*x+n*y) (p*x+s*y) := by
  simp only [T,F]; ring
lemma TH (f : C) (m n p s x y : ℤ) :
    H (T f m n p s) x y = (m*s-n*p)^2 * H f (m*x+n*y) (p*x+s*y) := by
  simp only [T,F,H,P,Q,R]; ring
lemma TD (f : C) (m n p s : ℤ) :
    (T f m n p s).discr = (m*s-n*p)^6 * f.discr := by
  simp only [T,F,Cubic.discr]; ring
lemma PQ (f : C) : Q f^2 - 4*P f*R f = -3*f.discr := by
  simp only [P,Q,R,Cubic.discr]; ring
lemma core (f : C) : (2*f.b*P f-3*f.a*Q f)^2 = 4*P f^3-27*f.a^2*f.discr := by
  simp only [P,Q,Cubic.discr]; ring
lemma crel (f : C) : f.c*P f = f.b*Q f-3*f.a*R f := by
  simp only [P,Q,R]; ring
lemma drel (f : C) : 3*f.d*P f = f.c*Q f-f.b*R f := by
  simp only [P,Q,R]; ring

def Good (D : ℤ) (f : C) : Prop :=
  f.discr = D ∧ (∀ x y, H f x y % 4 = 0 ∨ H f x y % 4 = 1) ∧
    ∃ x y, F f x y = 4 ∧ H f x y % 2 = 1

lemma move {D : ℤ} {f : C} (hf : Good D f) (m n p s : ℤ)
    (hd : m*s-n*p = 1) : Good D (T f m n p s) := by
  rcases hf with ⟨hD, hh, x,y,hx,hy⟩
  refine ⟨by rw [TD,hd,hD]; ring, ?_, s*x-n*y, -p*x+m*y, ?_, ?_⟩
  · intro u v; rw [TH,hd]; simpa using hh (m*u+n*v) (p*u+s*v)
  all_goals
    have h1 : m*(s*x-n*y)+n*(-p*x+m*y)=x := by linear_combination x*hd
    have h2 : p*(s*x-n*y)+s*(-p*x+m*y)=y := by linear_combination y*hd
  · rwa [TF,h1,h2]
  · rw [TH,hd,h1,h2]; simpa using hy

lemma hshift (f : C) (k : ℤ) :
    P (T f 1 k 0 1) = P f ∧ Q (T f 1 k 0 1) = Q f+2*P f*k ∧
    R (T f 1 k 0 1) = H f k 1 := by
  constructor
  · simp only [T,F,P]; ring
  · constructor <;> simp only [T,F,P,Q,R,H] <;> ring
lemma hswap (f : C) : P (T f 0 (-1) 1 0) = R f := by
  simp only [T,F,P,R]; ring

lemma nonzeroP {D : ℤ} (hD : D = 16 ∨ D = -16) {f : C} (hf : Good D f) : P f ≠ 0 := by
  intro h
  have e := PQ f
  rw [h,hf.1] at e
  rcases hD with hD|hD <;> rw [hD] at e
  · nlinarith [sq_nonneg (Q f)]
  · have hlow : -7 < Q f := by by_contra! h; nlinarith [sq_nonneg (Q f+7)]
    have hhigh : Q f < 7 := by by_contra! h; nlinarith [sq_nonneg (Q f-7)]
    interval_cases (Q f) <;> norm_num at e

lemma bounded {D : ℤ} (hD : D = 16 ∨ D = -16) (hex : ∃ f, Good D f) :
    ∃ f, Good D f ∧ P f = 1 ∧ Q f = 0 ∧ R f = 3*D/4 := by
  classical
  let pred := fun k : ℕ => ∃ f : C, Good D f ∧ (P f).natAbs = k
  have he : ∃ k, pred k := by obtain ⟨f,hf⟩ := hex; exact ⟨_,f,hf,rfl⟩
  obtain ⟨f,hf,hmin⟩ := Nat.find_spec he
  have hp := nonzeroP hD hf
  have ha : 0 < (P f).natAbs := by omega
  let k : ℤ := -((Q f + |P f|) / (2*|P f|)) * (if 0 < P f then 1 else -1)
  let g := T f 1 k 0 1
  have hg := move hf 1 k 0 1 (by ring)
  obtain ⟨hp',hq',hr'⟩ := hshift f k
  have hq : |Q g| ≤ |P g| := by
    have hab : 0 < |P f| := abs_pos.mpr hp
    have hdiv := Int.emod_add_mul_ediv (Q f + |P f|) (2*|P f|)
    have hl := Int.emod_nonneg (Q f + |P f|) (by omega : 2*|P f| ≠ 0)
    have hu := Int.emod_lt_of_pos (Q f + |P f|) (by omega : 0 < 2*|P f|)
    change P g = P f at hp'
    change Q g = Q f + 2*P f*k at hq'
    rw [hp',hq',abs_le]
    unfold k
    by_cases t : 0 < P f
    · simp [t, abs_of_pos t] at hdiv hl hu ⊢
      constructor <;> nlinarith
    · have t' : P f < 0 := by omega
      simp [t, abs_of_neg t'] at hdiv hl hu ⊢
      constructor <;> nlinarith
  have hr : (P g).natAbs ≤ (R g).natAbs := by
    have hs := move hg 0 (-1) 1 0 (by norm_num)
    have hm := Nat.find_min' he (show pred (P (T g 0 (-1) 1 0)).natAbs from ⟨_,hs,rfl⟩)
    rw [hswap] at hm
    rw [← hmin, ← hp'] at hm
    exact hm
  have hq2 : Q g^2 ≤ P g^2 := (Int.natAbs_le_iff_sq_le).mp (by exact_mod_cast (show (↑(Q g).natAbs : ℤ) ≤ ↑(P g).natAbs by simpa only [Int.abs_eq_natAbs] using hq))
  have hr2 := Int.natAbs_le_iff_sq_le.mp hr
  have hpr : P g^2 ≤ |P g*R g| := by
    rw [abs_mul, ← sq_abs (P g), pow_two]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs]
    exact_mod_cast hr
  have e := PQ g
  rw [hg.1] at e
  have hpb : (P g).natAbs ≤ 4 := by
    rcases hD with h|h <;> rw [h] at e <;>
      by_cases hsign : 0 ≤ P g*R g <;>
      first | rw [abs_of_nonneg hsign] at hpr | rw [abs_of_neg (by omega : P g*R g<0)] at hpr
    all_goals
      have hsq : P g^2 ≤ 16 := by nlinarith
      by_contra! hh
      have ht := Int.natAbs_le_iff_sq_le.mp (show (5:ℤ).natAbs ≤ (P g).natAbs by omega)
      norm_num at ht
      omega
  have hpmod := hg.2.1 1 0
  simp [H] at hpmod
  have hp3 : P g % 3 = 0 ∨ P g % 3 = 1 := by
    have h : g.b = 3*(g.b/3)+ g.b%3 := by omega
    have hl := Int.emod_nonneg g.b (by norm_num : (3:ℤ) ≠ 0)
    have hu := Int.emod_lt_of_pos g.b (by norm_num : (0:ℤ) < 3)
    unfold P
    rw [h]
    generalize g.b%3 = r at hl hu ⊢
    interval_cases r <;> ring_nf <;> omega
  have hpn := nonzeroP hD hg
  have hb1 : -4 ≤ P g := by omega
  have hb2 : P g ≤ 4 := by omega
  have hqa : (Q g).natAbs ≤ (P g).natAbs := by
    exact_mod_cast (show (↑(Q g).natAbs : ℤ) ≤ ↑(P g).natAbs by simpa only [Int.abs_eq_natAbs] using hq)
  have hqc1 : -4 ≤ Q g := by omega
  have hqc2 : Q g ≤ 4 := by omega
  have classify : (P g = 1 ∧ Q g = 0 ∧ R g = 3*D/4) ∨
      (D = 16 ∧ P g = 4 ∧ (Q g = 4 ∨ Q g = -4) ∧ R g = 4) ∨
      (D = -16 ∧ P g = -3 ∧ Q g = 0 ∧ R g = 4) := by
    have hc := core g
    rw [hg.1] at hc
    rcases hD with hD|hD <;> rw [hD] at e hc ⊢ <;>
      interval_cases (P g) <;> interval_cases (Q g) <;>
      (try norm_num at e) <;> (try norm_num at hpmod) <;> (try norm_num at hp3) <;>
      (try norm_num at hqa) <;> (try norm_num at hpn) <;> (try norm_num at hr) <;>
      (try norm_num at hc) <;> (try norm_num) <;>
      first | omega | nlinarith [sq_nonneg g.a, sq_nonneg g.b]
  rcases classify with h|h|h
  · exact ⟨g,hg,h⟩
  · obtain ⟨_,hP,hQ,hR⟩ := h
    obtain ⟨x,y,_,hy⟩ := hg.2.2
    have hh : H g x y = 4*(x^2 + (Q g/4)*x*y + y^2) := by
      rcases hQ with hQ|hQ <;> simp only [H,hP,hQ,hR] <;> norm_num <;> ring
    rw [hh] at hy
    omega
  · obtain ⟨hD,hP,hQ,hR⟩ := h
    refine ⟨T g 1 (-4) 1 (-3),move hg 1 (-4) 1 (-3) (by norm_num),?_⟩
    have ht := TH g 1 (-4) 1 (-3) 1 0
    have hu := TH g 1 (-4) 1 (-3) 0 1
    have hv := TH g 1 (-4) 1 (-3) 1 1
    norm_num [H,hP,hQ,hR,hD] at ht hu hv ⊢
    omega

lemma reduced {D : ℤ} (hD : D = 16 ∨ D = -16) (hex : ∃ f, Good D f) :
    ∃ f, Good D f ∧ P f = 1 ∧ Q f = 0 ∧ R f = 3*D/4 ∧ f.a = 0 := by
  classical
  let pred := fun k : ℕ => ∃ f : C, Good D f ∧ P f = 1 ∧ Q f = 0 ∧ R f = 3*D/4 ∧ f.a.natAbs = k
  have he : ∃ k, pred k := by obtain ⟨f,hf,hp,hq,hr⟩ := bounded hD hex; exact ⟨_,f,hf,hp,hq,hr,rfl⟩
  obtain ⟨f,hf,hp,hq,hr,hmin⟩ := Nat.find_spec he
  refine ⟨f,hf,hp,hq,hr,?_⟩
  have hc := core f
  rw [hp,hq,hf.1] at hc
  rcases hD with hD|hD
  · rw [hD] at hc
    by_contra hn
    have h : 1 ≤ f.a^2 := by
      have ht := Int.natAbs_le_iff_sq_le.mp (show (1:ℤ).natAbs ≤ f.a.natAbs by omega)
      exact (show (1:ℤ)^2 ≤ f.a^2 from ht)
    nlinarith [sq_nonneg (2*f.b*1-3*f.a*0)]
  · rw [hD] at hc hr
    norm_num at hc hr
    have hb : f.b^2 = 108*f.a^2+1 := by nlinarith
    have hC : f.c = 36*f.a := by have h := crel f; rw [hp,hq,hr] at h; linarith
    have hE : f.d = 4*f.b := by have h := drel f; rw [hp,hq,hr] at h; linarith
    by_contra hn
    have ha3 : 3 ≤ |f.a| := by
      by_contra! h
      have h' := abs_lt.mp h
      have h1 : -2 ≤ f.a := by omega
      have h2 : f.a ≤ 2 := by omega
      interval_cases (f.a) <;> norm_num at hb hn
      all_goals
        have hl : -21 ≤ f.b := by by_contra! h; nlinarith [sq_nonneg (f.b+22)]
        have hu : f.b ≤ 21 := by by_contra! h; nlinarith [sq_nonneg (f.b-22)]
        interval_cases (f.b) <;> norm_num at hb
    let A := |f.a|
    let B := |f.b|
    have hA : 3 ≤ A := ha3
    have hB : 0 ≤ B := abs_nonneg _
    have heq : B^2 = 108*A^2+1 := by dsimp [A,B]; simpa [sq_abs] using hb
    have hl : 1350*A < 130*B := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1350*A+130*B by positivity)]
    have hu : 130*B < 1352*A := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1352*A+130*B by positivity),
        mul_nonneg (show 0 ≤ A-3 by omega) (show 0 ≤ A+3 by omega)]
    let t : ℤ := if 0 ≤ f.a*f.b then -1 else 1
    have ht : t = -1 ∨ t = 1 := by by_cases h : 0 ≤ f.a*f.b <;> simp [t,h]
    let g := T f 7 (24*t) (2*t) 7
    have hg : Good D g := move hf _ _ _ _ (by rcases ht with h|h <;> norm_num [h])
    have hgp : P g = 1 ∧ Q g = 0 ∧ R g = -12 := by
      have h1 := TH f 7 (24*t) (2*t) 7 1 0
      have h2 := TH f 7 (24*t) (2*t) 7 0 1
      have h3 := TH f 7 (24*t) (2*t) 7 1 1
      rcases ht with h|h <;> norm_num [g,H,hp,hq,hr,h] at h1 h2 h3 ⊢ <;> omega
    have hga : g.a = 1351*f.a + 130*t*f.b := by
      rcases ht with h|h <;> simp [g,T,F,hC,hE,h] <;> ring
    have hlt : g.a.natAbs < f.a.natAbs := by
      have hh : |g.a| < |f.a| := by
        rw [hga,abs_lt]
        by_cases ha : 0 ≤ f.a <;> by_cases hb' : 0 ≤ f.b
        · have hsign := mul_nonneg ha hb'
          simp [A,B,abs_of_nonneg ha,abs_of_nonneg hb',t,hsign] at hl hu ⊢
          constructor <;> linarith
        · have hsign := mul_neg_of_pos_of_neg (show 0 < f.a by omega) (show f.b<0 by omega)
          simp [A,B,abs_of_nonneg ha,abs_of_neg (show f.b<0 by omega),t,not_le.mpr hsign] at hl hu ⊢
          constructor <;> linarith
        · have hbn : f.b ≠ 0 := by intro h; rw [h] at hb; nlinarith
          have hsign := mul_neg_of_neg_of_pos (show f.a<0 by omega) (show 0<f.b by omega)
          simp [A,B,abs_of_neg (show f.a<0 by omega),abs_of_nonneg hb',t,not_le.mpr hsign] at hl hu ⊢
          constructor <;> linarith
        · have hsign := le_of_lt (mul_pos_of_neg_of_neg (show f.a<0 by omega) (show f.b<0 by omega))
          simp [A,B,abs_of_neg (show f.a<0 by omega),abs_of_neg (show f.b<0 by omega),t,hsign] at hl hu ⊢
          constructor <;> linarith
      rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at hh
      exact_mod_cast hh
    have hm := Nat.find_min' he (show pred g.a.natAbs from ⟨g,hg,hgp.1,hgp.2.1,by rw [hgp.2.2,hD]; norm_num,rfl⟩)
    omega

lemma impossible {D : ℤ} (hD : D = 16 ∨ D = -16) (hex : ∃ f, Good D f) : False := by
  obtain ⟨f,hf,hp,hq,hr,ha⟩ := reduced hD hex
  have hb : f.b^2=1 := by simpa [P,ha] using hp
  have hc : f.c=0 := by have h := crel f; rw [hp,hq,ha] at h; linarith
  have hb' : f.b = 1 ∨ f.b = -1 := by
    have h : (f.b-1)*(f.b+1)=0 := by nlinarith
    rcases mul_eq_zero.mp h with h|h <;> omega
  obtain ⟨x,y,hx,hy⟩ := hf.2.2
  have hd := drel f
  rw [hp,hq,hc] at hd
  have hydiv : y ∣ 4 := by
    refine ⟨f.b*x^2+f.d*y^2,?_⟩
    calc
      4 = F f x y := hx.symm
      _ = _ := by simp [F,ha,hc]; ring
  have hyn : 0 < y.natAbs := by
    by_contra! h
    have hz : y=0 := by omega
    simp [F,ha,hc,hz] at hx
  have hyb := Int.natAbs_le_of_dvd_ne_zero hydiv (by norm_num)
  norm_num at hyb
  have hy1 : -4 ≤ y := by omega
  have hy2 : y ≤ 4 := by omega
  rcases hD with hD|hD <;> rcases hb' with hb'|hb' <;>
    norm_num [hD,hb'] at hr hd <;>
    have hd' : f.d = -f.b*D/4 := by rw [hb',hD]; norm_num; omega
  all_goals
    norm_num [F,ha,hc,hb',hd',hD] at hx
    have hy' : x^2 % 2 = 1 := by
      simp only [H,hp,hq,hr] at hy
      ring_nf at hy
      omega
    interval_cases y <;> (try norm_num at hx) <;> (try norm_num at hy')
    all_goals try omega
    all_goals
      have xl : -9 ≤ x := by by_contra! h; nlinarith [sq_nonneg (x+10)]
      have xu : x ≤ 9 := by by_contra! h; nlinarith [sq_nonneg (x-10)]
      interval_cases x <;> (try norm_num at hx) <;> (try norm_num at hy')

end OMA.P_mo_353877

open OMA.P_mo_353877

theorem OMA.solution : type_of% @OMA.S_mo_353877.main := by
  intro W h
  have hd : W.Δ = 1 ∨ W.Δ = -1 := by
    have h' := Int.isUnit_iff_abs_eq.mp h
    by_cases h0 : 0 ≤ W.Δ
    · rw [abs_of_nonneg h0] at h'; exact Or.inl h'
    · rw [abs_of_neg (by omega : W.Δ < 0)] at h'; exact Or.inr (by omega)
  have ha : W.a₁ % 2 = 1 := by
    by_contra! h
    have he : W.a₁ % 2 = 0 := by omega
    obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr he
    have h2 : 4 ∣ W.b₂ := by
      refine ⟨u^2+W.a₂,?_⟩
      rw [WeierstrassCurve.b₂,hu]; ring
    have h4 : 2 ∣ W.b₄ := by
      refine ⟨W.a₄+u*W.a₃,?_⟩
      rw [WeierstrassCurve.b₄,hu]; ring
    obtain ⟨v,hv⟩ := h2
    obtain ⟨w,hw⟩ := h4
    have e : W.Δ % 8 = (-27*W.b₆^2)%8 := by
      rw [WeierstrassCurve.Δ,hv,hw]
      ring_nf
      omega
    have hl := Int.emod_nonneg W.b₆ (by norm_num : (8:ℤ) ≠ 0)
    have hu := Int.emod_lt_of_pos W.b₆ (by norm_num : (0:ℤ)<8)
    have hz : W.b₆ = 8*(W.b₆/8)+ (W.b₆%8) := by omega
    rw [hz] at e
    generalize W.b₆%8 = r at e hl hu
    interval_cases r <;> ring_nf at e <;> rcases hd with hd|hd <;> omega
  apply impossible (D:=16*W.Δ) (by rcases hd with hd|hd <;> simp [hd])
  refine ⟨W.twoTorsionPolynomial,W.twoTorsionPolynomial_discr,?_,1,0,?_,?_⟩
  · intro x y
    have ha' : W.a₁ = 2*(W.a₁/2)+1 := by omega
    have e : H W.twoTorsionPolynomial x y % 4 = (W.a₁*x+W.a₃*y)^2 % 4 := by
      simp only [H,P,Q,R,WeierstrassCurve.twoTorsionPolynomial,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆]
      rw [ha']
      ring_nf
      omega
    rw [e]
    generalize W.a₁*x+W.a₃*y = z
    have hz : z = 2*(z/2)+(z%2) := by omega
    have ht : z%2=0 ∨ z%2=1 := by omega
    rcases ht with ht|ht <;> rw [hz,ht] <;> ring_nf <;> omega
  · simp [F,WeierstrassCurve.twoTorsionPolynomial]
  · have ha' : W.a₁ = 2*(W.a₁/2)+1 := by omega
    simp [H,P,WeierstrassCurve.twoTorsionPolynomial,WeierstrassCurve.b₂]
    rw [ha']; ring_nf; omega
