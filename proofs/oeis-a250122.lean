import OMAStatements.S_oeis_a250122

open OMA.S_oeis_a250122

namespace OMA.P_oeis_a250122

abbrev V := ℤ × ℤ × Bool × Fin 3

abbrev originV : V := (0, 0, false, 0)

abbrev aFG : FreeGroup (Fin 2) := FreeGroup.of (0 : Fin 2)
abbrev bFG : FreeGroup (Fin 2) := FreeGroup.of (1 : Fin 2)
abbrev relsFG : Set (FreeGroup (Fin 2)) := {aFG ^ 2, bFG ^ 3, (aFG * bFG) ^ 6}
abbrev Nrel : Subgroup (FreeGroup (Fin 2)) := Subgroup.normalClosure relsFG
abbrev G := FreeGroup (Fin 2) ⧸ Nrel
abbrev sG : G := QuotientGroup.mk' Nrel aFG
abbrev tG : G := QuotientGroup.mk' Nrel bFG
abbrev gensG : Set G := {sG, tG, tG⁻¹}

/-! Part 1: Explicit semidirect product P6 and isomorphism G ≃* P6 -/

structure P6 where
  a : ℤ
  b : ℤ
  k : Fin 6
  deriving DecidableEq

lemma P6.ext {x y : P6} (ha : x.a = y.a) (hb : x.b = y.b) (hk : x.k = y.k) : x = y := by
  cases x; cases y; simp_all

def rot (k : Fin 6) (p : ℤ × ℤ) : ℤ × ℤ :=
  match k with
  | ⟨0, _⟩ => (p.1, p.2)
  | ⟨1, _⟩ => (-p.2, p.1 + p.2)
  | ⟨2, _⟩ => (-p.1 - p.2, p.1)
  | ⟨3, _⟩ => (-p.1, -p.2)
  | ⟨4, _⟩ => (p.2, -p.1 - p.2)
  | ⟨5, _⟩ => (p.1 + p.2, -p.1)

lemma rot_zero (p : ℤ × ℤ) : rot 0 p = p := rfl

lemma rot_add_vec (k : Fin 6) (a₁ b₁ a₂ b₂ : ℤ) :
    rot k (a₁ + a₂, b₁ + b₂) =
      ((rot k (a₁, b₁)).1 + (rot k (a₂, b₂)).1, (rot k (a₁, b₁)).2 + (rot k (a₂, b₂)).2) := by
  apply Prod.ext <;> fin_cases k <;> simp [rot] <;> omega

lemma rot_comp (k₁ k₂ : Fin 6) (p : ℤ × ℤ) :
    rot k₁ (rot k₂ p) = rot (k₁ + k₂) p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> fin_cases k₁ <;> fin_cases k₂ <;> simp [rot] <;> omega

lemma rot_neg_cancel (k : Fin 6) (p : ℤ × ℤ) :
    rot (-k) (rot k p) = p := by
  rw [rot_comp, neg_add_cancel, rot_zero]

lemma rot_neg_vec (k : Fin 6) (a b : ℤ) :
    rot k (-a, -b) = (-(rot k (a, b)).1, -(rot k (a, b)).2) := by
  apply Prod.ext <;> fin_cases k <;> simp [rot] <;> omega

lemma rot_zero_vec (k : Fin 6) : rot k (0, 0) = (0, 0) := by
  fin_cases k <;> simp [rot]

instance : Group P6 where
  one := ⟨0, 0, 0⟩
  mul x y :=
    let r := rot x.k (y.a, y.b)
    ⟨x.a + r.1, x.b + r.2, x.k + y.k⟩
  inv x :=
    let r := rot (-x.k) (-x.a, -x.b)
    ⟨r.1, r.2, -x.k⟩
  mul_assoc x y z := by
    apply P6.ext
    · change (x.a + (rot x.k (y.a, y.b)).1) + (rot (x.k + y.k) (z.a, z.b)).1 =
        x.a + (rot x.k (y.a + (rot y.k (z.a, z.b)).1, y.b + (rot y.k (z.a, z.b)).2)).1
      rw [rot_add_vec, rot_comp]; omega
    · change (x.b + (rot x.k (y.a, y.b)).2) + (rot (x.k + y.k) (z.a, z.b)).2 =
        x.b + (rot x.k (y.a + (rot y.k (z.a, z.b)).1, y.b + (rot y.k (z.a, z.b)).2)).2
      rw [rot_add_vec, rot_comp]; omega
    · exact add_assoc x.k y.k z.k
  one_mul x := by
    apply P6.ext
    · change 0 + (rot 0 (x.a, x.b)).1 = x.a; rw [rot_zero]; omega
    · change 0 + (rot 0 (x.a, x.b)).2 = x.b; rw [rot_zero]; omega
    · exact zero_add x.k
  mul_one x := by
    apply P6.ext
    · change x.a + (rot x.k (0, 0)).1 = x.a; rw [rot_zero_vec]; omega
    · change x.b + (rot x.k (0, 0)).2 = x.b; rw [rot_zero_vec]; omega
    · exact add_zero x.k
  inv_mul_cancel x := by
    apply P6.ext
    · change (rot (-x.k) (-x.a, -x.b)).1 + (rot (-x.k) (x.a, x.b)).1 = 0
      rw [rot_neg_vec]; omega
    · change (rot (-x.k) (-x.a, -x.b)).2 + (rot (-x.k) (x.a, x.b)).2 = 0
      rw [rot_neg_vec]; omega
    · exact neg_add_cancel x.k

def sP6 : P6 := ⟨1, 0, 3⟩
def tP6 : P6 := ⟨1, 0, 2⟩

lemma sP6_sq : sP6 ^ 2 = 1 := by decide
lemma tP6_cube : tP6 ^ 3 = 1 := by decide
lemma stP6_six : (sP6 * tP6) ^ 6 = 1 := by decide

def phiFG : FreeGroup (Fin 2) →* P6 :=
  FreeGroup.lift (fun i => if i = 0 then sP6 else tP6)

lemma phiFG_a : phiFG aFG = sP6 := by
  simp [phiFG, aFG]

lemma phiFG_b : phiFG bFG = tP6 := by
  simp [phiFG, bFG]

lemma rels_le_ker : Nrel ≤ phiFG.ker := by
  apply Subgroup.normalClosure_le_normal
  intro x hx
  simp only [relsFG, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · simp [MonoidHom.mem_ker, map_pow, phiFG_a, sP6_sq]
  · simp [MonoidHom.mem_ker, map_pow, phiFG_b, tP6_cube]
  · simp [MonoidHom.mem_ker, map_pow, map_mul, phiFG_a, phiFG_b, stP6_six]

def phi : G →* P6 :=
  QuotientGroup.lift Nrel phiFG (fun x hx => rels_le_ker hx)

lemma phi_sG : phi sG = sP6 := by
  simp [phi, sG, phiFG_a]

lemma phi_tG : phi tG = tP6 := by
  simp [phi, tG, phiFG_b]

lemma sG_sq : sG ^ 2 = 1 := by
  have h : aFG ^ 2 ∈ Nrel := Subgroup.subset_normalClosure (by simp [relsFG])
  simpa [sG, map_pow] using (QuotientGroup.eq_one_iff (aFG ^ 2)).mpr h

lemma tG_cube : tG ^ 3 = 1 := by
  have h : bFG ^ 3 ∈ Nrel := Subgroup.subset_normalClosure (by simp [relsFG])
  simpa [tG, map_pow] using (QuotientGroup.eq_one_iff (bFG ^ 3)).mpr h

lemma stG_six : (sG * tG) ^ 6 = 1 := by
  have h : (aFG * bFG) ^ 6 ∈ Nrel := Subgroup.subset_normalClosure (by simp [relsFG])
  simpa [sG, tG, map_pow, map_mul] using (QuotientGroup.eq_one_iff ((aFG * bFG) ^ 6)).mpr h

def rG : G := (sG * tG)⁻¹
def XG : G := sG * rG ^ 3
def YG : G := rG * XG * rG⁻¹

lemma sG_inv : sG⁻¹ = sG := by
  have h : sG * sG = 1 := by simpa [sq] using sG_sq
  exact inv_eq_of_mul_eq_one_left h

lemma rG_six : rG ^ 6 = 1 := by
  rw [rG, inv_pow, stG_six, inv_one]

lemma rG_pow_three_inv : (rG ^ 3)⁻¹ = rG ^ 3 := by
  apply inv_eq_of_mul_eq_one_left
  rw [← pow_add]
  exact rG_six

lemma rG_pow_add_mod6 (k₁ k₂ : Fin 6) : rG ^ k₁.val * rG ^ k₂.val = rG ^ (k₁ + k₂).val := by
  rw [← pow_add]
  have hsum : k₁.val + k₂.val = (k₁ + k₂).val ∨ k₁.val + k₂.val = (k₁ + k₂).val + 6 := by
    have h1 := k₁.isLt
    have h2 := k₂.isLt
    change k₁.val + k₂.val = (k₁.val + k₂.val) % 6 ∨ k₁.val + k₂.val = (k₁.val + k₂.val) % 6 + 6
    omega
  rcases hsum with h | h
  · rw [h]
  · rw [h, pow_add, rG_six, mul_one]

lemma conj_r3_X : rG ^ 3 * XG * (rG ^ 3)⁻¹ = XG⁻¹ := by
  rw [rG_pow_three_inv]
  simp only [XG, mul_inv_rev, sG_inv, rG_pow_three_inv]
  have h : rG ^ 3 * (sG * rG ^ 3) * rG ^ 3 = rG ^ 3 * sG * (rG ^ 3 * rG ^ 3) := by group
  rw [h, ← pow_add, rG_six, mul_one]

lemma conj_r3_Y : rG ^ 3 * YG * (rG ^ 3)⁻¹ = YG⁻¹ := by
  have h1 : rG ^ 3 * YG * (rG ^ 3)⁻¹ = rG * (rG ^ 3 * XG * (rG ^ 3)⁻¹) * rG⁻¹ := by
    simp only [YG]
    group
  rw [h1, conj_r3_X]
  simp only [YG]
  group

lemma tG_eq : tG = XG * rG ^ 2 := by
  have hst : sG * tG = rG⁻¹ := by simp [rG]
  have ht : tG = sG * rG⁻¹ := by
    calc tG = sG * (sG * tG) := by rw [← mul_assoc, ← sq, sG_sq, one_mul]
      _ = sG * rG⁻¹ := by rw [hst]
  rw [ht, XG, mul_assoc]
  congr 1
  have : rG ^ 3 * rG ^ 2 * rG = 1 := by
    rw [← pow_add, ← pow_succ, rG_six]
  exact (eq_inv_of_mul_eq_one_left this).symm

lemma X_Z_Yinv : XG * (rG * YG * rG⁻¹) * YG⁻¹ = 1 := by
  have h1 : tG ^ 3 = 1 := tG_cube
  rw [tG_eq] at h1
  have h2 : (XG * rG ^ 2) ^ 3 =
      XG * (rG ^ 2 * XG * (rG ^ 2)⁻¹) * (rG ^ 4 * XG * (rG ^ 4)⁻¹) * rG ^ 6 := by
    have h6 : rG ^ 6 = rG ^ 4 * rG ^ 2 := by rw [← pow_add]
    have h4 : rG ^ 4 = rG ^ 2 * rG ^ 2 := by rw [← pow_add]
    rw [pow_succ, pow_succ, pow_one, h6, h4]
    group
  rw [h2, rG_six, mul_one] at h1
  have hZ : rG ^ 2 * XG * (rG ^ 2)⁻¹ = rG * YG * rG⁻¹ := by
    simp only [YG, pow_succ, pow_zero, one_mul, mul_inv_rev]
    group
  have hY : rG ^ 4 * XG * (rG ^ 4)⁻¹ = YG⁻¹ := by
    have : rG ^ 4 * XG * (rG ^ 4)⁻¹ = rG ^ 3 * YG * (rG ^ 3)⁻¹ := by
      simp only [YG, pow_succ, pow_zero, one_mul, mul_inv_rev]
      group
    rw [this, conj_r3_Y]
  rw [hZ, hY] at h1
  exact h1

lemma conj_r_Y_left : rG * YG * rG⁻¹ = XG⁻¹ * YG := by
  have h := X_Z_Yinv
  calc rG * YG * rG⁻¹ = XG⁻¹ * (XG * (rG * YG * rG⁻¹) * YG⁻¹) * YG := by group
    _ = XG⁻¹ * 1 * YG := by rw [h]
    _ = XG⁻¹ * YG := by group

lemma conj_r_Y_right : rG * YG * rG⁻¹ = YG * XG⁻¹ := by
  have h := X_Z_Yinv
  have hc : rG ^ 3 * (XG * (rG * YG * rG⁻¹) * YG⁻¹) * (rG ^ 3)⁻¹ = 1 := by
    rw [h]; group
  have hZ : rG ^ 3 * (rG * YG * rG⁻¹) * (rG ^ 3)⁻¹ = (rG * YG * rG⁻¹)⁻¹ := by
    have : rG ^ 3 * (rG * YG * rG⁻¹) * (rG ^ 3)⁻¹ = rG * (rG ^ 3 * YG * (rG ^ 3)⁻¹) * rG⁻¹ := by
      group
    rw [this, conj_r3_Y]
    group
  have hprod : rG ^ 3 * (XG * (rG * YG * rG⁻¹) * YG⁻¹) * (rG ^ 3)⁻¹ =
      (rG ^ 3 * XG * (rG ^ 3)⁻¹) * (rG ^ 3 * (rG * YG * rG⁻¹) * (rG ^ 3)⁻¹) *
        (rG ^ 3 * YG * (rG ^ 3)⁻¹)⁻¹ := by
    group
  rw [hprod, conj_r3_X, hZ, conj_r3_Y, inv_inv] at hc
  have hinv : (XG⁻¹ * (rG * YG * rG⁻¹)⁻¹ * YG)⁻¹ = 1 := by rw [hc, inv_one]
  have hexp : (XG⁻¹ * (rG * YG * rG⁻¹)⁻¹ * YG)⁻¹ = YG⁻¹ * (rG * YG * rG⁻¹) * XG := by group
  rw [hexp] at hinv
  calc rG * YG * rG⁻¹ = YG * (YG⁻¹ * (rG * YG * rG⁻¹) * XG) * XG⁻¹ := by group
    _ = YG * 1 * XG⁻¹ := by rw [hinv]
    _ = YG * XG⁻¹ := by group

lemma commute_X_Y : Commute XG YG := by
  have h : XG⁻¹ * YG = YG * XG⁻¹ := conj_r_Y_left.symm.trans conj_r_Y_right
  change XG * YG = YG * XG
  calc XG * YG = XG * (YG * XG⁻¹) * XG := by group
    _ = XG * (XG⁻¹ * YG) * XG := by rw [← h]
    _ = YG * XG := by group

lemma conj_r_XY (a b : ℤ) :
    rG * (XG ^ a * YG ^ b) * rG⁻¹ = XG ^ (-b) * YG ^ (a + b) := by
  have h1 : rG * (XG ^ a * YG ^ b) * rG⁻¹ =
      (rG * XG * rG⁻¹) ^ a * (rG * YG * rG⁻¹) ^ b := by
    rw [conj_zpow, conj_zpow]
    group
  rw [h1, show rG * XG * rG⁻¹ = YG from rfl, conj_r_Y_right]
  have hcomm : Commute YG XG⁻¹ := commute_X_Y.symm.inv_right
  rw [hcomm.mul_zpow, inv_zpow, ← zpow_neg]
  have hc3 : Commute (YG ^ (a + b)) (XG ^ (-b)) :=
    Commute.zpow_zpow commute_X_Y.symm (a + b) (-b)
  rw [← mul_assoc, ← zpow_add, hc3.eq]

lemma conj_r_pow_succ (n : ℕ) (x : G) :
    rG ^ (n + 1) * x * (rG ^ (n + 1))⁻¹ = rG * (rG ^ n * x * (rG ^ n)⁻¹) * rG⁻¹ := by
  rw [pow_succ', mul_inv_rev]
  group

lemma conj_rk_XY (k : Fin 6) (a b : ℤ) :
    rG ^ k.val * (XG ^ a * YG ^ b) * (rG ^ k.val)⁻¹ =
      XG ^ (rot k (a, b)).1 * YG ^ (rot k (a, b)).2 := by
  fin_cases k <;> dsimp only <;> simp only [rot]
  · simp
  · simpa using conj_r_XY a b
  · rw [conj_r_pow_succ 1, pow_one, conj_r_XY, conj_r_XY]
    congr 1 <;> congr 1 <;> omega
  · rw [conj_r_pow_succ 2, conj_r_pow_succ 1, pow_one, conj_r_XY, conj_r_XY, conj_r_XY]
    congr 1 <;> congr 1 <;> omega
  · rw [conj_r_pow_succ 3, conj_r_pow_succ 2, conj_r_pow_succ 1, pow_one,
      conj_r_XY, conj_r_XY, conj_r_XY, conj_r_XY]
    congr 1 <;> congr 1 <;> omega
  · rw [conj_r_pow_succ 4, conj_r_pow_succ 3, conj_r_pow_succ 2, conj_r_pow_succ 1, pow_one,
      conj_r_XY, conj_r_XY, conj_r_XY, conj_r_XY, conj_r_XY]
    congr 1 <;> congr 1 <;> omega

def psi : P6 →* G where
  toFun g := XG ^ g.a * YG ^ g.b * rG ^ g.k.val
  map_one' := by
    change XG ^ (0 : ℤ) * YG ^ (0 : ℤ) * rG ^ (0 : ℕ) = 1
    simp
  map_mul' x y := by
    have hconj : rG ^ x.k.val * (XG ^ y.a * YG ^ y.b) =
        XG ^ (rot x.k (y.a, y.b)).1 * YG ^ (rot x.k (y.a, y.b)).2 * rG ^ x.k.val := by
      calc rG ^ x.k.val * (XG ^ y.a * YG ^ y.b)
          = (rG ^ x.k.val * (XG ^ y.a * YG ^ y.b) * (rG ^ x.k.val)⁻¹) * rG ^ x.k.val := by group
        _ = XG ^ (rot x.k (y.a, y.b)).1 * YG ^ (rot x.k (y.a, y.b)).2 * rG ^ x.k.val := by
            rw [conj_rk_XY]
    have hcomm : Commute (YG ^ x.b) (XG ^ (rot x.k (y.a, y.b)).1) :=
      Commute.zpow_zpow commute_X_Y.symm x.b (rot x.k (y.a, y.b)).1
    calc XG ^ (x.a + (rot x.k (y.a, y.b)).1) * YG ^ (x.b + (rot x.k (y.a, y.b)).2) *
          rG ^ (x.k + y.k).val
        = XG ^ x.a * XG ^ (rot x.k (y.a, y.b)).1 * (YG ^ x.b * YG ^ (rot x.k (y.a, y.b)).2) *
          (rG ^ x.k.val * rG ^ y.k.val) := by
            rw [zpow_add, zpow_add, rG_pow_add_mod6]
      _ = XG ^ x.a * YG ^ x.b * (XG ^ (rot x.k (y.a, y.b)).1 * YG ^ (rot x.k (y.a, y.b)).2 *
          rG ^ x.k.val) * rG ^ y.k.val := by
            simp only [mul_assoc]
            congr 1
            rw [← mul_assoc (XG ^ _), ← hcomm.eq, mul_assoc]
      _ = XG ^ x.a * YG ^ x.b * (rG ^ x.k.val * (XG ^ y.a * YG ^ y.b)) * rG ^ y.k.val := by
            rw [← hconj]
      _ = (XG ^ x.a * YG ^ x.b * rG ^ x.k.val) * (XG ^ y.a * YG ^ y.b * rG ^ y.k.val) := by
            group

lemma psi_sP6 : psi sP6 = sG := by
  simp only [psi, MonoidHom.coe_mk, OneHom.coe_mk, sP6, zpow_one, zpow_zero, mul_one]
  change XG * rG ^ 3 = sG
  simp only [XG, mul_assoc, ← pow_add]
  norm_num
  exact rG_six

lemma psi_tP6 : psi tP6 = tG := by
  simp only [psi, MonoidHom.coe_mk, OneHom.coe_mk, tP6, zpow_one, zpow_zero, mul_one]
  exact tG_eq.symm

lemma psi_phi (g : G) : psi (phi g) = g := by
  have hcomp : (psi.comp phi).comp (QuotientGroup.mk' Nrel) =
      (MonoidHom.id G).comp (QuotientGroup.mk' Nrel) := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i
    · change psi (phi sG) = sG
      rw [phi_sG, psi_sP6]
    · change psi (phi tG) = tG
      rw [phi_tG, psi_tP6]
  rcases QuotientGroup.mk'_surjective Nrel g with ⟨w, rfl⟩
  exact DFunLike.congr_fun hcomp w

lemma zpow_a_P6 (a : ℤ) : (⟨1, 0, 0⟩ : P6) ^ a = ⟨a, 0, 0⟩ := by
  induction a using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add, zpow_one, ih]
    apply P6.ext <;> simp [rot, HMul.hMul, Mul.mul]
  | pred n ih =>
    have hinv : (⟨1, 0, 0⟩ : P6)⁻¹ = ⟨-1, 0, 0⟩ := by decide
    rw [zpow_sub, zpow_one, ih, hinv]
    apply P6.ext <;> simp [rot, HMul.hMul, Mul.mul]
    omega

lemma zpow_b_P6 (b : ℤ) : (⟨0, 1, 0⟩ : P6) ^ b = ⟨0, b, 0⟩ := by
  induction b using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add, zpow_one, ih]
    apply P6.ext <;> simp [rot, HMul.hMul, Mul.mul]
  | pred n ih =>
    have hinv : (⟨0, 1, 0⟩ : P6)⁻¹ = ⟨0, -1, 0⟩ := by decide
    rw [zpow_sub, zpow_one, ih, hinv]
    apply P6.ext <;> simp [rot, HMul.hMul, Mul.mul]
    omega

lemma pow_k_P6 (k : Fin 6) : (⟨0, 0, 1⟩ : P6) ^ k.val = ⟨0, 0, k⟩ := by
  fin_cases k <;> decide

lemma phi_rG : phi rG = ⟨0, 0, 1⟩ := by
  simp only [rG, map_inv, map_mul, phi_sG, phi_tG]
  decide

lemma phi_XG : phi XG = ⟨1, 0, 0⟩ := by
  simp only [XG, map_mul, map_pow, phi_sG, phi_rG]
  decide

lemma phi_YG : phi YG = ⟨0, 1, 0⟩ := by
  simp only [YG, map_mul, map_inv, phi_rG, phi_XG]
  decide

lemma phi_psi (g : P6) : phi (psi g) = g := by
  simp only [psi, MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_zpow, map_pow,
    phi_XG, phi_YG, phi_rG, zpow_a_P6, zpow_b_P6, pow_k_P6]
  apply P6.ext <;> simp [rot, HMul.hMul, Mul.mul]

def eGP : G ≃* P6 where
  toFun := phi
  invFun := psi
  left_inv := psi_phi
  right_inv := phi_psi
  map_mul' := phi.map_mul

/-! Part 2: Bijection P6 ≃ V and Cayley graph isomorphism -/

def dx6 : Fin 6 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => -1
  | ⟨3, _⟩ => -1
  | ⟨4, _⟩ => -1
  | ⟨5, _⟩ => 0

def dy6 : Fin 6 → ℤ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 0

def cb6 : Fin 6 → Bool
  | ⟨0, _⟩ => false
  | ⟨1, _⟩ => true
  | ⟨2, _⟩ => false
  | ⟨3, _⟩ => true
  | ⟨4, _⟩ => false
  | ⟨5, _⟩ => true

def kf6 : Fin 6 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 1

def ofCK (c : Bool) (m : Fin 3) : Fin 6 :=
  match c, m with
  | false, ⟨0, _⟩ => 0
  | true, ⟨2, _⟩ => 1
  | false, ⟨1, _⟩ => 2
  | true, ⟨0, _⟩ => 3
  | false, ⟨2, _⟩ => 4
  | true, ⟨1, _⟩ => 5

def toV (g : P6) : V :=
  (g.a + g.b + dx6 g.k, -g.a + dy6 g.k, cb6 g.k, kf6 g.k)

def ofV (v : V) : P6 :=
  let k := ofCK v.2.2.1 v.2.2.2
  ⟨dy6 k - v.2.1, v.1 - dx6 k + v.2.1 - dy6 k, k⟩

lemma ofV_toV (g : P6) : ofV (toV g) = g := by
  rcases g with ⟨a, b, k⟩
  fin_cases k <;> apply P6.ext <;> simp [toV, ofV, dx6, dy6, cb6, kf6, ofCK] <;> omega

lemma toV_ofV (v : V) : toV (ofV v) = v := by
  rcases v with ⟨x, y, c, m⟩
  cases c <;> fin_cases m <;> simp [toV, ofV, dx6, dy6, cb6, kf6, ofCK] <;> omega

def ePV : P6 ≃ V where
  toFun := toV
  invFun := ofV
  left_inv := ofV_toV
  right_inv := toV_ofV

def eGV : G ≃ V := eGP.toEquiv.trans ePV

lemma eGV_one : eGV 1 = originV := by
  change toV (phi 1) = originV
  rw [map_one]
  decide

def sAct (u : V) : V :=
  if u.2.2.1 = false then
    (u.1 + (if u.2.2.2 = 1 then 1 else 0), u.2.1 + (if u.2.2.2 = 2 then 1 else 0), true, u.2.2.2)
  else
    (u.1 - (if u.2.2.2 = 1 then 1 else 0), u.2.1 - (if u.2.2.2 = 2 then 1 else 0), false, u.2.2.2)

def tAct (u : V) : V :=
  (u.1, u.2.1, u.2.2.1, u.2.2.2 + 1)

def tiAct (u : V) : V :=
  (u.1, u.2.1, u.2.2.1, u.2.2.2 + 2)

lemma toV_mul_sP6 (g : P6) : toV (g * sP6) = sAct (toV g) := by
  rcases g with ⟨a, b, k⟩
  fin_cases k <;> simp [toV, sAct, sP6, rot, dx6, dy6, cb6, kf6, HMul.hMul, Mul.mul] <;> omega

lemma toV_mul_tP6 (g : P6) : toV (g * tP6) = tAct (toV g) := by
  rcases g with ⟨a, b, k⟩
  fin_cases k <;> simp [toV, tAct, tP6, rot, dx6, dy6, cb6, kf6, HMul.hMul, Mul.mul] <;> omega

lemma toV_mul_tP6_inv (g : P6) : toV (g * tP6⁻¹) = tiAct (toV g) := by
  have hti : tP6⁻¹ = ⟨0, 1, 4⟩ := by decide
  rw [hti]
  rcases g with ⟨a, b, k⟩
  fin_cases k <;> simp [toV, tiAct, rot, dx6, dy6, cb6, kf6, HMul.hMul, Mul.mul] <;> omega

lemma adj_iff_acts (u v : V) :
    truncatedTiling.Adj u v ↔ v = sAct u ∨ v = tAct u ∨ v = tiAct u := by
  rcases u with ⟨x, y, c, k⟩
  rcases v with ⟨x', y', c', k'⟩
  simp only [truncatedTiling, SimpleGraph.fromRel_adj, tilingEdge, sAct, tAct, tiAct]
  cases c <;> cases c' <;> fin_cases k <;> fin_cases k' <;> simp <;> omega

lemma eGV_adj_iff (g h : G) :
    truncatedTiling.Adj (eGV g) (eGV h) ↔ ∃ x ∈ gensG, g * x = h := by
  rw [adj_iff_acts]
  have hs : sAct (eGV g) = eGV (g * sG) := by
    change sAct (toV (phi g)) = toV (phi (g * sG))
    rw [map_mul, phi_sG, toV_mul_sP6]
  have ht : tAct (eGV g) = eGV (g * tG) := by
    change tAct (toV (phi g)) = toV (phi (g * tG))
    rw [map_mul, phi_tG, toV_mul_tP6]
  have hti : tiAct (eGV g) = eGV (g * tG⁻¹) := by
    change tiAct (toV (phi g)) = toV (phi (g * tG⁻¹))
    rw [map_mul, map_inv, phi_tG, toV_mul_tP6_inv]
  rw [hs, ht, hti]
  constructor
  · rintro (h1 | h1 | h1)
    · exact ⟨sG, by simp [gensG], (eGV.injective h1).symm⟩
    · exact ⟨tG, by simp [gensG], (eGV.injective h1).symm⟩
    · exact ⟨tG⁻¹, by simp [gensG], (eGV.injective h1).symm⟩
  · rintro ⟨x, hx, rfl⟩
    simp only [gensG, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · left; rfl
    · right; left; rfl
    · right; right; rfl

lemma walk_to_word {u v : V} (w : truncatedTiling.Walk u v) :
    ∃ l : List G, l.length = w.length ∧ (∀ x ∈ l, x ∈ gensG) ∧ eGV.symm u * l.prod = eGV.symm v := by
  induction w with
  | nil =>
    exact ⟨[], rfl, by simp, by simp⟩
  | @cons a b c hab w ih =>
    rcases ih with ⟨l, hlen, hmem, hprod⟩
    have hadj : truncatedTiling.Adj (eGV (eGV.symm a)) (eGV (eGV.symm b)) := by simpa using hab
    rcases (eGV_adj_iff (eGV.symm a) (eGV.symm b)).mp hadj with ⟨x, hx, hxb⟩
    refine ⟨x :: l, ?_, ?_, ?_⟩
    · simp [hlen]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hmem y hy
    · simp only [List.prod_cons, ← mul_assoc, hxb, hprod]

lemma word_to_walk (g : G) (l : List G) (hl : ∀ x ∈ l, x ∈ gensG) :
    ∃ w : truncatedTiling.Walk (eGV g) (eGV (g * l.prod)), w.length = l.length := by
  induction l generalizing g with
  | nil =>
    exact ⟨SimpleGraph.Walk.nil.copy rfl (by simp), by rw [SimpleGraph.Walk.length_copy]; rfl⟩
  | cons x xs ih =>
    have hx : x ∈ gensG := hl x (by simp)
    have hxs : ∀ y ∈ xs, y ∈ gensG := fun y hy => hl y (by simp [hy])
    have hadj : truncatedTiling.Adj (eGV g) (eGV (g * x)) :=
      (eGV_adj_iff g (g * x)).mpr ⟨x, hx, rfl⟩
    rcases ih (g * x) hxs with ⟨w, hw⟩
    exact ⟨(SimpleGraph.Walk.cons hadj w).copy rfl (by simp [mul_assoc]), by simp [hw]⟩

lemma length_set_eq (g : G) :
    {m : ℕ | ∃ w : truncatedTiling.Walk originV (eGV g), w.length = m} =
      {m : ℕ | ∃ l : List G, l.length = m ∧ (∀ x ∈ l, x ∈ gensG) ∧ l.prod = g} := by
  ext m
  constructor
  · rintro ⟨w, rfl⟩
    rcases walk_to_word w with ⟨l, hlen, hmem, hprod⟩
    have h1 : eGV.symm originV = 1 := by
      rw [← eGV_one, Equiv.symm_apply_apply]
    rw [h1, one_mul, Equiv.symm_apply_apply] at hprod
    exact ⟨l, hlen, hmem, hprod⟩
  · rintro ⟨l, rfl, hmem, rfl⟩
    rcases word_to_walk 1 l hmem with ⟨w, hw⟩
    exact ⟨w.copy eGV_one (by simp), by simp [hw]⟩

lemma part1 (n : ℕ) :
    Set.ncard {v : V | IsLeast
      {m : ℕ | ∃ w : truncatedTiling.Walk originV v, w.length = m} n} =
    Set.ncard {g : G | IsLeast
      {m : ℕ | ∃ w : List G, w.length = m ∧ (∀ x ∈ w, x ∈ gensG) ∧ w.prod = g} n} := by
  have himg : eGV '' {g : G | IsLeast
      {m : ℕ | ∃ w : List G, w.length = m ∧ (∀ x ∈ w, x ∈ gensG) ∧ w.prod = g} n} =
      {v : V | IsLeast
        {m : ℕ | ∃ w : truncatedTiling.Walk originV v, w.length = m} n} := by
    ext v
    constructor
    · rintro ⟨g, hg, rfl⟩
      simpa [length_set_eq g] using hg
    · intro hv
      refine ⟨eGV.symm v, ?_, eGV.apply_symm_apply v⟩
      have hv' : IsLeast {m : ℕ | ∃ w : truncatedTiling.Walk originV (eGV (eGV.symm v)), w.length = m} n := by
        rw [eGV.apply_symm_apply]
        exact hv
      rw [length_set_eq (eGV.symm v)] at hv'
      exact hv'
  rw [← himg, Set.ncard_image_of_injective _ eGV.injective]

/-! Part 3: Closed-form distance formula on V -/

def hexNormZ (x y : ℤ) : ℤ :=
  max (max x (-x)) (max (max y (-y)) (max (x + y) (-(x + y))))

def offZ (x y : ℤ) (c : Bool) (k : Fin 3) : ℤ :=
  if c = false then
    match k with
    | ⟨0, _⟩ => if x + y = 0 ∧ x ≠ 0 then 1 else 0
    | ⟨1, _⟩ => if 0 ≤ x ∧ 0 ≤ x + y then 1 else if x < 0 ∧ x + y < 0 then -1 else 0
    | ⟨2, _⟩ => if 0 ≤ y ∧ 0 ≤ x + y then 1 else if y < 0 ∧ x + y < 0 then -1 else 0
  else
    match k with
    | ⟨0, _⟩ => if 0 < x + y then -1 else if x + y < 0 then 1 else if x = 0 then 1 else 2
    | ⟨1, _⟩ => if 0 < x ∧ 0 < x + y then -2 else if x ≤ 0 ∧ x + y ≤ 0 then 2 else if 0 < x + y then -1 else 1
    | ⟨2, _⟩ => if 0 < y ∧ 0 < x + y then -2 else if y ≤ 0 ∧ x + y ≤ 0 then 2 else if 0 < x + y then -1 else 1

def distZ (u : V) : ℤ :=
  4 * hexNormZ u.1 u.2.1 + offZ u.1 u.2.1 u.2.2.1 u.2.2.2

lemma distZ_nonneg (u : V) : 0 ≤ distZ u := by
  rcases u with ⟨x, y, c, k⟩
  cases c <;> fin_cases k <;> simp [distZ, hexNormZ, offZ] <;> omega

lemma distZ_origin : distZ originV = 0 := by
  decide

lemma distZ_eq_zero_iff (u : V) : distZ u = 0 ↔ u = originV := by
  rcases u with ⟨x, y, c, k⟩
  cases c <;> fin_cases k <;> simp [distZ, hexNormZ, offZ, originV] <;> omega

set_option maxHeartbeats 800000 in
lemma distZ_sAct_le (u : V) : distZ (sAct u) ≤ distZ u + 1 := by
  rcases u with ⟨x, y, c, k⟩
  cases c <;> fin_cases k <;> simp [distZ, hexNormZ, offZ, sAct] <;> omega

lemma distZ_tAct_le (u : V) : distZ (tAct u) ≤ distZ u + 1 := by
  rcases u with ⟨x, y, c, k⟩
  cases c <;> fin_cases k <;> simp [distZ, hexNormZ, offZ, tAct] <;> omega

lemma distZ_tiAct_le (u : V) : distZ (tiAct u) ≤ distZ u + 1 := by
  rcases u with ⟨x, y, c, k⟩
  cases c <;> fin_cases k <;> simp [distZ, hexNormZ, offZ, tiAct] <;> omega

lemma distZ_adj_le {u v : V} (h : truncatedTiling.Adj u v) : distZ v ≤ distZ u + 1 := by
  rw [adj_iff_acts] at h
  rcases h with rfl | rfl | rfl
  · exact distZ_sAct_le u
  · exact distZ_tAct_le u
  · exact distZ_tiAct_le u

set_option maxHeartbeats 800000 in
lemma distZ_descent (u : V) (hu : u ≠ originV) :
    distZ (sAct u) + 1 = distZ u ∨ distZ (tAct u) + 1 = distZ u ∨ distZ (tiAct u) + 1 = distZ u := by
  rcases u with ⟨x, y, c, k⟩
  cases c
  · fin_cases k
    · by_cases h1 : 0 < x + y
      · left; simp [distZ, hexNormZ, offZ, sAct]; omega
      · by_cases h2 : x < 0
        · right; left; simp [distZ, hexNormZ, offZ, tAct]; omega
        · right; right; simp [distZ, hexNormZ, offZ, tiAct, originV] at hu ⊢; omega
    · by_cases h1 : (0 ≤ x ∧ 0 < x + y) ∨ (x = 0 ∧ y = 0)
      · right; right; simp [distZ, hexNormZ, offZ, tiAct]; omega
      · by_cases h2 : (x < 0 ∧ x + y < 0) ∨ (x < 0 ∧ 0 ≤ x + y)
        · left; simp [distZ, hexNormZ, offZ, sAct]; omega
        · right; left; simp [distZ, hexNormZ, offZ, tAct]; omega
    · by_cases h1 : (0 ≤ y ∧ 0 < x + y) ∨ (x = 0 ∧ y = 0)
      · right; left; simp [distZ, hexNormZ, offZ, tAct]; omega
      · by_cases h2 : (y < 0 ∧ x + y < 0) ∨ (y < 0 ∧ 0 ≤ x + y)
        · left; simp [distZ, hexNormZ, offZ, sAct]; omega
        · right; right; simp [distZ, hexNormZ, offZ, tiAct]; omega
  · fin_cases k
    · by_cases h1 : 0 < x + y
      · by_cases h2 : 0 < x
        · right; left; simp [distZ, hexNormZ, offZ, tAct]; omega
        · right; right; simp [distZ, hexNormZ, offZ, tiAct]; omega
      · left; simp [distZ, hexNormZ, offZ, sAct]; omega
    · by_cases h1 : 0 < x
      · left; simp [distZ, hexNormZ, offZ, sAct]; omega
      · by_cases h2 : (x ≤ 0 ∧ x + y < 0) ∨ (x = 0 ∧ y = 0)
        · right; right; simp [distZ, hexNormZ, offZ, tiAct]; omega
        · right; left; simp [distZ, hexNormZ, offZ, tAct]; omega
    · by_cases h1 : 0 < y
      · left; simp [distZ, hexNormZ, offZ, sAct]; omega
      · by_cases h2 : (y ≤ 0 ∧ x + y < 0) ∨ (x = 0 ∧ y = 0)
        · right; left; simp [distZ, hexNormZ, offZ, tAct]; omega
        · right; right; simp [distZ, hexNormZ, offZ, tiAct]; omega

def distV (u : V) : ℕ := (distZ u).toNat

lemma distV_cast (u : V) : (distV u : ℤ) = distZ u :=
  Int.toNat_of_nonneg (distZ_nonneg u)

lemma walk_length_ge {u v : V} (w : truncatedTiling.Walk u v) :
    distZ v ≤ distZ u + w.length := by
  induction w with
  | nil => simp
  | @cons a b c hab w ih =>
    have h1 := distZ_adj_le hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma exists_walk_distV : ∀ d : ℕ, ∀ u : V, distV u = d →
    ∃ w : truncatedTiling.Walk originV u, w.length = d := by
  intro d
  induction d with
  | zero =>
    intro u hu
    have h0 : distZ u = 0 := by
      rw [← distV_cast, hu]; rfl
    have hu0 : u = originV := (distZ_eq_zero_iff u).mp h0
    subst hu0
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ d ih =>
    intro u hu
    have hne : u ≠ originV := by
      intro h
      subst h
      have : distZ originV = 0 := distZ_origin
      have := distV_cast originV
      omega
    have hdesc := distZ_descent u hne
    have hdu : distZ u = (d : ℤ) + 1 := by
      rw [← distV_cast, hu]; omega
    rcases hdesc with hs | ht | hti
    · have hadj : truncatedTiling.Adj (sAct u) u :=
        (adj_iff_acts u (sAct u)).mpr (Or.inl rfl) |>.symm
      have hd' : distV (sAct u) = d := by
        have := distV_cast (sAct u)
        omega
      rcases ih (sAct u) hd' with ⟨w, hw⟩
      exact ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), by simp [hw]⟩
    · have hadj : truncatedTiling.Adj (tAct u) u :=
        (adj_iff_acts u (tAct u)).mpr (Or.inr (Or.inl rfl)) |>.symm
      have hd' : distV (tAct u) = d := by
        have := distV_cast (tAct u)
        omega
      rcases ih (tAct u) hd' with ⟨w, hw⟩
      exact ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), by simp [hw]⟩
    · have hadj : truncatedTiling.Adj (tiAct u) u :=
        (adj_iff_acts u (tiAct u)).mpr (Or.inr (Or.inr rfl)) |>.symm
      have hd' : distV (tiAct u) = d := by
        have := distV_cast (tiAct u)
        omega
      rcases ih (tiAct u) hd' with ⟨w, hw⟩
      exact ⟨w.append (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), by simp [hw]⟩

lemma isLeast_walk_iff (u : V) (n : ℕ) :
    IsLeast {m : ℕ | ∃ w : truncatedTiling.Walk originV u, w.length = m} n ↔ distV u = n := by
  constructor
  · rintro ⟨⟨w, rfl⟩, hmin⟩
    have hge : distV u ≤ w.length := by
      have h1 := walk_length_ge w
      rw [distZ_origin, zero_add, ← distV_cast] at h1
      omega
    rcases exists_walk_distV (distV u) u rfl with ⟨w', hw'⟩
    have hle : w.length ≤ distV u := hmin ⟨w', hw'⟩
    omega
  · rintro rfl
    refine ⟨exists_walk_distV (distV u) u rfl, ?_⟩
    rintro m ⟨w, rfl⟩
    have h1 := walk_length_ge w
    rw [distZ_origin, zero_add, ← distV_cast] at h1
    omega

/-! Part 4: Exact coordination count via hexagonal shell parameterization -/

def hexParam (m : ℕ) (s : Fin 6) (t : Fin m) : ℤ × ℤ :=
  match s with
  | ⟨0, _⟩ => ((m : ℤ), -(m : ℤ) + (t.val : ℤ))
  | ⟨1, _⟩ => ((m : ℤ) - (t.val : ℤ), (t.val : ℤ))
  | ⟨2, _⟩ => (-(t.val : ℤ), (m : ℤ))
  | ⟨3, _⟩ => (-(m : ℤ), (m : ℤ) - (t.val : ℤ))
  | ⟨4, _⟩ => (-(m : ℤ) + (t.val : ℤ), -(t.val : ℤ))
  | ⟨5, _⟩ => ((t.val : ℤ), -(m : ℤ))

lemma hexParam_norm {m : ℕ} (s : Fin 6) (t : Fin m) :
    hexNormZ (hexParam m s t).1 (hexParam m s t).2 = (m : ℤ) := by
  have ht := t.isLt
  fin_cases s <;> simp [hexParam, hexNormZ] <;> omega

lemma hexParam_inj (m : ℕ) :
    Function.Injective (fun p : Fin 6 × Fin m => hexParam m p.1 p.2) := by
  rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ h
  have ht1 := t₁.isLt
  have ht2 := t₂.isLt
  fin_cases s₁ <;> fin_cases s₂ <;> simp [hexParam] at h
  all_goals first | (ext; rfl; omega) | omega

lemma hexParam_surj {m : ℕ} (hm : 1 ≤ m) {x y : ℤ} (hxy : hexNormZ x y = (m : ℤ)) :
    ∃ s : Fin 6, ∃ t : Fin m, hexParam m s t = (x, y) := by
  simp only [hexNormZ] at hxy
  by_cases h0 : x = (m : ℤ) ∧ y < 0
  · refine ⟨0, ⟨(y + m).toNat, by omega⟩, ?_⟩
    simp [hexParam]; omega
  · by_cases h1 : 0 < x ∧ 0 ≤ y ∧ x + y = (m : ℤ)
    · refine ⟨1, ⟨y.toNat, by omega⟩, ?_⟩
      simp [hexParam]; omega
    · by_cases h2 : y = (m : ℤ) ∧ x ≤ 0 ∧ 0 < x + y
      · refine ⟨2, ⟨(-x).toNat, by omega⟩, ?_⟩
        simp [hexParam]; omega
      · by_cases h3 : x = -(m : ℤ) ∧ 0 < y
        · refine ⟨3, ⟨(m - y).toNat, by omega⟩, ?_⟩
          simp [hexParam]; omega
        · by_cases h4 : x < 0 ∧ y ≤ 0 ∧ x + y = -(m : ℤ)
          · refine ⟨4, ⟨(-y).toNat, by omega⟩, ?_⟩
            simp [hexParam]; omega
          · refine ⟨5, ⟨x.toNat, by omega⟩, ?_⟩
            simp [hexParam]; omega

def offCorner (s : Fin 6) (c : Bool) (k : Fin 3) : ℤ :=
  offZ (hexParam 1 s ⟨0, by decide⟩).1 (hexParam 1 s ⟨0, by decide⟩).2 c k

def offEdge (s : Fin 6) (c : Bool) (k : Fin 3) : ℤ :=
  offZ (hexParam 2 s ⟨1, by decide⟩).1 (hexParam 2 s ⟨1, by decide⟩).2 c k

lemma offZ_hexParam_zero {m : ℕ} (hm : 1 ≤ m) (s : Fin 6) (c : Bool) (k : Fin 3) :
    offZ (hexParam m s ⟨0, hm⟩).1 (hexParam m s ⟨0, hm⟩).2 c k = offCorner s c k := by
  fin_cases s <;> cases c <;> fin_cases k <;>
    simp [offCorner, hexParam, offZ] <;> omega

lemma offZ_hexParam_pos {m : ℕ} (s : Fin 6) (t : Fin m) (ht : 0 < t.val) (c : Bool) (k : Fin 3) :
    offZ (hexParam m s t).1 (hexParam m s t).2 c k = offEdge s c k := by
  have hlt := t.isLt
  fin_cases s <;> cases c <;> fin_cases k <;>
    simp [offEdge, hexParam, offZ] <;> omega

def c0 (o : ℤ) : ℕ :=
  (Finset.univ.filter (fun q : Fin 6 × Bool × Fin 3 => offCorner q.1 q.2.1 q.2.2 = o)).card

def c1 (o : ℤ) : ℕ :=
  (Finset.univ.filter (fun q : Fin 6 × Bool × Fin 3 => offEdge q.1 q.2.1 q.2.2 = o)).card

lemma shell_card {m : ℕ} (hm : 1 ≤ m) (o : ℤ) :
    Set.ncard {v : V | hexNormZ v.1 v.2.1 = (m : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = o} =
      c0 o + (m - 1) * c1 o := by
  let f : Fin 6 × Fin m × Bool × Fin 3 → V :=
    fun q => ((hexParam m q.1 q.2.1).1, (hexParam m q.1 q.2.1).2, q.2.2.1, q.2.2.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨s₁, t₁, c₁, k₁⟩ ⟨s₂, t₂, c₂, k₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2, rfl, rfl⟩
    have hp : hexParam m s₁ t₁ = hexParam m s₂ t₂ := Prod.ext h1 h2
    have hst := hexParam_inj m (a₁ := (s₁, t₁)) (a₂ := (s₂, t₂)) hp
    simp only [Prod.mk.injEq] at hst
    rcases hst with ⟨rfl, rfl⟩
    rfl
  let S : Set (Fin 6 × Fin m × Bool × Fin 3) :=
    {q | offZ (hexParam m q.1 q.2.1).1 (hexParam m q.1 q.2.1).2 q.2.2.1 q.2.2.2 = o}
  have himg : f '' S = {v : V | hexNormZ v.1 v.2.1 = (m : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = o} := by
    ext ⟨x, y, c, k⟩
    constructor
    · rintro ⟨⟨s, t, c', k'⟩, hq, hEq⟩
      simp only [f, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨hexParam_norm s t, hq⟩
    · rintro ⟨hnorm, hoff⟩
      rcases hexParam_surj hm hnorm with ⟨s, t, hst⟩
      refine ⟨⟨s, t, c, k⟩, ?_, ?_⟩
      · simp only [S, Set.mem_setOf_eq, hst]; exact hoff
      · simp only [f, hst]
  rw [← himg, Set.ncard_image_of_injective _ hf_inj]
  have hncard : Set.ncard S = (Finset.univ.filter (fun q : Fin 6 × Fin m × Bool × Fin 3 =>
      offZ (hexParam m q.1 q.2.1).1 (hexParam m q.1 q.2.1).2 q.2.2.1 q.2.2.2 = o)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext q
    simp [S]
  rw [hncard]
  let A := Finset.univ.filter (fun q : Fin 6 × Fin m × Bool × Fin 3 =>
      offZ (hexParam m q.1 q.2.1).1 (hexParam m q.1 q.2.1).2 q.2.2.1 q.2.2.2 = o)
  let A0 := A.filter (fun q => q.2.1.val = 0)
  let A1 := A.filter (fun q => q.2.1.val ≠ 0)
  have hsplit : A.card = A0.card + A1.card := by
    simpa [A0, A1] using (Finset.card_filter_add_card_filter_not (s := A)
      (p := fun q : Fin 6 × Fin m × Bool × Fin 3 => q.2.1.val = 0)).symm
  rw [hsplit]
  congr 1
  · let B0 := Finset.univ.filter (fun q : Fin 6 × Bool × Fin 3 => offCorner q.1 q.2.1 q.2.2 = o)
    change A0.card = B0.card
    apply Finset.card_bij (fun q _ => (q.1, q.2.2.1, q.2.2.2))
    · intro ⟨s, t, c, k⟩ hq
      simp only [A0, A, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hoff, ht0⟩
      have ht : t = ⟨0, hm⟩ := Fin.ext ht0
      subst ht
      rw [offZ_hexParam_zero hm] at hoff
      simp [B0, hoff]
    · intro ⟨s₁, t₁, c₁, k₁⟩ h1 ⟨s₂, t₂, c₂, k₂⟩ h2 hEq
      simp only [A0, Finset.mem_filter] at h1 h2
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl⟩
      have ht : t₁ = t₂ := Fin.ext (h1.2.trans h2.2.symm)
      subst ht; rfl
    · intro ⟨s, c, k⟩ hq
      simp only [B0, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨⟨s, ⟨0, hm⟩, c, k⟩, ?_, rfl⟩
      simp only [A0, A, Finset.mem_filter, Finset.mem_univ, true_and, offZ_hexParam_zero hm]
      exact ⟨hq, trivial⟩
  · let Tpos := Finset.univ.filter (fun t : Fin m => t.val ≠ 0)
    let B1 := Finset.univ.filter (fun q : Fin 6 × Bool × Fin 3 => offEdge q.1 q.2.1 q.2.2 = o)
    have hTpos : Tpos.card = m - 1 := by
      have h1 : (Finset.univ.filter (fun t : Fin m => t.val = 0)).card = 1 := by
        have : Finset.univ.filter (fun t : Fin m => t.val = 0) = {⟨0, hm⟩} := by
          ext t; simp [Fin.ext_iff]
        rw [this, Finset.card_singleton]
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun t : Fin m => t.val = 0)
      rw [h1, Finset.card_univ, Fintype.card_fin] at h2
      change (Finset.univ.filter (fun t : Fin m => ¬t.val = 0)).card = m - 1
      omega
    rw [← hTpos]
    change A1.card = Tpos.card * B1.card
    rw [← Finset.card_product]
    apply Finset.card_bij (fun q _ => (q.2.1, (q.1, q.2.2.1, q.2.2.2)))
    · intro ⟨s, t, c, k⟩ hq
      simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hoff, htpos⟩
      rw [offZ_hexParam_pos s t (Nat.pos_of_ne_zero htpos)] at hoff
      simp [Tpos, B1, htpos, hoff]
    · intro ⟨s₁, t₁, c₁, k₁⟩ _ ⟨s₂, t₂, c₂, k₂⟩ _ hEq
      simp only [Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      rfl
    · intro ⟨t, s, c, k⟩ hq
      simp only [Finset.mem_product, Tpos, B1, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨htpos, hoff⟩
      refine ⟨⟨s, t, c, k⟩, ?_, rfl⟩
      simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and,
        offZ_hexParam_pos s t (Nat.pos_of_ne_zero htpos)]
      exact ⟨hoff, htpos⟩

lemma shell_finite (m : ℕ) (o : ℤ) :
    {v : V | hexNormZ v.1 v.2.1 = (m : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = o}.Finite := by
  by_cases hm : m = 0
  · subst hm
    have hsub : {v : V | hexNormZ v.1 v.2.1 = 0 ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = o} ⊆
        (fun p : Bool × Fin 3 => ((0 : ℤ), (0 : ℤ), p.1, p.2)) '' Set.univ := by
      rintro ⟨x, y, c, k⟩ ⟨hnorm, _⟩
      simp only [hexNormZ] at hnorm
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy
      exact ⟨(c, k), trivial, rfl⟩
    exact (Set.finite_univ.image _).subset hsub
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
    let f : Fin 6 × Fin m × Bool × Fin 3 → V :=
      fun q => ((hexParam m q.1 q.2.1).1, (hexParam m q.1 q.2.1).2, q.2.2.1, q.2.2.2)
    have hsub : {v : V | hexNormZ v.1 v.2.1 = (m : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = o} ⊆
        f '' Set.univ := by
      rintro ⟨x, y, c, k⟩ ⟨hnorm, _⟩
      rcases hexParam_surj hm1 hnorm with ⟨s, t, hst⟩
      exact ⟨⟨s, t, c, k⟩, trivial, by simp [f, hst]⟩
    exact (Set.finite_univ.image f).subset hsub

lemma shell0_card (o : ℤ) :
    Set.ncard {v : V | hexNormZ v.1 v.2.1 = 0 ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = o} =
      (Finset.univ.filter (fun p : Bool × Fin 3 => offZ 0 0 p.1 p.2 = o)).card := by
  let f : Bool × Fin 3 → V := fun p => (0, 0, p.1, p.2)
  have hf_inj : Function.Injective f := by
    rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨_, _, rfl, rfl⟩
    rfl
  let S : Set (Bool × Fin 3) := {p | offZ 0 0 p.1 p.2 = o}
  have himg : f '' S = {v : V | hexNormZ v.1 v.2.1 = 0 ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = o} := by
    ext ⟨x, y, c, k⟩
    constructor
    · rintro ⟨⟨c', k'⟩, hp, hEq⟩
      simp only [f, Prod.mk.injEq] at hEq
      rcases hEq with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨by simp [hexNormZ], hp⟩
    · rintro ⟨hnorm, hoff⟩
      simp only [hexNormZ] at hnorm
      have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy
      exact ⟨(c, k), hoff, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hf_inj, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp [S]

lemma c0_m2 : c0 (-2) = 2 := by decide
lemma c1_m2 : c1 (-2) = 4 := by decide
lemma c0_m1 : c0 (-1) = 6 := by decide
lemma c1_m1 : c1 (-1) = 9 := by decide
lemma c0_0 : c0 0 = 8 := by decide
lemma c1_0 : c1 0 = 10 := by decide
lemma c0_1 : c0 1 = 12 := by decide
lemma c1_1 : c1 1 = 9 := by decide
lemma c0_2 : c0 2 = 8 := by decide
lemma c1_2 : c1 2 = 4 := by decide

lemma offZ_bounds (x y : ℤ) (c : Bool) (k : Fin 3) :
    -2 ≤ offZ x y c k ∧ offZ x y c k ≤ 2 := by
  cases c <;> fin_cases k <;> simp [offZ] <;> omega

lemma hexNormZ_nonneg (x y : ℤ) : 0 ≤ hexNormZ x y := by
  simp [hexNormZ]; omega

def coordFormula (n : ℕ) : ℕ :=
  match n with
  | 0 => 1
  | 1 => 3
  | 2 => 4
  | 3 => 6
  | n + 4 =>
    let m := n / 4 + 1
    match n % 4 with
    | 0 => 10 * m - 2
    | 1 => 9 * m + 3
    | 2 => 8 * m + 6
    | _ => 9 * m + 6

lemma distV_card_eq (n : ℕ) :
    Set.ncard {v : V | distV v = n} = coordFormula n := by
  have hset : {v : V | distV v = n} = {v : V | distZ v = (n : ℤ)} := by
    ext v
    simp only [Set.mem_setOf_eq, ← distV_cast]
    omega
  rw [hset]
  match n with
  | 0 =>
    simp only [Nat.cast_zero]
    have hEq : {v : V | distZ v = 0} =
        {v : V | hexNormZ v.1 v.2.1 = 0 ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = 0} := by
      ext ⟨x, y, c, k⟩
      have hb := offZ_bounds x y c k
      have hn := hexNormZ_nonneg x y
      simp only [Set.mem_setOf_eq, distZ]
      omega
    rw [hEq, shell0_card]
    decide
  | 1 =>
    simp only [Nat.cast_one]
    have hEq : {v : V | distZ v = 1} =
        {v : V | hexNormZ v.1 v.2.1 = 0 ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = 1} := by
      ext ⟨x, y, c, k⟩
      have hb := offZ_bounds x y c k
      have hn := hexNormZ_nonneg x y
      simp only [Set.mem_setOf_eq, distZ]
      omega
    rw [hEq, shell0_card]
    decide
  | 2 =>
    simp only [Nat.cast_ofNat]
    have hEq : {v : V | distZ v = 2} =
        {v : V | hexNormZ v.1 v.2.1 = 0 ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = 2} ∪
        {v : V | hexNormZ v.1 v.2.1 = 1 ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = -2} := by
      ext ⟨x, y, c, k⟩
      have hb := offZ_bounds x y c k
      have hn := hexNormZ_nonneg x y
      simp only [Set.mem_setOf_eq, Set.mem_union, distZ]
      omega
    have hdisj : Disjoint
        {v : V | hexNormZ v.1 v.2.1 = 0 ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = 2}
        {v : V | hexNormZ v.1 v.2.1 = 1 ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = -2} := by
      rw [Set.disjoint_left]
      rintro v ⟨h1, _⟩ ⟨h2, _⟩
      omega
    have hsh := shell_card (m := 1) (by omega) (-2)
    simp only [Nat.cast_one] at hsh
    rw [hEq, Set.ncard_union_eq hdisj (shell_finite 0 2) (shell_finite 1 (-2)),
      shell0_card, hsh, c0_m2, c1_m2]
    decide
  | 3 =>
    simp only [Nat.cast_ofNat]
    have hEq : {v : V | distZ v = 3} =
        {v : V | hexNormZ v.1 v.2.1 = 1 ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = -1} := by
      ext ⟨x, y, c, k⟩
      have hb := offZ_bounds x y c k
      have hn := hexNormZ_nonneg x y
      simp only [Set.mem_setOf_eq, distZ]
      omega
    have hsh := shell_card (m := 1) (by omega) (-1)
    simp only [Nat.cast_one] at hsh
    rw [hEq, hsh, c0_m1, c1_m1]
    decide
  | k + 4 =>
    let m := k / 4 + 1
    have hm1 : 1 ≤ m := by omega
    have hr : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases hr with h0 | h1 | h2 | h3
    · have hk : ((k + 4 : ℕ) : ℤ) = 4 * (m : ℤ) := by simp only [m]; omega
      have hEq : {v : V | distZ v = ((k + 4 : ℕ) : ℤ)} =
          {v : V | hexNormZ v.1 v.2.1 = (m : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = 0} := by
        ext ⟨x, y, c, j⟩
        have hb := offZ_bounds x y c j
        have hn := hexNormZ_nonneg x y
        simp only [Set.mem_setOf_eq, distZ, hk]
        omega
      rw [hEq, shell_card hm1, c0_0, c1_0]
      simp only [coordFormula, h0, m]
      omega
    · have hk : ((k + 4 : ℕ) : ℤ) = 4 * (m : ℤ) + 1 := by simp only [m]; omega
      have hEq : {v : V | distZ v = ((k + 4 : ℕ) : ℤ)} =
          {v : V | hexNormZ v.1 v.2.1 = (m : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = 1} := by
        ext ⟨x, y, c, j⟩
        have hb := offZ_bounds x y c j
        have hn := hexNormZ_nonneg x y
        simp only [Set.mem_setOf_eq, distZ, hk]
        omega
      rw [hEq, shell_card hm1, c0_1, c1_1]
      simp only [coordFormula, h1, m]
      omega
    · have hk : ((k + 4 : ℕ) : ℤ) = 4 * (m : ℤ) + 2 := by simp only [m]; omega
      have hEq : {v : V | distZ v = ((k + 4 : ℕ) : ℤ)} =
          {v : V | hexNormZ v.1 v.2.1 = (m : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = 2} ∪
          {v : V | hexNormZ v.1 v.2.1 = ((m + 1 : ℕ) : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = -2} := by
        ext ⟨x, y, c, j⟩
        have hb := offZ_bounds x y c j
        have hn := hexNormZ_nonneg x y
        simp only [Set.mem_setOf_eq, Set.mem_union, distZ, hk]
        omega
      have hdisj : Disjoint
          {v : V | hexNormZ v.1 v.2.1 = (m : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = 2}
          {v : V | hexNormZ v.1 v.2.1 = ((m + 1 : ℕ) : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = -2} := by
        rw [Set.disjoint_left]
        rintro v ⟨ha, _⟩ ⟨hb, _⟩
        omega
      rw [hEq, Set.ncard_union_eq hdisj (shell_finite m 2) (shell_finite (m + 1) (-2)),
        shell_card hm1, shell_card (m := m + 1) (by omega), c0_2, c1_2, c0_m2, c1_m2]
      simp only [coordFormula, h2, m]
      omega
    · have hk : ((k + 4 : ℕ) : ℤ) = 4 * ((m + 1 : ℕ) : ℤ) - 1 := by simp only [m]; omega
      have hEq : {v : V | distZ v = ((k + 4 : ℕ) : ℤ)} =
          {v : V | hexNormZ v.1 v.2.1 = ((m + 1 : ℕ) : ℤ) ∧ offZ v.1 v.2.1 v.2.2.1 v.2.2.2 = -1} := by
        ext ⟨x, y, c, j⟩
        have hb := offZ_bounds x y c j
        have hn := hexNormZ_nonneg x y
        simp only [Set.mem_setOf_eq, distZ, hk]
        omega
      rw [hEq, shell_card (m := m + 1) (by omega), c0_m1, c1_m1]
      simp only [coordFormula, h3, m]
      omega

def termsList : List ℕ :=
  [1, 3, 4, 6, 8, 12, 14, 15, 18, 21, 22, 24, 28, 30, 30, 33, 38, 39,
    38, 42, 48, 48, 46, 51, 58, 57, 54, 60, 68, 66, 62, 69, 78, 75, 70,
    78, 88, 84, 78, 87, 98, 93, 86, 96, 108, 102, 94, 105, 118, 111,
    102, 114, 128, 120, 110, 123, 138, 129]

lemma terms_match : ∀ i : Fin termsList.length, coordFormula i.val = termsList.get i := by
  decide

lemma part2 (i : Fin termsList.length) :
    Set.ncard {v : V | IsLeast
      {m : ℕ | ∃ w : truncatedTiling.Walk originV v, w.length = m} i.val} =
      termsList.get i := by
  have hset : {v : V | IsLeast
      {m : ℕ | ∃ w : truncatedTiling.Walk originV v, w.length = m} i.val} =
      {v : V | distV v = i.val} := by
    ext v
    exact isLeast_walk_iff v i.val
  rw [hset, distV_card_eq, terms_match i]

end OMA.P_oeis_a250122

theorem OMA.solution : type_of% @OMA.S_oeis_a250122.main := by
  exact ⟨OMA.P_oeis_a250122.part1, OMA.P_oeis_a250122.part2⟩
