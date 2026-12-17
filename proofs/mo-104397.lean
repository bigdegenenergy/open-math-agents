import OMAStatements.S_mo_104397
import Mathlib

open OMA.S_mo_104397

namespace OMA.P_mo_104397

open PowerSeries Finset

lemma finSum_eq {R : Type} [AddCommMonoid R] (n : Nat) (f : Nat → R) :
    finSum n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finSum, ih, sum_range_succ]

lemma finProd_eq {R : Type} [CommMonoid R] (n : Nat) (f : Nat → R) :
    finProd n f = ∏ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ k ih => rw [finProd, ih, prod_range_succ]

lemma mk_fpsMul {R : Type} [CommRing R] (p q : FPS R) :
    mk (fpsMul p q) = mk p * mk q := by
  ext n
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk p) * coeff j (mk q)) n]
  simp [fpsMul, finSum_eq, coeff_mk]

lemma mk_fpsOne {R : Type} [CommRing R] : mk (fpsOne : FPS R) = 1 := by
  ext n
  rw [coeff_mk, coeff_one]
  cases n <;> rfl

lemma mk_fpsPow {R : Type} [CommRing R] (p : FPS R) (n : Nat) :
    mk (fpsPow p n) = (mk p) ^ n := by
  induction n with
  | zero => rw [fpsPow, mk_fpsOne, pow_zero]
  | succ k ih => rw [fpsPow, mk_fpsMul, ih, pow_succ]

lemma mk_fpsFinProd {R : Type} [CommRing R] (m : Nat) (F : Nat → FPS R) :
    mk (fpsFinProd m F) = ∏ j ∈ range m, mk (F j) := by
  induction m with
  | zero => rw [fpsFinProd, mk_fpsOne, prod_range_zero]
  | succ k ih => rw [fpsFinProd, mk_fpsMul, ih, prod_range_succ]

lemma mk_eulerPoly {R : Type} [CommRing R] (a : R) (f : Nat) (hf : 0 < f) :
    mk (eulerPoly a f) = 1 - C a * X ^ f := by
  ext n
  rw [coeff_mk, map_sub, coeff_one, coeff_C_mul_X_pow, eulerPoly]
  by_cases h0 : n = 0
  · subst h0; simp [Ne.symm (show f ≠ 0 by omega)]
  · by_cases h1 : n = f
    · subst h1; simp [h0]
    · simp [h0, h1]

lemma mk_inj {R : Type} [CommRing R] {p q : FPS R} (h : mk p = mk q) : p = q := by
  funext n
  have := congrArg (coeff n) h
  simpa [coeff_mk] using this

/-! Part 1 -/

lemma part1 (R : Type) [CommRing R] [NoZeroDivisors R] (f g : Nat) (zeta alpha : R)
    (hz : IsPrimitiveRootOfUnity f zeta) :
    fpsPow (fpsFinProd f (fun j => eulerPoly (alpha * zeta ^ j) 1)) g =
      fpsPow (eulerPoly (alpha ^ f) f) g := by
  obtain ⟨hf, h1, hlt⟩ := hz
  rcases subsingleton_or_nontrivial R with hR | hR
  · funext n; exact Subsingleton.elim _ _
  haveI : IsDomain R := NoZeroDivisors.to_isDomain R
  apply mk_inj
  rw [mk_fpsPow, mk_fpsPow, mk_fpsFinProd, mk_eulerPoly _ _ hf]
  congr 1
  have hprim : IsPrimitiveRoot zeta f := IsPrimitiveRoot.mk_of_lt zeta hf h1 hlt
  have hprim' : IsPrimitiveRoot (C zeta : R⟦X⟧) f :=
    hprim.map_of_injective (f := C) (fun a b h => by
      have := congrArg (coeff 0) h
      simpa using this)
  have key := X_pow_sub_C_eq_prod hprim' hf (α := C alpha * X) (a := (C alpha * X) ^ f) rfl
  have key2 := congrArg (Polynomial.eval 1) key
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_prod, one_pow] at key2
  rw [Finset.prod_congr rfl (fun j _ => by rw [mk_eulerPoly _ _ (by norm_num), pow_one]),
    show C (alpha ^ f) * X ^ f = (C alpha * X : R⟦X⟧) ^ f by rw [mul_pow, map_pow], key2]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [map_mul, map_pow]
  ring

/-! Part 2 -/

def toCG {G : Type} (g : AbGroupData G) : CommGroup G :=
  letI : Mul G := ⟨g.mul⟩
  letI : One G := ⟨g.one⟩
  letI : Inv G := ⟨g.inv⟩
  { Group.ofLeftAxioms g.mul_assoc g.one_mul g.mul_left_inv with mul_comm := g.mul_comm }

lemma abPow_eq {G : Type} (g : AbGroupData G) (x : G) (n : Nat) :
    letI := toCG g; abPow g x n = x ^ n := by
  letI := toCG g
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, ← ih]; rfl

lemma descent {A B U : Type} [CommGroup A] [CommGroup B] [CommGroup U] (N : A →* B)
    (σ : A → A) (hTate : ∀ x, N x = 1 → ∃ y, x = y * (σ y)⁻¹) (n : Nat) (hn : 0 < n) (b0 : B)
    (a0 : A) (ha0 : N a0 = b0 ^ n) (hcoset : ∀ b : B, ∃ r : Nat, r < n ∧ ∃ x : A, b = b0 ^ r * N x)
    (hinj : ∀ r : Nat, r < n → (∃ x : A, b0 ^ r = N x) → r = 0)
    (hdiv : ∀ u : U, ∃ v : U, v ^ n = u) (χ' : A →* U) (hχσ : ∀ x, χ' (σ x) = χ' x) :
    ∃ χ : B →* U, ∀ x, χ (N x) = χ' x := by
  classical
  obtain ⟨v, hv⟩ := hdiv (χ' a0)
  let val : Nat → A → U := fun r x => v ^ r * χ' x
  -- kernel of N is killed by χ'
  have hker : ∀ x y, N x = N y → χ' x = χ' y := by
    intro x y hxy
    obtain ⟨z, hz⟩ := hTate (x * y⁻¹) (by rw [map_mul, map_inv, hxy, mul_inv_cancel])
    have : χ' (x * y⁻¹) = 1 := by rw [hz, map_mul, map_inv, hχσ, mul_inv_cancel]
    rw [map_mul, map_inv, mul_inv_eq_one] at this
    exact this
  -- reduction mod n
  have hred : ∀ r x, b0 ^ r * N x = b0 ^ (r % n) * N (a0 ^ (r / n) * x) ∧
      val r x = val (r % n) (a0 ^ (r / n) * x) := by
    intro r x
    have hr : r = r % n + n * (r / n) := (Nat.mod_add_div r n).symm
    constructor
    · rw [map_mul, map_pow, ha0, ← pow_mul, ← mul_assoc, ← pow_add, ← hr]
    · simp only [val]
      rw [map_mul, map_pow, ← hv, ← pow_mul, ← mul_assoc, ← pow_add, ← hr]
  have hsmall : ∀ r s x y, r < n → s < n → b0 ^ r * N x = b0 ^ s * N y → val r x = val s y := by
    intro r s x y hr hs h
    have key : ∀ r s x y, r < n → s < n → s ≤ r → b0 ^ r * N x = b0 ^ s * N y →
        val r x = val s y := by
      intro r s x y hr hs hsr h
      have h2 : b0 ^ (r - s) = N (y * x⁻¹) := by
        have this : b0 ^ r = b0 ^ (r - s) * b0 ^ s := by rw [← pow_add, Nat.sub_add_cancel hsr]
        have h' : b0 ^ (r - s) * N x * b0 ^ s = N y * b0 ^ s := by
          rw [mul_right_comm, ← this, h, mul_comm]
        rw [map_mul, map_inv]
        exact eq_mul_inv_of_mul_eq (mul_right_cancel h')
      have hrs : r - s = 0 := hinj (r - s) (by omega) ⟨_, h2⟩
      have hreq : r = s := by omega
      subst hreq
      have : N x = N y := mul_left_cancel h
      simp only [val]
      rw [hker x y this]
    rcases le_total s r with hsr | hrs
    · exact key r s x y hr hs hsr h
    · exact (key s r y x hs hr hrs h.symm).symm
  have hwd : ∀ r s x y, b0 ^ r * N x = b0 ^ s * N y → val r x = val s y := by
    intro r s x y h
    rw [(hred r x).2, (hred s y).2]
    apply hsmall _ _ _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn)
    rw [← (hred r x).1, ← (hred s y).1, h]
  choose rr _ xx hxx using hcoset
  let χf : B → U := fun b => val (rr b) (xx b)
  have hχf : ∀ b r x, b = b0 ^ r * N x → χf b = val r x := by
    intro b r x hb
    exact hwd _ _ _ _ ((hxx b).symm.trans hb)
  refine ⟨MonoidHom.mk' χf (fun b c => ?_), fun x => ?_⟩
  · rw [hχf (b * c) (rr b + rr c) (xx b * xx c)]
    · simp only [χf, val]
      rw [pow_add, map_mul]
      ac_rfl
    · calc b * c = (b0 ^ (rr b) * N (xx b)) * (b0 ^ (rr c) * N (xx c)) := by
            rw [← hxx b, ← hxx c]
        _ = b0 ^ (rr b + rr c) * N (xx b * xx c) := by
            rw [pow_add, map_mul]; ac_rfl
  · show χf (N x) = χ' x
    rw [hχf (N x) 0 x (by rw [pow_zero, one_mul])]
    simp [val]

/-! Part 3a -/

lemma cyc_pow {R : Type} [CommRing R] (f : Nat) (hf : 0 < f) (w : Fin f → R) (k : Nat) (i j : Fin f) :
    matPow (cycleMat w) k i j =
      if i.val = (j.val + k) % f then
        ∏ t ∈ range k, w ⟨(j.val + t) % f, Nat.mod_lt _ hf⟩ else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [matPow, matOne, add_zero, Nat.mod_eq_of_lt j.isLt, prod_range_zero, Fin.ext_iff]
  | succ k ih =>
    rw [matPow, matMul, finSum_eq]
    rw [Finset.sum_eq_single ((j.val + 1) % f)]
    · rw [dif_pos (Nat.mod_lt _ hf), ih]
      simp only [cycleMat, if_true]
      have e1 : ((j.val + 1) % f + k) % f = (j.val + (k + 1)) % f := by
        rw [Nat.mod_add_mod]; ring_nf
      rw [e1]
      split_ifs with h
      · rw [prod_range_succ']
        congr 1
        · refine prod_congr rfl (fun t _ => ?_)
          congr 1
          apply Fin.ext
          simp only
          rw [Nat.mod_add_mod]; ring_nf
        · congr 1
          apply Fin.ext
          simp [Nat.mod_eq_of_lt j.isLt]
      · simp
    · intro l _ hl
      split_ifs with h1
      · simp only [cycleMat]
        rw [if_neg hl, mul_zero]
      · rfl
    · intro h
      exact absurd (mem_range.mpr (Nat.mod_lt _ hf)) h

lemma rot_prod {R : Type} [CommRing R] (f : Nat) (hf : 0 < f) (W : Nat → R)
    (hW : ∀ a, W (a + f) = W a) (j : Nat) :
    ∏ t ∈ range f, W (j + t) = ∏ t ∈ range f, W t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← ih]
    obtain ⟨m, rfl⟩ : ∃ m, f = m + 1 := ⟨f - 1, by omega⟩
    rw [prod_range_succ, prod_range_succ' (fun t => W (j + t))]
    rw [show j + 1 + m = j + (m + 1) by ring, hW, add_zero]
    congr 1
    refine prod_congr rfl (fun t _ => ?_)
    congr 1; ring

lemma rep_prod {R : Type} [CommRing R] (f : Nat) (W : Nat → R)
    (hW : ∀ a, W (a + f) = W a) (q : Nat) :
    ∏ t ∈ range (f * q), W t = (∏ t ∈ range f, W t) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, prod_range_add, ih, pow_succ]
    congr 1
    refine prod_congr rfl (fun t _ => ?_)
    have : ∀ q a, W (f * q + a) = W a := by
      intro q
      induction q with
      | zero => simp
      | succ q ihq => intro a; rw [Nat.mul_succ, show f * q + f + a = f * q + a + f by ring, hW, ihq]
    exact this q t

lemma part3a (R : Type) [CommRing R] (f : Nat) (hf : 0 < f) (w : Fin f → R) :
    (∀ i j : Fin f, matPow (cycleMat w) f i j = if i = j then cycleProd w else 0) ∧
    (∀ k : Nat, 0 < k →
      matTrace (matPow (cycleMat w) k) =
        if f ∣ k then (f : R) * (cycleProd w) ^ (k / f) else 0) ∧
    fpsMul (eulerPoly (cycleProd w) f) (traceSeries (cycleMat w)) =
      negTDeriv (eulerPoly (cycleProd w) f) := by
  set W : Nat → R := fun n => w ⟨n % f, Nat.mod_lt _ hf⟩ with hWdef
  have hW : ∀ a, W (a + f) = W a := by
    intro a; simp only [W, Nat.add_mod_right]
  have hcp : cycleProd w = ∏ t ∈ range f, W t := by
    rw [cycleProd, finProd_eq]
    refine prod_congr rfl (fun t ht => ?_)
    have ht' := mem_range.mp ht
    rw [dif_pos ht']
    simp only [W, Nat.mod_eq_of_lt ht']
  have hrot : ∀ j, ∏ t ∈ range f, W (j + t) = cycleProd w := by
    intro j; rw [rot_prod f hf W hW j, hcp]
  have hpowk : ∀ k (i j : Fin f), matPow (cycleMat w) k i j =
      if i.val = (j.val + k) % f then ∏ t ∈ range k, W (j.val + t) else 0 := by
    intro k i j; rw [cyc_pow f hf w k i j]
  have hdiag : ∀ q (j : Nat), ∏ t ∈ range (f * q), W (j + t) = (cycleProd w) ^ q := by
    intro q j
    rw [rep_prod f (fun t => W (j + t)) (fun a => by
      show W (j + (a + f)) = W (j + a); rw [← add_assoc, hW]) q, hrot]
  have htr : ∀ k : Nat, 0 < k → matTrace (matPow (cycleMat w) k) =
      if f ∣ k then (f : R) * (cycleProd w) ^ (k / f) else 0 := by
    intro k _
    rw [matTrace, finSum_eq]
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left _ hf]
      rw [Finset.sum_congr rfl (fun i hi => by
        rw [dif_pos (mem_range.mp hi), hpowk, if_pos (by
          simp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hi)]), hdiag])]
      rw [sum_const, card_range, nsmul_eq_mul]
    · refine Finset.sum_eq_zero (fun i hi => ?_)
      rw [dif_pos (mem_range.mp hi), hpowk, if_neg]
      intro h
      apply hdvd
      apply Nat.dvd_of_mod_eq_zero
      have h' : (i + k) % f = i % f := by
        simp only at h; rw [← h, Nat.mod_eq_of_lt (mem_range.mp hi)]
      have := Nat.sub_mod_eq_zero_of_mod_eq h'
      simpa using this
  refine ⟨?_, htr, ?_⟩
  · intro i j
    rw [hpowk, hrot, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    by_cases hij : i = j
    · rw [if_pos (by rw [hij]), if_pos hij]
    · rw [if_neg (fun h => hij (Fin.ext h)), if_neg hij]
  · funext n
    set α := cycleProd w
    have hts : ∀ m, traceSeries (cycleMat w) m =
        if m = 0 then 0 else if f ∣ m then (f : R) * α ^ (m / f) else 0 := by
      intro m
      rw [traceSeries]
      by_cases h0 : m = 0
      · simp [h0]
      · rw [if_neg h0, if_neg h0]; exact htr m (by omega)
    rw [fpsMul, finSum_eq, negTDeriv]
    have hsplit : ∀ i ∈ range (n + 1), eulerPoly α f i * traceSeries (cycleMat w) (n - i) =
        (if i = 0 then traceSeries (cycleMat w) n else 0) +
        (if i = f then -α * traceSeries (cycleMat w) (n - f) else 0) := by
      intro i _
      simp only [eulerPoly]
      by_cases h0 : i = 0
      · subst h0; simp [show (0:Nat) ≠ f by omega]
      · by_cases h1 : i = f
        · subst h1; simp [h0]
        · simp [h0, h1]
    rw [sum_congr rfl hsplit, sum_add_distrib, sum_ite_eq', sum_ite_eq', hts n, hts (n - f)]
    simp only [mem_range, eulerPoly]
    rcases Nat.lt_or_ge n f with hlt | hge
    · by_cases hn0 : n = 0
      · subst hn0; simp [show ¬ f < 1 by omega]
      · have hnd : ¬ f ∣ n := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
        simp [hn0, hnd, show ¬ f < n + 1 by omega, show n ≠ f by omega]
    · rcases Nat.eq_or_lt_of_le hge with heq | hgt
      · rw [← heq]
        simp [show f ≠ 0 by omega, Nat.div_self hf]
      · have hn0 : n ≠ 0 := by omega
        have hnf : n ≠ f := by omega
        have hnf0 : n - f ≠ 0 := by omega
        simp only [hn0, hnf, hnf0, if_false, show f < n + 1 by omega, show (0 < n + 1) by omega,
          if_true, mul_zero, neg_zero]
        by_cases hd : f ∣ n
        · obtain ⟨q, hq⟩ := hd
          have hd2 : f ∣ n - f := ⟨q - 1, by rw [hq, Nat.mul_sub_one]⟩
          rw [if_pos ⟨q, hq⟩, if_pos hd2, Nat.div_eq_sub_div hf hge]
          ring
        · have hd2 : ¬ f ∣ n - f := fun h => hd (by
            have := Nat.dvd_add h (dvd_refl f); rwa [Nat.sub_add_cancel hge] at this)
          rw [if_neg hd, if_neg hd2]; ring

/-! Part 3b -/

lemma matPow_period {R : Type} [CommRing R] {m : Nat} (M : Fin m → Fin m → R) (p : Nat)
    (hp : 0 < p) (h : matPow M p = matOne) : ∀ k, matPow M k = matPow M (k % p) := by
  have hper : ∀ k, matPow M (k + p) = matPow M k := by
    intro k
    induction k with
    | zero => rw [zero_add, h]; rfl
    | succ k ih =>
      rw [show k + 1 + p = (k + p) + 1 by ring]
      show matMul (matPow M (k + p)) M = matMul (matPow M k) M
      rw [ih]
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k < p
    · rw [Nat.mod_eq_of_lt hk]
    · have : k = (k - p) + p := by omega
      rw [this, hper, ih _ (by omega), Nat.add_mod_right]

lemma part3b (g : S3Class) :
    (∀ k : Nat, matTrace (matPow (s3IndMat g) k) = 1 + matTrace (matPow (s3StdMat g) k)) ∧
      s3IndEuler g = fpsMul (eulerPoly (1 : Int) 1) (s3StdEuler g) := by
  cases g with
  | id =>
    refine ⟨fun k => ?_, ?_⟩
    · rw [matPow_period (s3IndMat S3Class.id) 1 (by norm_num) (by funext i j; revert i j; decide) k,
        matPow_period (s3StdMat S3Class.id) 1 (by norm_num) (by funext i j; revert i j; decide) k,
        Nat.mod_one]
      decide
    · apply mk_inj
      simp only [s3IndEuler, s3StdEuler]
      rw [mk_fpsPow, mk_fpsMul, mk_fpsPow]
      ring
  | trans =>
    refine ⟨fun k => ?_, rfl⟩
    rw [matPow_period (s3IndMat S3Class.trans) 2 (by norm_num) (by funext i j; revert i j; decide) k,
      matPow_period (s3StdMat S3Class.trans) 2 (by norm_num) (by funext i j; revert i j; decide) k]
    have : k % 2 < 2 := Nat.mod_lt _ (by norm_num)
    generalize k % 2 = r at this
    interval_cases r <;> decide
  | cycle3 =>
    refine ⟨fun k => ?_, ?_⟩
    · rw [matPow_period (s3IndMat S3Class.cycle3) 3 (by norm_num) (by funext i j; revert i j; decide) k,
        matPow_period (s3StdMat S3Class.cycle3) 3 (by norm_num) (by funext i j; revert i j; decide) k]
      have : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
      generalize k % 3 = r at this
      interval_cases r <;> decide
    · apply mk_inj
      simp only [s3IndEuler, s3StdEuler]
      rw [mk_fpsMul, mk_eulerPoly _ _ (by norm_num), mk_eulerPoly _ _ (by norm_num)]
      have : mk (fun k : Nat => if k ≤ 2 then (1 : Int) else 0) = 1 + X + X ^ 2 := by
        ext n
        rw [coeff_mk, map_add, map_add, coeff_one, coeff_X, coeff_X_pow]
        rcases n with _ | _ | _ | n <;> simp
      rw [this, map_one]
      ring

end OMA.P_mo_104397

open OMA.P_mo_104397 in
theorem OMA.solution : type_of% @OMA.S_mo_104397.main := by
  refine ⟨part1, ?_, ⟨part3a, part3b⟩⟩
  intro A B U D gU hdiv
  letI := toCG D.gA
  letI := toCG D.gB
  letI := toCG gU
  refine ⟨fun chi' hchi => ?_, fun chi1 chi2 => ?_⟩
  · obtain ⟨a0, ha0⟩ := D.hb0_pow
    obtain ⟨χ, hχ⟩ := descent (MonoidHom.mk' D.norm.toFun D.norm.map_mul) D.sigma D.hTate D.n D.hn
      D.b0 a0 (by rw [← abPow_eq]; exact ha0)
      (fun b => by
        obtain ⟨r, hr, x, hx⟩ := D.hcoset b
        exact ⟨r, hr, x, by rw [← abPow_eq]; exact hx⟩)
      (fun r hr ⟨x, hx⟩ => D.hcoset_inj r hr ⟨x, by rw [abPow_eq]; exact hx⟩)
      (fun u => by
        obtain ⟨v, hv⟩ := hdiv u
        exact ⟨v, by rw [← abPow_eq]; exact hv⟩)
      (MonoidHom.mk' chi'.toFun chi'.map_mul) hchi
    exact ⟨⟨χ, fun x y => χ.map_mul x y⟩, hχ⟩
  · exact forall_congr' fun x => (mul_inv_eq_one (a := chi1.toFun (D.norm.toFun x))
      (b := chi2.toFun (D.norm.toFun x))).symm
