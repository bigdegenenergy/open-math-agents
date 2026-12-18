import OMAStatements.S_mo_374992
import Mathlib

open OMA.S_mo_374992

namespace OMA.P_mo_374992

variable {p m n : ℕ} {hp : IsPrime p}
variable [Fact (Nat.Prime p)]

noncomputable section

abbrev K (p : ℕ) := ZMod p
abbrev V (p n : ℕ) := Fin n → K p

def scalar (p : ℕ) [NeZero p] := ZMod.finEquiv p

lemma scalar_mk (a : ℕ) (h : a < p) :
    scalar p ⟨a, h⟩ = (a : K p) := by
  cases p with
  | zero => omega
  | succ p =>
    change (⟨a, h⟩ : Fin (p + 1)) = _
    exact Fin.ext (ZMod.val_natCast_of_lt h).symm

@[simp] lemma scalar_pow (hp2 : 2 ≤ p) (a r : ℕ) :
    scalar p (fpPow p hp2 a r) = (a : K p) ^ r := by
  induction r with
  | zero => simp [fpPow, scalar_mk, ZMod.natCast_mod]
  | succ r ih =>
    simp [fpPow, scalar_mk, ZMod.natCast_mod, ← scalar_mk (fpPow p hp2 a r).val (fpPow p hp2 a r).isLt, ih, pow_succ']

@[simp] lemma scalar_add (hp2 : 2 ≤ p) (x y : Fin p) :
    scalar p (fpAdd p hp2 x y) = scalar p x + scalar p y := (scalar p).map_add x y

@[simp] lemma scalar_mul (hp2 : 2 ≤ p) (x y : Fin p) :
    scalar p (fpMul p hp2 x y) = scalar p x * scalar p y := (scalar p).map_mul x y

def encode (p n : ℕ) [NeZero p] : (Fin n → Fin p) ≃ V p n :=
  Equiv.piCongrRight (fun _ => (scalar p).toEquiv)

@[simp] lemma enc_add (hp2 : 2 ≤ p) (v w : Fin n → Fin p) :
    encode p n (vecAdd p hp2 v w) = encode p n v + encode p n w := by
  ext i
  exact (scalar p).map_add (v i) (w i)

@[simp] lemma enc_smul (hp2 : 2 ≤ p) (c : Fin p) (v : Fin n → Fin p) :
    encode p n (vecSmul p hp2 c v) = scalar p c • encode p n v := by
  ext i
  exact (scalar p).map_mul c (v i)

@[simp] lemma enc_zero (hp2 : 2 ≤ p) : encode p n (vecZero n p hp2) = 0 := by
  ext i
  exact (scalar p).map_zero

lemma enc_sum (hp2 : 2 ≤ p) (k : ℕ) (f : ℕ → Fin n → Fin p) :
    encode p n (vecSum p hp2 k f) = ∑ j ∈ Finset.range k, encode p n (f j) := by
  induction k with
  | zero => simp [vecSum]
  | succ k ih => simp [vecSum, ih, Finset.sum_range_succ]

lemma pos_val (a : (K p)ˣ) : 1 ≤ (a : K p).val :=
  Nat.pos_of_ne_zero (fun h => a.ne_zero ((ZMod.val_eq_zero _).mp h))

def indexUnit (a : ℕ) (ha : 1 ≤ a) (hb : a < p) : (K p)ˣ :=
  Units.mk0 a (fun h => by
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hb, ZMod.val_zero] at this
    omega)

@[simp] lemma index_val (a : ℕ) (ha : 1 ≤ a) (hb : a < p) :
    ((indexUnit a ha hb : (K p)ˣ) : K p).val = a :=
  ZMod.val_natCast_of_lt hb

def indices (p : ℕ) [Fact (Nat.Prime p)] : Fin (p - 1) ≃ (K p)ˣ :=
  Equiv.ofBijective (fun j => indexUnit (j.val + 1) (by omega) (by have := j.isLt; omega))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h =>
        Fin.ext (by have := congrArg (fun u : (K p)ˣ => (u : K p).val) h; simp at this; omega),
      by rw [Fintype.card_fin, ZMod.card_units]⟩)

def action (M : DeltaModule p n hp) (a : (K p)ˣ) : V p n →ₗ[K p] V p n where
  toFun v := encode p n (M.act (a : K p).val (pos_val a) (ZMod.val_lt _) ((encode p n).symm v))
  map_add' v w := by
    obtain ⟨v, rfl⟩ := (encode p n).surjective v
    obtain ⟨w, rfl⟩ := (encode p n).surjective w
    have h : (encode p n).symm (encode p n v + encode p n w) = vecAdd p hp.1 v w := by
      exact ((encode p n).symm_apply_eq).2 (enc_add hp.1 v w).symm
    simp only [h, Equiv.symm_apply_apply, M.act_add, enc_add]
  map_smul' c v := by
    obtain ⟨c, rfl⟩ := (scalar p).surjective c
    obtain ⟨v, rfl⟩ := (encode p n).surjective v
    change encode p n (M.act _ _ _ ((encode p n).symm (scalar p c • encode p n v))) = _
    have h : (encode p n).symm (scalar p c • encode p n v) = vecSmul p hp.1 c v := by
      exact ((encode p n).symm_apply_eq).2 (enc_smul hp.1 c v).symm
    simp only [h, Equiv.symm_apply_apply, M.act_smul, enc_smul, RingHom.id_apply]

lemma act_arg (M : DeltaModule p n hp) {x y : ℕ} (h : x = y)
    (hx : 1 ≤ x) (hx' : x < p) (hy : 1 ≤ y) (hy' : y < p) (v : Fin n → Fin p) :
    M.act x hx hx' v = M.act y hy hy' v := by
  subst y
  rfl

lemma action_index (M : DeltaModule p n hp) (a : ℕ) (ha : 1 ≤ a) (hb : a < p)
    (v : Fin n → Fin p) :
    action M (indexUnit a ha hb) (encode p n v) = encode p n (M.act a ha hb v) := by
  simp only [action, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  exact congrArg (encode p n) (act_arg M (index_val a ha hb) _ _ _ _ v)

lemma action_mul (M : DeltaModule p n hp) (a b : (K p)ˣ) (v : V p n) :
    action M (a * b) v = action M a (action M b v) := by
  have hv : ((a * b : (K p)ˣ) : K p).val = ((a : K p).val * (b : K p).val) % p := by
    rw [← ZMod.val_natCast]
    simp
  simp only [action, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
  apply congrArg (encode p n)
  exact (act_arg M hv _ _ (hv ▸ pos_val (a * b))
    (hv ▸ ZMod.val_lt ((a * b : (K p)ˣ) : K p)) _).trans
      (M.act_mul _ _ _ _ _ _ _ _ _)

lemma eig_iff (M : DeltaModule p n hp) (r : ℕ) (v : Fin n → Fin p) :
    InEigenspace M r v ↔ ∀ a : (K p)ˣ,
      action M a (encode p n v) = (a : K p)^r • encode p n v := by
  constructor
  · intro h a
    simp only [action, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
    rw [h, enc_smul, scalar_pow, ZMod.natCast_zmod_val]
  · intro h a ha hb
    apply (encode p n).injective
    rw [enc_smul, scalar_pow, ← action_index M a ha hb]
    exact h (indexUnit a ha hb)

def exponent (p r : ℕ) := p - 1 - r % (p - 1)

lemma weight (r : ℕ) (a : (K p)ˣ) : (a : K p)^exponent p r * (a : K p)^r = 1 := by
  have h : (a : K p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one a.ne_zero
  have hpos : 0 < p - 1 := by have := (Fact.out : Nat.Prime p).two_le; omega
  have hr : (a : K p)^r = (a : K p)^(r % (p - 1)) := by
    conv_lhs => rw [← Nat.mod_add_div r (p - 1), pow_add, pow_mul, h, one_pow, mul_one]
  calc
    _ = (a : K p) ^ (exponent p r + r % (p - 1)) := by
      conv_lhs => arg 2; rw [hr]
      rw [← pow_add]
    _ = 1 := by rw [exponent, Nat.sub_add_cancel (Nat.mod_lt _ hpos).le, h]

def average (M : DeltaModule p n hp) (r : ℕ) : V p n →ₗ[K p] V p n :=
  (-1 : K p) • ∑ a : (K p)ˣ, (a : K p)^exponent p r • action M a

lemma encode_proj (M : DeltaModule p n hp) (r : ℕ) (v : Fin n → Fin p) :
    encode p n (charProj M r v) = average M r (encode p n v) := by
  have hp' := hp.1
  have hn : ((p - 1 : ℕ) : K p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  simp only [charProj, enc_smul, enc_sum, scalar_mk, hn, average, LinearMap.smul_apply,
    LinearMap.sum_apply]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range, ← (indices p).sum_comp]
  apply Finset.sum_congr rfl
  intro j _
  simp only [dif_pos j.isLt, enc_smul, scalar_pow]
  change ((j.val + 1 : ℕ) : K p) ^ exponent p r • encode p n (M.act _ _ _ v) =
    ((j.val + 1 : ℕ) : K p) ^ exponent p r •
      action M (indexUnit (j.val + 1) (Nat.succ_pos _) (by have := j.isLt; omega)) (encode p n v)
  rw [action_index]

lemma average_eig (M : DeltaModule p n hp) (r : ℕ) (b : (K p)ˣ) (v : V p n) :
    action M b (average M r v) = (b : K p)^r • average M r v := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    ← action_mul]
  rw [smul_comm ((b : K p)^r) (-1 : K p)]
  congr 1
  rw [Finset.smul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft b)]
  apply Finset.sum_congr rfl
  intro a _
  change (a : K p)^exponent p r • action M (b * a) v =
    (b : K p)^r • (((b * a : (K p)ˣ) : K p)^exponent p r • action M (b * a) v)
  simp only [Units.val_mul, mul_pow, smul_smul]
  rw [← mul_assoc, mul_comm ((b : K p)^r), weight, one_mul]

lemma average_comm (M : DeltaModule p n hp) (r : ℕ) (b : (K p)ˣ) (v : V p n) :
    average M r (action M b v) = action M b (average M r v) := by
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    ← action_mul, mul_comm b]

lemma map_average (M : DeltaModule p n hp) (r : ℕ) (v : V p n)
    {E : Type} [AddCommGroup E] [Module (K p) E] (L : V p n →ₗ[K p] E)
    (h : ∀ a : (K p)ˣ, L (action M a v) = (a : K p)^r • L v) :
    L (average M r v) = L v := by
  have hp' := hp.1
  have hn : ((p - 1 : ℕ) : K p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hterm (a : (K p)ˣ) : L ((a : K p)^exponent p r • action M a v) = L v := by
    rw [map_smul, h, smul_smul, weight, one_smul]
  simp only [average, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
  have hs : (∑ a : (K p)ˣ, (a : K p)^exponent p r • L (action M a v)) =
      ∑ _ : (K p)ˣ, L v := by
    apply Finset.sum_congr rfl
    exact fun a _ => (map_smul L _ _).symm.trans (hterm a)
  rw [hs, Finset.sum_const, Finset.card_univ, ZMod.card_units,
    ← Nat.cast_smul_eq_nsmul (K p), hn, smul_smul, neg_mul_neg, one_mul, one_smul]

set_option maxHeartbeats 1000000 in
lemma eig_quot (M : DeltaModule p n hp) (r : ℕ) :
    HasNonzeroEigenspace M r ↔ HasDegreePQuotient M r := by
  constructor
  · rintro ⟨v, hv, he⟩
    have hz : encode p n v ≠ 0 := fun h => hv ((encode p n).injective (by simpa using h))
    obtain ⟨i, hi⟩ : ∃ i, encode p n v i ≠ 0 := by simpa [funext_iff, Pi.zero_apply] using hz
    let L := (LinearMap.proj i : V p n →ₗ[K p] K p).comp (average M r)
    have hL : L (encode p n v) ≠ 0 := by
      change average M r (encode p n v) i ≠ 0
      rw [show average M r (encode p n v) = encode p n v from
        map_average M r _ LinearMap.id ((eig_iff M r v).1 he)]
      exact hi
    refine ⟨fun w => (scalar p).symm (L (encode p n w)), ?_, ?_, ?_, ?_⟩
    · intro x y
      apply (scalar p).injective
      simp only [scalar_add, RingEquiv.apply_symm_apply, enc_add hp.1, map_add]
    · intro c x
      apply (scalar p).injective
      simp only [scalar_mul, RingEquiv.apply_symm_apply, enc_smul hp.1, map_smul,
        smul_eq_mul]
    · intro y
      refine ⟨(encode p n).symm ((scalar p y / L (encode p n v)) • encode p n v), ?_⟩
      simp [div_mul_cancel₀ _ hL]
    · intro a ha hb w
      apply (scalar p).injective
      simp only [scalar_mul, RingEquiv.apply_symm_apply, scalar_pow]
      have h := average_comm M r (indexUnit a ha hb) (encode p n w)
      rw [average_eig M r] at h
      rw [action_index] at h
      exact congrFun h i
  · rintro ⟨q, hadd, hsmul, hsurj, he⟩
    let L : V p n →ₗ[K p] K p :=
      { toFun := fun w => scalar p (q ((encode p n).symm w))
        map_add' := by
          intro x y
          obtain ⟨x, rfl⟩ := (encode p n).surjective x
          obtain ⟨y, rfl⟩ := (encode p n).surjective y
          rw [← enc_add hp.1]
          simp only [Equiv.symm_apply_apply, hadd]
          exact (scalar p).map_add _ _
        map_smul' := by
          intro c x
          obtain ⟨c, rfl⟩ := (scalar p).surjective c
          obtain ⟨x, rfl⟩ := (encode p n).surjective x
          change scalar p (q ((encode p n).symm (scalar p c • encode p n x))) = _
          rw [← enc_smul hp.1]
          simp only [Equiv.symm_apply_apply, hsmul]
          exact (scalar p).map_mul _ _ }
    obtain ⟨v, hv⟩ := hsurj ((scalar p).symm 1)
    have hL : L (average M r (encode p n v)) = 1 := by
      rw [map_average]
      · simp [L, hv]
      · intro a
        change scalar p (q ((encode p n).symm (action M a (encode p n v)))) = _
        simp only [action, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply, he]
        simp [smul_eq_mul, L]
    refine ⟨charProj M r v, ?_, (eig_iff M r _).2 (by simp [encode_proj, average_eig])⟩
    intro h
    have h' := congrArg (fun w => L (encode p n w)) h
    simpa [encode_proj, hL] using h'

lemma iso_eig (A : DeltaModule p m hp) (G : DeltaModule p n hp) (I : ArtinIso A G) (r : ℕ) :
    HasNonzeroEigenspace A r ↔ HasNonzeroEigenspace G r := by
  have inj : Function.Injective I.toFun := Function.LeftInverse.injective I.left_inv
  have hz : I.toFun (vecZero m p hp.1) = vecZero n p hp.1 := by
    have zero_smul {k : ℕ} (v : Fin k → Fin p) :
        vecSmul p hp.1 ⟨0, by have := hp.1; omega⟩ v = vecZero k p hp.1 := by
      funext i
      exact Fin.ext (by simp [vecSmul, fpMul, vecZero])
    simpa only [zero_smul] using I.map_smul ⟨0, by have := hp.1; omega⟩ (vecZero m p hp.1)
  have he (v : Fin m → Fin p) : InEigenspace A r v ↔ InEigenspace G r (I.toFun v) := by
    simp only [InEigenspace, ← I.map_act, ← I.map_smul, inj.eq_iff]
  constructor
  · rintro ⟨v, hv, he'⟩
    exact ⟨I.toFun v, fun h => hv (inj (h.trans hz.symm)), (he v).1 he'⟩
  · rintro ⟨w, hw, he'⟩
    obtain ⟨v, rfl⟩ := Function.RightInverse.surjective I.right_inv w
    exact ⟨v, fun h => hw (h ▸ hz), (he v).2 he'⟩

end
end OMA.P_mo_374992

open OMA.P_mo_374992

theorem OMA.solution : type_of% @OMA.S_mo_374992.main := by
  constructor
  · intro p n hp M r v
    letI : Fact p.Prime := ⟨Nat.prime_def.2 hp⟩
    refine ⟨(eig_iff M r _).2 (by simp [encode_proj, average_eig]), fun h => ?_⟩
    apply (encode p n).injective
    rw [encode_proj]
    exact map_average M r _ LinearMap.id ((eig_iff M r v).1 h)
  · intro p m n hp A G r I
    letI : Fact p.Prime := ⟨Nat.prime_def.2 hp⟩
    exact (iso_eig A G I r).trans (eig_quot G r)
