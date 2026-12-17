import OMAStatements.S_mo_344383
import Mathlib

open OMA.S_mo_344383

namespace OMA.P_mo_344383

open Finset

section Fld
variable (F : CharZeroField)

theorem Fmul_zero (a : F.carrier) : F.mul a F.zero = F.zero := by
  have h1 : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun z => F.add z (F.neg (F.mul a F.zero))) h1
  rw [F.add_neg, F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
  exact h2.symm

noncomputable abbrev cr : CommRing F.carrier where
  add := F.add
  add_assoc := F.add_assoc
  zero := F.zero
  zero_add := F.zero_add
  add_zero := fun a => by
    show F.add a F.zero = a
    rw [F.add_comm]; exact F.zero_add a
  nsmul := @nsmulRec F.carrier ⟨F.zero⟩ ⟨F.add⟩
  neg := F.neg
  zsmul := @zsmulRec F.carrier ⟨F.zero⟩ ⟨F.add⟩ ⟨F.neg⟩ (@nsmulRec F.carrier ⟨F.zero⟩ ⟨F.add⟩)
  neg_add_cancel := fun a => by
    show F.add (F.neg a) a = F.zero
    rw [F.add_comm]; exact F.add_neg a
  add_comm := F.add_comm
  mul := F.mul
  left_distrib := F.left_distrib
  right_distrib := fun a b c => by
    show F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c)
    rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]
  zero_mul := fun a => by
    show F.mul F.zero a = F.zero
    rw [F.mul_comm]; exact Fmul_zero F a
  mul_zero := Fmul_zero F
  mul_assoc := F.mul_assoc
  one := F.one
  one_mul := F.one_mul
  mul_one := fun a => by
    show F.mul a F.one = a
    rw [F.mul_comm]; exact F.one_mul a
  mul_comm := F.mul_comm

noncomputable instance fld : Field F.carrier where
  __ := cr F
  inv := fun a => @ite _ (a = F.zero) (Classical.propDecidable _) F.zero (F.inv a)
  exists_pair_ne := ⟨F.zero, F.one, fun h => F.one_ne_zero h.symm⟩
  mul_inv_cancel := fun a ha => by
    show F.mul a (@ite _ (a = F.zero) (Classical.propDecidable _) F.zero (F.inv a)) = F.one
    rw [if_neg (show ¬ a = F.zero from ha)]; exact F.mul_inv a ha
  nnqsmul := _
  qsmul := _
  inv_zero := by
    show (@ite _ (F.zero = F.zero) (Classical.propDecidable _) F.zero (F.inv F.zero)) = F.zero
    rw [if_pos rfl]

@[simp] theorem eadd (a b : F.carrier) : F.add a b = a + b := rfl
@[simp] theorem emul (a b : F.carrier) : F.mul a b = a * b := rfl
@[simp] theorem eneg (a : F.carrier) : F.neg a = -a := rfl
@[simp] theorem ezero : F.zero = 0 := rfl
@[simp] theorem eone : F.one = 1 := rfl

theorem einv (a : F.carrier) (h : a ≠ 0) : F.inv a = a⁻¹ := by
  show F.inv a = @ite _ (a = F.zero) (Classical.propDecidable _) F.zero (F.inv a)
  rw [if_neg (show ¬ a = F.zero from h)]

theorem natCast_rec (n : ℕ) :
    (n : F.carrier) = Nat.rec F.zero (fun _ acc => F.add acc F.one) n := by
  induction n with
  | zero => rw [Nat.cast_zero]; rfl
  | succ n ih => rw [Nat.cast_succ, ih]; rfl

instance cz : CharZero F.carrier := charZero_of_inj_zero fun n h => by
  by_contra hn
  exact F.ofNat_ne_zero n hn (by rw [← natCast_rec]; exact h)

@[simp] theorem eofNat (n : ℕ) : ofNatF F n = (n : F.carrier) := by
  induction n with
  | zero => rw [Nat.cast_zero]; rfl
  | succ n ih => rw [Nat.cast_succ, ← ih]; rfl

@[simp] theorem epow (a : F.carrier) (k : ℕ) : powF F a k = a ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ, ← ih]; rfl

@[simp] theorem efact (k : ℕ) : natFact k = Nat.factorial k := by
  induction k with
  | zero => rfl
  | succ k ih => show (k + 1) * natFact k = (k + 1) * Nat.factorial k; rw [ih]

@[simp] theorem einv1 : F.inv 1 = 1 := by
  rw [einv F 1 one_ne_zero, inv_one]

theorem fact_ne (k : ℕ) : ((Nat.factorial k : ℕ) : F.carrier) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)

end Fld

section Vec
variable {F : CharZeroField}

instance acg (V : VecSpace F) : AddCommGroup V.carrier where
  add := V.add
  add_assoc := V.add_assoc
  zero := V.zero
  zero_add := V.zero_add
  add_zero := fun u => by
    show V.add u V.zero = u
    rw [V.add_comm]; exact V.zero_add u
  nsmul := @nsmulRec V.carrier ⟨V.zero⟩ ⟨V.add⟩
  neg := V.neg
  zsmul := @zsmulRec V.carrier ⟨V.zero⟩ ⟨V.add⟩ ⟨V.neg⟩ (@nsmulRec V.carrier ⟨V.zero⟩ ⟨V.add⟩)
  neg_add_cancel := fun u => by
    show V.add (V.neg u) u = V.zero
    rw [V.add_comm]; exact V.add_neg u
  add_comm := V.add_comm

noncomputable instance md (V : VecSpace F) : Module F.carrier V.carrier where
  smul := V.smul
  one_smul := V.one_smul
  mul_smul := V.mul_smul
  smul_zero := fun a => by
    have h : V.smul a V.zero = V.smul a V.zero + V.smul a V.zero := by
      show V.smul a V.zero = V.add (V.smul a V.zero) (V.smul a V.zero)
      rw [← V.smul_add, V.zero_add]
    calc V.smul a V.zero = (V.smul a V.zero + V.smul a V.zero) - V.smul a V.zero := by
          rw [add_sub_cancel_right]
      _ = V.smul a V.zero - V.smul a V.zero := by rw [← h]
      _ = 0 := sub_self _
  smul_add := V.smul_add
  add_smul := V.add_smul
  zero_smul := fun u => by
    have h : V.smul F.zero u = V.smul F.zero u + V.smul F.zero u := by
      show V.smul F.zero u = V.add (V.smul F.zero u) (V.smul F.zero u)
      rw [← V.add_smul, F.zero_add]
    calc V.smul F.zero u = (V.smul F.zero u + V.smul F.zero u) - V.smul F.zero u := by
          rw [add_sub_cancel_right]
      _ = V.smul F.zero u - V.smul F.zero u := by rw [← h]
      _ = 0 := sub_self _

variable {V : VecSpace F}

@[simp] theorem vadd (u w : V.carrier) : V.add u w = u + w := rfl
@[simp] theorem vneg (u : V.carrier) : V.neg u = -u := rfl
@[simp] theorem vzero : V.zero = (0 : V.carrier) := rfl
@[simp] theorem vsmul (a : F.carrier) (u : V.carrier) : V.smul a u = a • u := rfl

def toL (T : LinEnd F V) : V.carrier →ₗ[F.carrier] V.carrier where
  toFun := T.toFun
  map_add' := T.map_add
  map_smul' := fun a u => T.map_smul a u

@[simp] theorem toL_apply (T : LinEnd F V) (u : V.carrier) : toL T u = T.toFun u := rfl

@[simp] theorem lmap_add (T : LinEnd F V) (u w : V.carrier) :
    T.toFun (u + w) = T.toFun u + T.toFun w := T.map_add u w
@[simp] theorem lmap_smul (T : LinEnd F V) (a : F.carrier) (u : V.carrier) :
    T.toFun (a • u) = a • T.toFun u := T.map_smul a u
@[simp] theorem lmap_zero (T : LinEnd F V) : T.toFun 0 = 0 := (toL T).map_zero
@[simp] theorem lmap_neg (T : LinEnd F V) (u : V.carrier) : T.toFun (-u) = -T.toFun u :=
  (toL T).map_neg u

theorem iter_eq (T : LinEnd F V) (k : ℕ) (v : V.carrier) : iterLin T k v = ((toL T) ^ k) v := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ← ih]; rfl

theorem finSum_eq (V : VecSpace F) : ∀ (m : ℕ) (g : Fin m → V.carrier), finSumV V m g = ∑ i, g i
  | 0, g => by simp [finSumV]
  | m + 1, g => by rw [Fin.sum_univ_castSucc, ← finSum_eq V m]; rfl

theorem exp_eq (T : LinEnd F V) (N : ℕ) (t : F.carrier) (v : V.carrier) :
    expTrunc T N t v =
      ∑ k ∈ range N, (t ^ k / (Nat.factorial k : F.carrier)) • ((toL T) ^ k) v := by
  unfold expTrunc
  rw [finSum_eq, ← Fin.sum_univ_eq_sum_range
    (fun k => (t ^ k / (Nat.factorial k : F.carrier)) • ((toL T) ^ k) v)]
  apply Finset.sum_congr rfl
  intro k _
  rw [iter_eq, epow, efact, eofNat, einv F _ (fact_ne F _)]
  rfl

theorem vanish (L : Module.End F.carrier V.carrier) (v : V.carrier) (N : ℕ) (h : (L ^ N) v = 0)
    (n : ℕ) (hn : N ≤ n) : (L ^ n) v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm N d, pow_add, Module.End.mul_apply, h, map_zero]

theorem sum_ext (L : Module.End F.carrier V.carrier) (v : V.carrier) (c : ℕ → F.carrier)
    (N M : ℕ) (h : (L ^ N) v = 0) (hNM : N ≤ M) :
    ∑ k ∈ range M, c k • (L ^ k) v = ∑ k ∈ range N, c k • (L ^ k) v := by
  symm
  apply Finset.sum_subset (Finset.range_mono hNM)
  intro k _ hk'
  simp only [Finset.mem_range, not_lt] at hk'
  rw [vanish L v N h k hk', smul_zero]

theorem binom (s t : F.carrier) (n : ℕ) :
    (s + t) ^ n / (Nat.factorial n : F.carrier) =
      ∑ m ∈ range (n + 1), s ^ m / (Nat.factorial m : F.carrier) *
        (t ^ (n - m) / (Nat.factorial (n - m) : F.carrier)) := by
  rw [add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [Nat.cast_choose F.carrier hmn]
  have h1 := fact_ne F m
  have h2 := fact_ne F (n - m)
  have h3 := fact_ne F n
  field_simp

theorem group_law (L : Module.End F.carrier V.carrier) (v : V.carrier) (N : ℕ)
    (h : (L ^ N) v = 0) (s t : F.carrier) :
    ∑ j ∈ range N, (s ^ j / (Nat.factorial j : F.carrier)) •
        (L ^ j) (∑ k ∈ range N, (t ^ k / (Nat.factorial k : F.carrier)) • (L ^ k) v) =
      ∑ n ∈ range N, ((s + t) ^ n / (Nat.factorial n : F.carrier)) • (L ^ n) v := by
  have hA : ∀ j ∈ range N, (s ^ j / (Nat.factorial j : F.carrier)) •
        (L ^ j) (∑ k ∈ range N, (t ^ k / (Nat.factorial k : F.carrier)) • (L ^ k) v) =
      ∑ k ∈ range (N - j), (s ^ j / (Nat.factorial j : F.carrier) *
        (t ^ k / (Nat.factorial k : F.carrier))) • (L ^ (j + k)) v := by
    intro j _
    rw [map_sum, Finset.smul_sum]
    have e1 : ∀ k ∈ range N, (s ^ j / (Nat.factorial j : F.carrier)) •
        (L ^ j) ((t ^ k / (Nat.factorial k : F.carrier)) • (L ^ k) v) =
        (s ^ j / (Nat.factorial j : F.carrier) * (t ^ k / (Nat.factorial k : F.carrier))) •
          (L ^ (j + k)) v := by
      intro k _
      rw [map_smul, smul_smul, pow_add, Module.End.mul_apply]
    rw [Finset.sum_congr rfl e1]
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.sub_le N j))
    intro k _ hk'
    simp only [Finset.mem_range, not_lt] at hk'
    rw [vanish L v N h (j + k) (by omega), smul_zero]
  have hB : ∀ n ∈ range N, ((s + t) ^ n / (Nat.factorial n : F.carrier)) • (L ^ n) v =
      ∑ m ∈ range (n + 1), (s ^ m / (Nat.factorial m : F.carrier) *
        (t ^ (n - m) / (Nat.factorial (n - m) : F.carrier))) • (L ^ n) v := by
    intro n _
    rw [← Finset.sum_smul, binom]
  have hC : ∀ Fn : ℕ → ℕ → V.carrier,
      ∑ i ∈ range N, ∑ j ∈ Ico i N, Fn i j = ∑ j ∈ range N, ∑ i ∈ range (j + 1), Fn i j := by
    intro Fn
    simp_rw [Finset.range_eq_Ico]
    exact Finset.sum_Ico_Ico_comm 0 N Fn
  rw [Finset.sum_congr rfl hA, Finset.sum_congr rfl hB]
  refine Eq.trans ?_ (hC (fun i j => (s ^ i / (Nat.factorial i : F.carrier) *
        (t ^ (j - i) / (Nat.factorial (j - i) : F.carrier))) • (L ^ j) v))
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left]

theorem part1 (T : LinEnd F V) (v : V.carrier) :
    (∀ N M t, iterLin T N v = V.zero → iterLin T M v = V.zero →
        expTrunc T N t v = expTrunc T M t v) ∧
      (∀ N, 1 ≤ N → iterLin T N v = V.zero →
        expTrunc T N F.zero v = v ∧
        (∀ s t, expTrunc T N s (expTrunc T N t v) = expTrunc T N (F.add s t) v) ∧
        (∀ t, expTrunc T N (F.neg t) (expTrunc T N t v) = v)) ∧
      (∀ N, 2 ≤ N → iterLin T N v = V.zero →
        ∃ rem : F.carrier → V.carrier, ∀ t,
          expTrunc T N t v =
            V.add (V.add v (V.smul t (T.toFun v))) (V.smul (F.mul t t) (rem t))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro N M t hN hM
    rw [iter_eq, vzero] at hN hM
    rw [exp_eq, exp_eq, ← sum_ext (toL T) v _ N (N + M) hN (by omega),
      ← sum_ext (toL T) v _ M (N + M) hM (by omega)]
  · intro N hN1 hN
    rw [iter_eq, vzero] at hN
    have h0 : expTrunc T N F.zero v = v := by
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      rw [exp_eq, Finset.sum_range_succ']
      simp
    have hg : ∀ s t, expTrunc T N s (expTrunc T N t v) = expTrunc T N (F.add s t) v := by
      intro s t
      rw [exp_eq T N s, exp_eq T N t, exp_eq T N (F.add s t), eadd]
      exact group_law (toL T) v N hN s t
    refine ⟨h0, hg, fun t => ?_⟩
    rw [hg, show F.add (F.neg t) t = F.zero by rw [F.add_comm]; exact F.add_neg t, h0]
  · intro N hN2 _
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
    refine ⟨fun t => ∑ k ∈ range M,
      (t ^ k / (Nat.factorial (k + 2) : F.carrier)) • ((toL T) ^ (k + 2)) v, fun t => ?_⟩
    rw [exp_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [vadd, vsmul, emul, Finset.smul_sum, smul_smul]
    have e : ∀ k ∈ range M, (t ^ (k + 1 + 1) / (Nat.factorial (k + 1 + 1) : F.carrier)) •
        ((toL T) ^ (k + 1 + 1)) v =
        (t * t * (t ^ k / (Nat.factorial (k + 2) : F.carrier))) • ((toL T) ^ (k + 2)) v := by
      intro k _
      congr 1
      ring
    rw [Finset.sum_congr rfl e]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, zero_add, pow_one,
      Nat.factorial_one, toL_apply]
    abel

end Vec

section Rep
variable {F : CharZeroField} {V : VecSpace F}

theorem weight_nat (R : Sl2Rep F V) (v : V.carrier) (lam : F.carrier)
    (hv : v ≠ V.zero) (he : R.e.toFun v = V.zero) (hh : R.h.toFun v = V.smul lam v)
    (hN : ∃ N, iterLin R.f N v = V.zero) : ∃ n : ℕ, lam = ofNatF F n := by
  classical
  simp only [vzero, vsmul] at hv he hh hN
  have bhf := R.bracket_hf
  have bef := R.bracket_ef
  simp only [vadd, vneg, vsmul, eofNat, eneg, Nat.cast_ofNat] at bhf bef
  have hk : ∀ k : ℕ, R.h.toFun (iterLin R.f k v) = (lam - 2 * (k : F.carrier)) • iterLin R.f k v := by
    intro k
    induction k with
    | zero => simpa [iterLin] using hh
    | succ k ih =>
      have hb := bhf (iterLin R.f k v)
      rw [ih, lmap_smul] at hb
      show R.h.toFun (R.f.toFun (iterLin R.f k v)) =
        (lam - 2 * ((k + 1 : ℕ) : F.carrier)) • R.f.toFun (iterLin R.f k v)
      push_cast
      linear_combination (norm := module) hb
  have ek : ∀ k : ℕ, R.e.toFun (iterLin R.f (k + 1) v) =
      (((k : F.carrier) + 1) * (lam - k)) • iterLin R.f k v := by
    intro k
    induction k with
    | zero =>
      have hb := bef v
      rw [he, lmap_zero, hh] at hb
      show R.e.toFun (R.f.toFun v) = ((((0 : ℕ) : F.carrier) + 1) * (lam - ((0 : ℕ) : F.carrier))) • v
      push_cast
      linear_combination (norm := module) hb
    | succ k ih =>
      have hb := bef (iterLin R.f (k + 1) v)
      rw [ih, lmap_smul, hk (k + 1)] at hb
      rw [show R.f.toFun (iterLin R.f k v) = iterLin R.f (k + 1) v from rfl] at hb
      show R.e.toFun (R.f.toFun (iterLin R.f (k + 1) v)) =
        ((((k + 1 : ℕ) : F.carrier) + 1) * (lam - ((k + 1 : ℕ) : F.carrier))) •
          iterLin R.f (k + 1) v
      push_cast at hb ⊢
      linear_combination (norm := module) hb
  have hex : ∃ N, iterLin R.f N v = 0 := hN
  have hspec : iterLin R.f (Nat.find hex) v = 0 := Nat.find_spec hex
  have hne : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hspec
    exact hv hspec
  obtain ⟨M, hM⟩ : ∃ M, Nat.find hex = M + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hmin : iterLin R.f M v ≠ 0 := Nat.find_min hex (by omega)
  rw [hM] at hspec
  have h1 := ek M
  rw [hspec, lmap_zero] at h1
  have hc := (smul_eq_zero.mp h1.symm).resolve_right hmin
  have hM1 : ((M : F.carrier) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero M
  refine ⟨M, ?_⟩
  rw [eofNat]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left hM1)

theorem level (A : AffineSl2Rep F V) (v : V.carrier) (lam k : F.carrier)
    (hv : v ≠ V.zero) (he0 : A.horiz.e.toFun v = V.zero) (he1 : A.affine.e.toFun v = V.zero)
    (hh0 : A.horiz.h.toFun v = V.smul lam v) (hc : A.c.toFun v = V.smul k v)
    (hN0 : ∃ N0, iterLin A.horiz.f N0 v = V.zero) (hN1 : ∃ N1, iterLin A.affine.f N1 v = V.zero) :
    ∃ m n : ℕ, lam = ofNatF F m ∧ k = ofNatF F (m + n) := by
  obtain ⟨m, hm⟩ := weight_nat A.horiz v lam hv he0 hh0 hN0
  have hh1 : A.affine.h.toFun v = V.smul (F.add k (F.neg lam)) v := by
    have hs := A.cartan_sum v
    rw [hh0, hc] at hs
    simp only [vadd, vsmul, eadd, eneg] at hs ⊢
    rw [add_smul, neg_smul, ← hs]
    abel
  obtain ⟨n, hn⟩ := weight_nat A.affine v _ hv he1 hh1 hN1
  refine ⟨m, n, hm, ?_⟩
  simp only [eadd, eneg, eofNat] at hm hn ⊢
  push_cast
  rw [← hm, ← hn]
  ring

end Rep

section Verma
variable {F : CharZeroField}

theorem fss_ext {u w : (finSuppVec F).carrier}
    (h : ∀ m, FinSuppSeq.coeff u m = FinSuppSeq.coeff w m) : u = w := by
  have h' : ∀ (a b : FinSuppSeq F), (∀ m, a.coeff m = b.coeff m) → a = b := by
    intro a b hab
    cases a; cases b
    congr 1
    funext m
    exact hab m
  exact h' u w h

theorem part3 :
    LocallyNilpotent (vermaM1Sl2 F).e ∧
      (∀ N : Nat, iterLin (vermaM1Sl2 F).f N (vermaBase F 0) ≠ (finSuppVec F).zero) ∧
      vermaBase F 0 ≠ (finSuppVec F).zero ∧
      (vermaM1Sl2 F).e.toFun (vermaBase F 0) = (finSuppVec F).zero ∧
      (vermaM1Sl2 F).h.toFun (vermaBase F 0) = (finSuppVec F).smul (F.neg F.one) (vermaBase F 0) ∧
      (∀ n : Nat, F.neg F.one ≠ ofNatF F n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨B, hB⟩ := @FinSuppSeq.hasBound F u
    refine ⟨B, ?_⟩
    have key : ∀ j m, B ≤ m + j →
        FinSuppSeq.coeff (iterLin (vermaM1Sl2 F).e j u) m = F.zero := by
      intro j
      induction j with
      | zero => intro m hm; exact hB m (by omega)
      | succ j ih =>
        intro m hm
        show F.mul (F.neg (ofNatF F ((m + 1) * (m + 1))))
          (FinSuppSeq.coeff (iterLin (vermaM1Sl2 F).e j u) (m + 1)) = F.zero
        rw [ih (m + 1) (by omega)]
        exact Fmul_zero F _
    apply fss_ext
    intro m
    exact key B m (by omega)
  · have key : ∀ N m, FinSuppSeq.coeff (iterLin (vermaM1Sl2 F).f N (vermaBase F 0)) m =
        if m = N then F.one else F.zero := by
      intro N
      induction N with
      | zero => intro m; rfl
      | succ N ih =>
        intro m
        cases m with
        | zero =>
          show F.zero = _
          rw [if_neg (by omega)]
        | succ m =>
          show FinSuppSeq.coeff (iterLin (vermaM1Sl2 F).f N (vermaBase F 0)) m = _
          rw [ih m]
          by_cases hm : m = N
          · rw [if_pos hm, if_pos (by omega)]
          · rw [if_neg hm, if_neg (by omega)]
    intro N hN
    have h1 := key N N
    rw [hN, if_pos rfl] at h1
    exact F.one_ne_zero h1.symm
  · intro h
    have h1 := congrArg (fun u => FinSuppSeq.coeff u 0) h
    exact F.one_ne_zero h1
  · apply fss_ext
    intro m
    show F.mul (F.neg (ofNatF F ((m + 1) * (m + 1))))
      (if m + 1 = 0 then F.one else F.zero) = F.zero
    rw [if_neg (Nat.succ_ne_zero m)]
    exact Fmul_zero F _
  · apply fss_ext
    intro m
    show F.mul (F.neg (ofNatF F (2 * m + 1))) (if m = 0 then F.one else F.zero) =
      F.mul (F.neg F.one) (if m = 0 then F.one else F.zero)
    cases m with
    | zero => simp
    | succ m => rw [if_neg (Nat.succ_ne_zero m), Fmul_zero, Fmul_zero]
  · intro n h
    simp only [eneg, eone, eofNat] at h
    have h2 : ((n + 1 : ℕ) : F.carrier) = 0 := by
      push_cast
      rw [← h]
      ring
    exact Nat.succ_ne_zero n (by exact_mod_cast h2)

end Verma

section Fund
variable {F : CharZeroField}

theorem expF2 {V : VecSpace F} (T : LinEnd F V) (t : F.carrier) (u : V.carrier) :
    expTrunc T 2 t u = u + t • T.toFun u := by
  rw [exp_eq]
  simp [Finset.sum_range_succ]

theorem fadd (u w : (fundVec F).carrier) :
    u + w = ((Prod.fst u + Prod.fst w : F.carrier), (Prod.snd u + Prod.snd w : F.carrier)) := rfl
theorem fsmul (a : F.carrier) (u : (fundVec F).carrier) :
    a • u = ((a * Prod.fst u : F.carrier), (a * Prod.snd u : F.carrier)) := rfl
theorem fneg (u : (fundVec F).carrier) :
    -u = ((-Prod.fst u : F.carrier), (-Prod.snd u : F.carrier)) := rfl
theorem fe (u : (fundVec F).carrier) :
    (fundSl2 F).e.toFun u = ((Prod.snd u : F.carrier), (0 : F.carrier)) := rfl
theorem ff (u : (fundVec F).carrier) :
    (fundSl2 F).f.toFun u = ((0 : F.carrier), (Prod.fst u : F.carrier)) := rfl
theorem fh (u : (fundVec F).carrier) :
    (fundSl2 F).h.toFun u = ((Prod.fst u : F.carrier), (-Prod.snd u : F.carrier)) := rfl

theorem E1fst (u : (fundVec F).carrier) :
    Prod.fst (expTrunc (fundSl2 F).e 2 F.one u) = Prod.fst u + Prod.snd u := by
  rw [expF2]
  show Prod.fst u + 1 * Prod.snd u = Prod.fst u + Prod.snd u
  ring

theorem E1snd (u : (fundVec F).carrier) :
    Prod.snd (expTrunc (fundSl2 F).e 2 F.one u) = Prod.snd u := by
  rw [expF2]
  show Prod.snd u + 1 * 0 = Prod.snd u
  ring

theorem Fm1fst (u : (fundVec F).carrier) :
    Prod.fst (expTrunc (fundSl2 F).f 2 (F.neg F.one) u) = Prod.fst u := by
  rw [expF2]
  show Prod.fst u + -1 * 0 = Prod.fst u
  ring

theorem Fm1snd (u : (fundVec F).carrier) :
    Prod.snd (expTrunc (fundSl2 F).f 2 (F.neg F.one) u) = Prod.snd u - Prod.fst u := by
  rw [expF2]
  show Prod.snd u + -1 * Prod.fst u = Prod.snd u - Prod.fst u
  ring

theorem weyl_fst (u : (fundVec F).carrier) : Prod.fst (fundWeylS F u) = Prod.snd u := by
  unfold fundWeylS
  simp only [E1fst, E1snd, Fm1fst, Fm1snd]
  ring

theorem weyl_snd (u : (fundVec F).carrier) : Prod.snd (fundWeylS F u) = -Prod.fst u := by
  unfold fundWeylS
  simp only [E1fst, E1snd, Fm1fst, Fm1snd]
  ring

theorem part4 :
    LocallyNilpotent (fundSl2 F).e ∧
      LocallyNilpotent (fundSl2 F).f ∧
      (∀ u, fundWeylS F (fundWeylS F u) = (fundVec F).neg u) ∧
      (∀ u, fundWeylS F ((fundSl2 F).e.toFun u) =
        (fundVec F).neg ((fundSl2 F).f.toFun (fundWeylS F u))) ∧
      (∀ u, fundWeylS F ((fundSl2 F).f.toFun u) =
        (fundVec F).neg ((fundSl2 F).e.toFun (fundWeylS F u))) ∧
      (∀ u, fundWeylS F ((fundSl2 F).h.toFun u) =
        (fundVec F).neg ((fundSl2 F).h.toFun (fundWeylS F u))) := by
  refine ⟨fun u => ⟨2, rfl⟩, fun u => ⟨2, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro u
    apply Prod.ext
    · show Prod.fst (fundWeylS F (fundWeylS F u)) = -Prod.fst u
      rw [weyl_fst, weyl_snd]
    · show Prod.snd (fundWeylS F (fundWeylS F u)) = -Prod.snd u
      rw [weyl_snd, weyl_fst]
  · intro u
    apply Prod.ext
    · show Prod.fst (fundWeylS F ((fundSl2 F).e.toFun u)) = -(0 : F.carrier)
      rw [weyl_fst]
      show (0 : F.carrier) = -0
      rw [neg_zero]
    · show Prod.snd (fundWeylS F ((fundSl2 F).e.toFun u)) = -(Prod.fst (fundWeylS F u))
      rw [weyl_snd, weyl_fst]
      rfl
  · intro u
    apply Prod.ext
    · show Prod.fst (fundWeylS F ((fundSl2 F).f.toFun u)) = -(Prod.snd (fundWeylS F u))
      rw [weyl_fst, weyl_snd]
      show Prod.fst u = -(-Prod.fst u)
      rw [neg_neg]
    · show Prod.snd (fundWeylS F ((fundSl2 F).f.toFun u)) = -(0 : F.carrier)
      rw [weyl_snd]
      rfl
  · intro u
    apply Prod.ext
    · show Prod.fst (fundWeylS F ((fundSl2 F).h.toFun u)) = -(Prod.fst (fundWeylS F u))
      rw [weyl_fst, weyl_fst]
      rfl
    · show Prod.snd (fundWeylS F ((fundSl2 F).h.toFun u)) = -(-(Prod.snd (fundWeylS F u)))
      rw [weyl_snd, weyl_snd]
      show -Prod.fst u = -(-(-Prod.fst u))
      rw [neg_neg]

end Fund

end OMA.P_mo_344383

theorem OMA.solution : type_of% @OMA.S_mo_344383.main := by
  refine ⟨fun F V T v => OMA.P_mo_344383.part1 T v, ?_, ?_, fun F => OMA.P_mo_344383.part3,
    ⟨fun F => OMA.P_mo_344383.part4, ratField.one_ne_zero⟩⟩
  · intro F V R v lam hv he hh hN
    exact OMA.P_mo_344383.weight_nat R v lam hv he hh hN
  · intro F V A v lam k hv he0 he1 hh0 hc hN0 hN1
    exact OMA.P_mo_344383.level A v lam k hv he0 he1 hh0 hc hN0 hN1
