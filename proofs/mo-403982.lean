import OMAStatements.S_mo_403982
import Mathlib

open OMA.S_mo_403982

namespace OMA.P_mo_403982

open IsLocalRing

section General

variable {R : Type} [CommRing R] [IsLocalRing R]

lemma smul_one_res_zero {r : R} (hr : r ∈ maximalIdeal R) :
    r • (1 : ResidueField R) = 0 := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (residue_eq_zero_iff r).2 hr

lemma res_eq_smul_one (y : ResidueField R) : ∃ r : R, y = r • (1 : ResidueField R) := by
  obtain ⟨r, rfl⟩ := residue_surjective y
  exact ⟨r, (Algebra.algebraMap_eq_smul_one r)⟩

variable {M : Type} [AddCommGroup M] [Module R M]

lemma lin_eq (f : ResidueField R →ₗ[R] M) (y : ResidueField R) :
    ∃ r : R, y = r • (1 : ResidueField R) ∧ f y = r • f 1 := by
  obtain ⟨r, hr⟩ := res_eq_smul_one y
  exact ⟨r, hr, by rw [hr, map_smul]⟩

lemma evalMap_inj : Function.Injective (evalMap R M) := by
  intro f g h
  change f 1 = g 1 at h
  refine LinearMap.ext fun y => ?_
  obtain ⟨r, hr, _⟩ := lin_eq f y
  rw [hr, map_smul, map_smul, h]

lemma eval_mem_socle (f : ResidueField R →ₗ[R] M) : evalMap R M f ∈ socle R M := by
  intro r hr
  change r • f 1 = 0
  rw [← map_smul, smul_one_res_zero hr, map_zero]

lemma socle_le : socle R M ≤ localCohomZero R M := by
  intro x hx
  refine ⟨1, fun r hr => ?_⟩
  rw [pow_one] at hr
  exact hx r hr

noncomputable def liftS (x : M) (hx : x ∈ socle R M) : ResidueField R →ₗ[R] M :=
  (maximalIdeal R).liftQ (LinearMap.toSpanSingleton R M x) (fun r hr => by
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
    exact hx r hr)

lemma liftS_one (x : M) (hx : x ∈ socle R M) : liftS x hx 1 = x := by
  change (LinearMap.toSpanSingleton R M x) 1 = x
  rw [LinearMap.toSpanSingleton_apply, one_smul]

lemma range_eval : LinearMap.range (evalMap R M) = socle R M := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩
    exact eval_mem_socle f
  · intro hx
    exact ⟨liftS x hx, liftS_one x hx⟩

lemma part1 : socle R M ≤ localCohomZero R M ∧
      Function.Injective (evalMap R M) ∧
      LinearMap.range (evalMap R M) = socle R M ∧
      (∀ f : IsLocalRing.ResidueField R →ₗ[R] M, evalMap R M f ∈ localCohomZero R M) ∧
      ((∀ x ∈ localCohomZero R M, ∃ f : IsLocalRing.ResidueField R →ₗ[R] M, evalMap R M f = x) ↔
        localCohomZero R M = socle R M) := by
  refine ⟨socle_le, evalMap_inj, range_eval, fun f => socle_le (eval_mem_socle f), ?_⟩
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) socle_le
    obtain ⟨f, hf⟩ := h x hx
    rw [← hf]
    exact eval_mem_socle f
  · intro h x hx
    rw [h] at hx
    exact ⟨liftS x hx, liftS_one x hx⟩

lemma end_eq (f : ResidueField R →ₗ[R] ResidueField R) (y : ResidueField R) :
    f y = y * f 1 := by
  obtain ⟨r, hr, hf⟩ := lin_eq f y
  rw [hf, hr, smul_one_mul]

noncomputable def endEquiv :
    (ResidueField R →ₗ[R] ResidueField R) ≃+* ResidueField R where
  toFun f := f 1
  invFun c := LinearMap.mulLeft R c
  left_inv f := LinearMap.ext fun y => by
    rw [LinearMap.mulLeft_apply, end_eq f y, mul_comm]
  right_inv c := by
    change c * 1 = c
    rw [mul_one]
  map_mul' f g := by
    change f (g 1) = f 1 * g 1
    rw [end_eq f (g 1), mul_comm]
  map_add' f g := rfl

lemma part1b : Nonempty ((IsLocalRing.ResidueField R →ₗ[R] IsLocalRing.ResidueField R) ≃+*
        IsLocalRing.ResidueField R) ∧
      Function.Bijective (evalMap R (IsLocalRing.ResidueField R)) := by
  refine ⟨⟨endEquiv⟩, evalMap_inj, fun c => ⟨LinearMap.mulLeft R c, ?_⟩⟩
  change c * 1 = c
  rw [mul_one]

end General

section Koszul

variable {R : Type} [CommRing R] {d : ℕ} {M : Type} [AddCommGroup M] [Module R M]

noncomputable def G {q : ℕ} (g : KoszulCochain d M q) (S : Finset (Fin d)) : M :=
  if h : S.card = q then g ⟨S, h⟩ else 0

lemma G_eq {q : ℕ} (g : KoszulCochain d M q) (S : Finset (Fin d)) (h : S.card = q) :
    G g S = g ⟨S, h⟩ := dif_pos h

lemma codiff_apply (x : Fin d → R) (q : ℕ) (g : KoszulCochain d M q)
    (I : { I : Finset (Fin d) // I.card = q + 1 }) :
    koszulCodiff x M q g I = ∑ i ∈ I.1, koszulSign i I.1 • (x i • G g (I.1.erase i)) := by
  rw [← Finset.sum_attach I.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (I.1.erase i.1).card = q := by
    rw [Finset.card_erase_of_mem i.2, I.2]; simp
  rw [G_eq g _ hc]

lemma sign_core (J : Finset (Fin d)) (i j : Fin d) (hj : j ∈ J) (hji : j < i) :
    koszulSign i J * koszulSign j (J.erase i) + koszulSign j J * koszulSign i (J.erase j) = 0 := by
  have h1 : koszulSign j (J.erase i) = koszulSign j J := by
    unfold koszulSign
    rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp only [Finset.mem_filter, not_and, not_lt]
    intro _
    exact hji.le
  have h2 : koszulSign i (J.erase j) = - koszulSign i J := by
    unfold koszulSign
    have hm : j ∈ J.filter (· < i) := Finset.mem_filter.2 ⟨hj, hji⟩
    rw [Finset.filter_erase, Finset.card_erase_of_mem hm]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.2 ⟨j, hm⟩).ne'
    rw [hn, Nat.succ_sub_one, pow_succ]
    ring
  rw [h1, h2]
  ring

lemma sign_pair (J : Finset (Fin d)) (i j : Fin d) (hi : i ∈ J) (hj : j ∈ J) (hne : i ≠ j) :
    koszulSign i J * koszulSign j (J.erase i) + koszulSign j J * koszulSign i (J.erase j) = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [add_comm]
    exact sign_core J j i hi h
  · exact sign_core J i j hj h

theorem dd (x : Fin d → R) (p : ℕ) (f : KoszulCochain d M p) :
    koszulCodiff x M (p + 1) (koszulCodiff x M p f) = 0 := by
  funext J
  show koszulCodiff x M (p + 1) (koszulCodiff x M p f) J = (0 : M)
  rw [codiff_apply]
  have step : ∀ i ∈ J.1, koszulSign i J.1 • (x i • G (koszulCodiff x M p f) (J.1.erase i)) =
      ∑ j ∈ J.1.erase i, (koszulSign i J.1 * koszulSign j (J.1.erase i)) •
        (x i • x j • G f ((J.1.erase i).erase j)) := by
    intro i hi
    have hc : (J.1.erase i).card = p + 1 := by
      rw [Finset.card_erase_of_mem hi, J.2]; simp
    rw [G_eq _ _ hc, codiff_apply, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul, smul_comm (x i) (koszulSign j (J.1.erase i))]
  rw [Finset.sum_congr rfl step, Finset.sum_sigma']
  refine Finset.sum_involution (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ ha
    rw [Finset.mem_sigma] at ha
    obtain ⟨hi, hj⟩ := ha
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    have hj' : j ∈ J.1 := Finset.mem_of_mem_erase hj
    dsimp only
    rw [Finset.erase_right_comm (s := J.1) (a := j) (b := i), smul_comm (x j) (x i), ← add_smul,
      sign_pair J.1 i j hi hj' hne.symm, zero_smul]
  · rintro ⟨i, j⟩ ha _ h
    rw [Finset.mem_sigma] at ha
    have hne : j ≠ i := Finset.ne_of_mem_erase ha.2
    exact hne (congrArg Sigma.fst h)
  · rintro ⟨i, j⟩ ha
    rw [Finset.mem_sigma] at ha ⊢
    obtain ⟨hi, hj⟩ := ha
    exact ⟨Finset.mem_of_mem_erase hj, Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hj).symm, hi⟩⟩
  · rintro ⟨i, j⟩ _
    rfl

end Koszul

section KoszulLocal

variable {R : Type} [CommRing R] [IsLocalRing R] {d : ℕ}

lemma smul_res_zero {r : R} (hr : r ∈ maximalIdeal R) (y : ResidueField R) : r • y = 0 := by
  rw [← one_mul y, ← smul_mul_assoc, smul_one_res_zero hr, zero_mul]

lemma part2b (x : Fin d → R) (hx : ∀ i : Fin d, x i ∈ IsLocalRing.maximalIdeal R) :
      (∀ (p : ℕ) (f : KoszulCochain d (IsLocalRing.ResidueField R) p),
        koszulCodiff x (IsLocalRing.ResidueField R) p f = 0) ∧
      (∀ p : ℕ,
        Module.finrank (IsLocalRing.ResidueField R)
          (KoszulCochain d (IsLocalRing.ResidueField R) p) = Nat.choose d p) ∧
      ∑ p ∈ Finset.range (d + 1),
        Module.finrank (IsLocalRing.ResidueField R)
          (KoszulCochain d (IsLocalRing.ResidueField R) p) = 2 ^ d := by
  have hfr : ∀ p : ℕ, Module.finrank (IsLocalRing.ResidueField R)
          (KoszulCochain d (IsLocalRing.ResidueField R) p) = Nat.choose d p := by
    intro p
    show Module.finrank _ ({ I : Finset (Fin d) // I.card = p } → ResidueField R) = _
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset_len, Fintype.card_fin]
  refine ⟨fun p f => ?_, hfr, ?_⟩
  · funext I
    show koszulCodiff x (ResidueField R) p f I = (0 : ResidueField R)
    rw [codiff_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_res_zero (hx i), smul_zero]
  · simp only [hfr]
    exact Nat.sum_range_choose d

variable {M : Type} [AddCommGroup M] [Module R M]

lemma part2c (x : Fin d → R) (hm : IsLocalRing.maximalIdeal R = Ideal.span (Set.range x)) :
    LinearMap.ker (koszulCodiff x M 0) =
        Submodule.comap (LinearMap.proj (R := R) (φ := fun _ : { I : Finset (Fin d) // I.card = 0 } => M)
          ⟨∅, Finset.card_empty⟩) (socle R M) := by
  ext f
  rw [LinearMap.mem_ker]
  show koszulCodiff x M 0 f = 0 ↔ f ⟨∅, Finset.card_empty⟩ ∈ socle R M
  constructor
  · intro hf r hr
    rw [hm] at hr
    have hle : Ideal.span (Set.range x) ≤
        LinearMap.ker (LinearMap.toSpanSingleton R M (f ⟨∅, Finset.card_empty⟩)) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have h := congrFun hf ⟨{i}, Finset.card_singleton i⟩
      have h1 : koszulSign i ({i} : Finset (Fin d)) = 1 := by
        show (-1 : ℤ) ^ (({i} : Finset (Fin d)).filter (· < i)).card = 1
        rw [Finset.filter_singleton, if_neg (lt_irrefl i), Finset.card_empty, pow_zero]
      rw [codiff_apply, Finset.sum_singleton, Finset.erase_singleton, h1, one_smul,
        G_eq f ∅ Finset.card_empty] at h
      change x i • f ⟨∅, Finset.card_empty⟩ = 0 at h
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      exact h
    have := LinearMap.mem_ker.1 (hle hr)
    rw [LinearMap.toSpanSingleton_apply] at this
    exact this
  · intro hf
    funext I
    show koszulCodiff x M 0 f I = (0 : M)
    rw [codiff_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have he : I.1.erase i = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hi, I.2]
    have hxi : x i ∈ maximalIdeal R := by
      rw [hm]
      exact Ideal.subset_span ⟨i, rfl⟩
    rw [he, G_eq f ∅ Finset.card_empty, hf (x i) hxi, smul_zero]

end KoszulLocal

noncomputable def swapEquiv (R ι J : Type) [CommRing R] [DecidableEq ι] [Fintype J] [DecidableEq J]
    (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    (Π₀ i, (J → M i)) ≃ₗ[R] (J → Π₀ i, M i) where
  toFun F I := F.mapRange (fun i v => v I) (fun i => rfl)
  invFun G := ∑ I, (G I).mapRange (fun i m => (Pi.single I m : J → M i)) (fun i => Pi.single_zero I)
  map_add' F G := by
    funext I
    ext i
    simp
  map_smul' c F := by
    funext I
    ext i
    simp
  left_inv F := by
    ext i I
    simp [Finset.sum_apply, Pi.single_apply]
  right_inv G := by
    funext I
    ext i
    simp [Finset.sum_apply, Pi.single_apply]

section Dual

variable (k : Type) [Field k]

lemma dext {a b : DualNum k} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a
  cases b
  cases h1
  cases h2
  rfl

lemma mem_max (a : DualNum k) : a ∈ maximalIdeal (DualNum k) ↔ a.re = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h
    by_contra hre
    apply h
    refine IsUnit.of_mul_eq_one (⟨a.re⁻¹, -(a.im * (a.re⁻¹ * a.re⁻¹))⟩ : DualNum k) ?_
    refine dext k (mul_inv_cancel₀ hre) ?_
    change a.re * -(a.im * (a.re⁻¹ * a.re⁻¹)) + a.im * a.re⁻¹ = 0
    calc a.re * -(a.im * (a.re⁻¹ * a.re⁻¹)) + a.im * a.re⁻¹
        = -(a.re * a.re⁻¹) * (a.im * a.re⁻¹) + a.im * a.re⁻¹ := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hre]; ring
  · intro h hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have := congrArg DualNum.re hb
    change a.re * b.re = 1 at this
    rw [h, zero_mul] at this
    exact zero_ne_one this

lemma mem_span_eps (a : DualNum k) :
    a ∈ Ideal.span {(⟨0, 1⟩ : DualNum k)} ↔ a.re = 0 := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨c, rfl⟩
    change c.re * 0 = 0
    rw [mul_zero]
  · intro h
    refine ⟨⟨a.im, 0⟩, dext k ?_ ?_⟩
    · change a.im * 0 = a.re
      rw [h, mul_zero]
    · change a.im * 1 + 0 * 0 = a.im
      ring

lemma max_eq : maximalIdeal (DualNum k) = Ideal.span {(⟨0, 1⟩ : DualNum k)} := by
  ext a
  rw [mem_max, mem_span_eps]

lemma eps_sq : (⟨0, 1⟩ : DualNum k) ^ 2 = 0 := by
  rw [pow_two]
  refine dext k ?_ ?_
  · change (0 : k) * 0 = 0
    rw [mul_zero]
  · change (0 : k) * 1 + 1 * 0 = 0
    ring

lemma socle_eq : socle (DualNum k) (DualNum k) = Ideal.span {(⟨0, 1⟩ : DualNum k)} := by
  ext a
  rw [mem_span_eps]
  constructor
  · intro h
    have h2 := congrArg DualNum.im (h ⟨0, 1⟩ ((mem_max k _).2 rfl))
    change (0 : k) * a.im + 1 * a.re = 0 at h2
    simpa using h2
  · intro h r hr
    rw [mem_max] at hr
    refine dext k ?_ ?_
    · change r.re * a.re = 0
      rw [hr, zero_mul]
    · change r.re * a.im + r.im * a.re = 0
      rw [hr, h]
      ring

noncomputable def dEquiv : DualNum k ≃ₗ[k] k × k where
  toFun a := (a.re, a.im)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma finrank_D : Module.finrank k (DualNum k) = 2 := by
  rw [LinearEquiv.finrank_eq (dEquiv k), Module.finrank_prod, Module.finrank_self]

lemma eps_mem_socle (c : k) : (⟨0, c⟩ : DualNum k) ∈ socle (DualNum k) (DualNum k) := by
  rw [socle_eq, mem_span_eps]

noncomputable def resEquiv :
    (ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) ≃ₗ[k] k where
  toFun f := (f 1).im
  invFun c := liftS (⟨0, c⟩ : DualNum k) (eps_mem_socle k c)
  map_add' f g := rfl
  map_smul' c f := rfl
  left_inv f := by
    apply evalMap_inj
    change liftS (⟨0, (f 1).im⟩ : DualNum k) (eps_mem_socle k _) 1 = f 1
    rw [liftS_one]
    have h := eval_mem_socle f
    rw [socle_eq, mem_span_eps] at h
    exact dext k h.symm rfl
  right_inv c := by
    change (liftS (⟨0, c⟩ : DualNum k) (eps_mem_socle k c) 1).im = c
    rw [liftS_one]

lemma finrank_res : Module.finrank k (ResidueField (DualNum k)) = 1 := by
  have hinj : Function.Injective (Algebra.linearMap k (ResidueField (DualNum k))) :=
    (algebraMap k (ResidueField (DualNum k))).injective
  have hsurj : Function.Surjective (Algebra.linearMap k (ResidueField (DualNum k))) := by
    intro y
    obtain ⟨a, rfl⟩ := residue_surjective y
    refine ⟨a.re, ?_⟩
    rw [Algebra.linearMap_apply, IsScalarTower.algebraMap_apply k (DualNum k)
      (ResidueField (DualNum k)), ResidueField.algebraMap_eq, ← sub_eq_zero, ← map_sub,
      residue_eq_zero_iff, mem_max]
    change a.re - a.re = 0
    rw [sub_self]
  exact (LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩).finrank_eq.symm.trans (Module.finrank_self k)

lemma part4 :
      let ε : DualNum k := ⟨0, 1⟩
      ε ^ 2 = 0 ∧
      IsLocalRing.maximalIdeal (DualNum k) = Ideal.span {ε} ∧
      localCohomZero (DualNum k) (DualNum k) = ⊤ ∧
      socle (DualNum k) (DualNum k) = Ideal.span {ε} ∧
      Module.finrank k (DualNum k) = 2 ∧
      Module.finrank k (DualNum k →ₗ[DualNum k] DualNum k) = 2 ∧
      Module.finrank k (IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k) = 1 ∧
      ¬ (∀ x : DualNum k, ∃ f : IsLocalRing.ResidueField (DualNum k) →ₗ[DualNum k] DualNum k,
        evalMap (DualNum k) (DualNum k) f = x) ∧
      (let diff : ℕ → (DualNum k →ₗ[DualNum k] DualNum k) :=
        fun _ => LinearMap.mul (DualNum k) (DualNum k) ε
       (∀ i : ℕ, LinearMap.ker (diff (i + 1)) = LinearMap.range (diff i)) ∧
       Module.finrank k (IsLocalRing.ResidueField (DualNum k)) = 1) := by
  intro ε
  refine ⟨eps_sq k, max_eq k, ?_, socle_eq k, finrank_D k, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro a _
    refine ⟨2, fun r hr => ?_⟩
    rw [max_eq, Ideal.span_singleton_pow, eps_sq, Ideal.span_singleton_eq_bot.2 rfl,
      Ideal.mem_bot] at hr
    rw [hr, zero_smul]
  · rw [LinearEquiv.finrank_eq (LinearMap.ringLmapEquivSelf (DualNum k) k (DualNum k))]
    exact finrank_D k
  · rw [LinearEquiv.finrank_eq (resEquiv k), Module.finrank_self]
  · intro h
    obtain ⟨f, hf⟩ := h 1
    have hs := eval_mem_socle f
    rw [hf] at hs
    have h0 := congrArg DualNum.im (hs ε ((mem_max k _).2 rfl))
    change (0 : k) * 0 + 1 * 1 = 0 at h0
    simp at h0
  · intro diff
    refine ⟨fun i => ?_, finrank_res k⟩
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hy
      have h2 := congrArg DualNum.im hy
      change (0 : k) * y.im + 1 * y.re = 0 at h2
      refine ⟨⟨y.im, 0⟩, dext k ?_ ?_⟩
      · change (0 : k) * y.im = y.re
        simp at h2
        rw [h2, zero_mul]
      · change (0 : k) * 0 + 1 * y.im = y.im
        ring
    · rintro ⟨z, rfl⟩
      refine dext k ?_ ?_
      · change (0 : k) * ((0 : k) * z.re) = 0
        ring
      · change (0 : k) * ((0 : k) * z.im + 1 * z.re) + 1 * ((0 : k) * z.re) = 0
        ring

end Dual

end OMA.P_mo_403982

open OMA.P_mo_403982

theorem OMA.solution : type_of% @OMA.S_mo_403982.main := by
  refine ⟨fun R _ _ M _ _ => part1, fun R _ _ => part1b, fun d R _ _ x M _ _ p f => dd x p f,
    fun d R _ _ x hx => part2b x hx, fun d R _ _ x M _ _ hm => part2c x hm, ?_, ?_, ?_,
    fun k _ => part4 k⟩
  · intro d p R ι _ _ M _ _
    exact ⟨swapEquiv R ι _ M⟩
  · intro R _ _ hm M _ _
    have hsoc : socle R M = ⊤ := by
      rw [eq_top_iff]
      intro x _ r hr
      rw [hm, Ideal.mem_bot] at hr
      rw [hr, zero_smul]
    refine ⟨?_, evalMap_inj, ?_⟩
    · rw [eq_top_iff, ← hsoc]
      exact socle_le
    · intro x
      have hx : x ∈ socle R M := by rw [hsoc]; trivial
      exact ⟨liftS x hx, liftS_one x hx⟩
  · intro R _ _ _ h
    obtain ⟨f, hf⟩ := h 1
    have hs := eval_mem_socle f
    rw [hf] at hs
    rw [eq_bot_iff]
    intro r hr
    have := hs r hr
    rw [smul_eq_mul, mul_one] at this
    exact this
