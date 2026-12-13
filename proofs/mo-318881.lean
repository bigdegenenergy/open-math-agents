import OMAStatements.S_mo_318881
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open OMA.S_mo_318881

namespace OMA.P_mo_318881

lemma exists_proj_ker_bot_aux
    (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [Module.Finite K M] (I : Type) (ι : M →ₗ[A] (I → A))
    (hι : Function.Injective ι) :
    ∀ (n : ℕ) (W : Submodule K M), Module.finrank K W ≤ n →
      ∃ g : Fin n → (M →ₗ[A] A), ∀ s ∈ W, (∀ j, g j s = 0) → s = 0 := by
  intro n
  induction n with
  | zero =>
    intro W hW
    refine ⟨0, fun s hs _ => ?_⟩
    have h0 : Module.finrank K W = 0 := Nat.le_zero.mp hW
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [hbot] at hs
    exact hs
  | succ n ih =>
    intro W hW
    by_cases hbot : W = ⊥
    · refine ⟨0, fun s hs _ => ?_⟩
      rw [hbot] at hs
      exact hs
    · obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hιw : ι w ≠ 0 := fun h => hw0 (hι (h.trans (map_zero ι).symm))
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hιw
      let ψ : M →ₗ[A] A := (LinearMap.proj i).comp ι
      let W' : Submodule K M := W ⊓ LinearMap.ker (ψ.restrictScalars K)
      have hlt : W' < W := by
        refine lt_of_le_of_ne inf_le_left fun heq => ?_
        have hw' : w ∈ W' := heq ▸ hwW
        exact hi hw'.2
      have hfinlt : Module.finrank K W' < Module.finrank K W :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hW' : Module.finrank K W' ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le hfinlt hW)
      obtain ⟨g', hg'⟩ := ih W' hW'
      refine ⟨Fin.cons ψ g', fun s hs hgs => ?_⟩
      have hsψ : ψ s = 0 := hgs 0
      have hsW' : s ∈ W' := ⟨hs, hsψ⟩
      exact hg' s hsW' fun j => hgs j.succ

lemma part1
    (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [Module.Finite K M] (I : Type) (ι : M →ₗ[A] (I → A))
    (hι : Function.Injective ι) :
    (∀ S : Submodule A M,
      (∀ N : Submodule A M, N ≠ ⊥ → N ⊓ S ≠ ⊥) →
      ∃ f : M →ₗ[A] (Fin (Module.finrank K (S.restrictScalars K)) → A),
        Function.Injective f) ∧
    (∃ f : M →ₗ[A] (Fin (Module.finrank K M) → A), Function.Injective f) := by
  have hmain : ∀ S : Submodule A M,
      (∀ N : Submodule A M, N ≠ ⊥ → N ⊓ S ≠ ⊥) →
      ∃ f : M →ₗ[A] (Fin (Module.finrank K (S.restrictScalars K)) → A),
        Function.Injective f := by
    intro S hS
    obtain ⟨g, hg⟩ := exists_proj_ker_bot_aux K A M I ι hι
      (Module.finrank K (S.restrictScalars K)) (S.restrictScalars K) le_rfl
    refine ⟨LinearMap.pi g, ?_⟩
    rw [← LinearMap.ker_eq_bot]
    by_contra hker
    obtain ⟨s, hs, hs0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (hS (LinearMap.ker (LinearMap.pi g)) hker)
    have hgs : ∀ j, g j s = 0 := fun j => congr_fun hs.1 j
    exact hs0 (hg s hs.2 hgs)
  refine ⟨hmain, ?_⟩
  obtain ⟨f, hf⟩ := hmain ⊤ fun N hN => by simpa only [inf_top_eq] using hN
  have heq : Module.finrank K ((⊤ : Submodule A M).restrictScalars K) = Module.finrank K M := by
    rw [Submodule.restrictScalars_top, finrank_top]
  let e := LinearEquiv.funCongrLeft A A (Fin.castOrderIso heq).symm.toEquiv
  exact ⟨e.toLinearMap.comp f, fun x y h => hf (e.injective h)⟩

lemma part1_proj
    (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A]
    (P : Type) [AddCommGroup P] [Module A P] [Module K P] [IsScalarTower K A P]
    (I : Type) (p : (I → A) →ₗ[A] P) (s : P →ₗ[A] (I → A))
    (hp : p.comp s = LinearMap.id)
    (M : Submodule A P) [Module.Finite K (M.restrictScalars K)] :
    ∃ f : M →ₗ[A] (Fin (Module.finrank K (M.restrictScalars K)) → A),
      Function.Injective f := by
  have hs : Function.Injective s := by
    intro x y hxy
    have h1 := LinearMap.congr_fun hp x
    have h2 := LinearMap.congr_fun hp y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hxy]
  have hι : Function.Injective (s.comp M.subtype) := hs.comp Subtype.coe_injective
  let mK : Module K (↥M) := (M.restrictScalars K).module
  have hfin : @Module.Finite K (↥M) _ _ mK := inferInstanceAs (Module.Finite K (M.restrictScalars K))
  have ist : @IsScalarTower K A (↥M) Algebra.toSMul inferInstance mK.toSMul :=
    { smul_assoc := fun c a x => by
        apply Subtype.ext
        exact smul_assoc c a (x : P) }
  exact (@part1 K _ A _ _ (↥M) _ _ mK ist hfin I (s.comp M.subtype) hι).2

lemma part2
    (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
    [Module.Finite K M] (J : Set A) (n : ℕ) (f : M →ₗ[A] (Fin n → A))
    (hf : Function.Injective f) :
    let annM : Submodule K M :=
      { carrier := {x : M | ∀ a ∈ J, a • x = 0}
        add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
        zero_mem' := fun a _ => smul_zero a
        smul_mem' := fun c x hx a ha => by
          rw [← algebraMap_smul A c x, ← mul_smul, ← Algebra.commutes, mul_smul,
            hx a ha, smul_zero] }
    let annA : Submodule K A :=
      { carrier := {r : A | ∀ a ∈ J, a * r = 0}
        add_mem' := fun hx hy a ha => by rw [mul_add, hx a ha, hy a ha, add_zero]
        zero_mem' := fun a _ => mul_zero a
        smul_mem' := fun c r hr a ha => by
          rw [Algebra.smul_def, ← mul_assoc, ← Algebra.commutes, mul_assoc,
            hr a ha, mul_zero] }
    Module.finrank K annM ≤ n * Module.finrank K annA := by
  intro annM annA
  let g : annM →ₗ[K] (Fin n → annA) :=
    { toFun := fun x i => ⟨f x.1 i, fun a ha => by
        have hax : a • f x.1 = 0 := by
          rw [← map_smul, x.2 a ha, map_zero]
        exact congr_fun hax i⟩
      map_add' := fun x y => by
        ext i
        exact congr_fun (f.map_add x.1 y.1) i
      map_smul' := fun c x => by
        ext i
        have hsmul : f (c • x.1) = c • f x.1 := by
          rw [← algebraMap_smul A c x.1, map_smul, algebraMap_smul]
        exact congr_fun hsmul i }
  have hg : Function.Injective g := by
    intro x y hxy
    ext1
    apply hf
    ext i
    exact congr_arg Subtype.val (congr_fun hxy i)
  calc
    Module.finrank K annM ≤ Module.finrank K (Fin n → annA) :=
      LinearMap.finrank_le_finrank_of_injective hg
    _ = n * Module.finrank K annA := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin, smul_eq_mul]

section DualDual

def xA (K : Type) [Field K] : DualNumber (DualNumber K) :=
  TrivSqZeroExt.inl DualNumber.eps

def yA (K : Type) [Field K] : DualNumber (DualNumber K) :=
  DualNumber.eps

def xyA (K : Type) [Field K] : DualNumber (DualNumber K) :=
  TrivSqZeroExt.inr DualNumber.eps

lemma dual2_ext {K : Type} [Field K] {a b : DualNumber (DualNumber K)}
    (h0 : a.fst.fst = b.fst.fst) (h1 : a.fst.snd = b.fst.snd)
    (h2 : a.snd.fst = b.snd.fst) (h3 : a.snd.snd = b.snd.snd) : a = b := by
  ext <;> first | exact h0 | exact h1 | exact h2 | exact h3

lemma dual2_decomp {K : Type} [Field K] (r : DualNumber (DualNumber K)) :
    r = r.fst.fst • (1 : DualNumber (DualNumber K)) + r.fst.snd • xA K +
      r.snd.fst • yA K + r.snd.snd • xyA K := by
  apply dual2_ext <;>
    simp [xA, yA, xyA, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, smul_eq_mul]

lemma xA_mul_xA (K : Type) [Field K] : xA K * xA K = 0 := by
  apply dual2_ext <;> simp [xA]

lemma yA_mul_yA (K : Type) [Field K] : yA K * yA K = 0 := by
  apply dual2_ext <;> simp [yA]

lemma xA_mul_yA (K : Type) [Field K] : xA K * yA K = xyA K := by
  apply dual2_ext <;> simp [xA, yA, xyA]

lemma yA_mul_xA (K : Type) [Field K] : yA K * xA K = xyA K := by
  apply dual2_ext <;> simp [xA, yA, xyA]

lemma xA_mul_xyA (K : Type) [Field K] : xA K * xyA K = 0 := by
  apply dual2_ext <;> simp [xA, xyA]

lemma yA_mul_xyA (K : Type) [Field K] : yA K * xyA K = 0 := by
  apply dual2_ext <;> simp [yA, xyA]

lemma xA_mul_apply {K : Type} [Field K] (r : DualNumber (DualNumber K)) :
    (xA K * r).fst.fst = 0 ∧ (xA K * r).fst.snd = r.fst.fst ∧
      (xA K * r).snd.fst = 0 ∧ (xA K * r).snd.snd = r.snd.fst := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [xA]

lemma yA_mul_apply {K : Type} [Field K] (r : DualNumber (DualNumber K)) :
    (yA K * r).fst.fst = 0 ∧ (yA K * r).fst.snd = 0 ∧
      (yA K * r).snd.fst = r.fst.fst ∧ (yA K * r).snd.snd = r.fst.snd := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [yA]

lemma dual2_finrank_and_finite (K : Type) [Field K] :
    Module.finrank K (DualNumber (DualNumber K)) = 4 ∧
      Module.Finite K (DualNumber (DualNumber K)) := by
  let e : DualNumber (DualNumber K) ≃ₗ[K] (Fin 4 → K) :=
    { toFun := fun r i => match i with
        | ⟨0, _⟩ => r.fst.fst
        | ⟨1, _⟩ => r.fst.snd
        | ⟨2, _⟩ => r.snd.fst
        | ⟨3, _⟩ => r.snd.snd
      invFun := fun v => v 0 • 1 + v 1 • xA K + v 2 • yA K + v 3 • xyA K
      map_add' := fun r s => by
        ext i
        rcases i with ⟨_ | _ | _ | _ | k, hk⟩
        · simp [TrivSqZeroExt.fst_add]
        · simp [TrivSqZeroExt.fst_add]
        · simp [TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add]
        · simp [TrivSqZeroExt.snd_add]
        · omega
      map_smul' := fun c r => by
        ext i
        rcases i with ⟨_ | _ | _ | _ | k, hk⟩
        · simp [TrivSqZeroExt.fst_smul, smul_eq_mul]
        · simp [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, smul_eq_mul]
        · simp [TrivSqZeroExt.snd_smul, TrivSqZeroExt.fst_smul, smul_eq_mul]
        · simp [TrivSqZeroExt.snd_smul, smul_eq_mul]
        · omega
      left_inv := fun r => (dual2_decomp r).symm
      right_inv := fun v => by
        ext i
        rcases i with ⟨_ | _ | _ | _ | k, hk⟩
        · simp [xA, yA, xyA, TrivSqZeroExt.fst_smul, TrivSqZeroExt.fst_add, smul_eq_mul]
        · simp [xA, yA, xyA, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul,
            TrivSqZeroExt.fst_add, smul_eq_mul]
        · simp [xA, yA, xyA, TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul,
            TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add, smul_eq_mul]
        · simp [xA, yA, xyA, TrivSqZeroExt.snd_smul, TrivSqZeroExt.snd_add, smul_eq_mul]
        · omega }
  refine ⟨?_, Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective⟩
  rw [LinearEquiv.finrank_eq e, Module.finrank_fin_fun]

lemma dual2_finrank (K : Type) [Field K] :
    Module.finrank K (DualNumber (DualNumber K)) = 4 :=
  (dual2_finrank_and_finite K).1

lemma dual2_finite (K : Type) [Field K] :
    Module.Finite K (DualNumber (DualNumber K)) :=
  (dual2_finrank_and_finite K).2

def sVec (K : Type) [Field K] (m : ℕ) (i : Fin m) : Fin m → DualNumber (DualNumber K) :=
  fun k => if k = i then xyA K else 0

def vVec (K : Type) [Field K] (m : ℕ) (j : Fin (m + 1)) : Fin m → DualNumber (DualNumber K) :=
  fun k => if (k : ℕ) = (j : ℕ) then yA K else if (k : ℕ) + 1 = (j : ℕ) then xA K else 0

def bVec (K : Type) [Field K] (m : ℕ) :
    Fin (m + 1) ⊕ Fin m → (Fin m → DualNumber (DualNumber K)) :=
  Sum.elim (vVec K m) (sVec K m)

lemma xA_smul_vVec_castSucc (K : Type) [Field K] (m : ℕ) (i : Fin m) :
    xA K • vVec K m i.castSucc = sVec K m i := by
  funext k
  change xA K * vVec K m i.castSucc k = if k = i then xyA K else 0
  simp only [vVec, Fin.coe_castSucc]
  by_cases hki : k = i
  · subst hki
    simp [xA_mul_yA]
  · have hne : (k : ℕ) ≠ (i : ℕ) := fun h => hki (Fin.ext h)
    rw [if_neg hki, if_neg hne]
    split_ifs <;> simp [xA_mul_xA]

lemma xA_smul_vVec_last (K : Type) [Field K] (m : ℕ) :
    xA K • vVec K m (Fin.last m) = 0 := by
  funext k
  change xA K * vVec K m (Fin.last m) k = 0
  simp only [vVec, Fin.val_last]
  have hne : (k : ℕ) ≠ m := Nat.ne_of_lt k.isLt
  rw [if_neg hne]
  split_ifs <;> simp [xA_mul_xA]

lemma yA_smul_vVec_zero (K : Type) [Field K] (m : ℕ) :
    yA K • vVec K m 0 = 0 := by
  funext k
  change yA K * vVec K m 0 k = 0
  simp only [vVec, Fin.val_zero]
  by_cases hk0 : (k : ℕ) = 0
  · simp [hk0, yA_mul_yA]
  · have hne : (k : ℕ) + 1 ≠ 0 := Nat.succ_ne_zero _
    simp [hk0, hne]

lemma yA_smul_vVec_succ (K : Type) [Field K] (m : ℕ) (i : Fin m) :
    yA K • vVec K m i.succ = sVec K m i := by
  funext k
  change yA K * vVec K m i.succ k = if k = i then xyA K else 0
  simp only [vVec, Fin.val_succ]
  by_cases hki : k = i
  · subst hki
    have hne : (k : ℕ) ≠ (k : ℕ) + 1 := by omega
    rw [if_neg hne, if_pos rfl, if_pos rfl, yA_mul_xA]
  · have hne : (k : ℕ) + 1 ≠ (i : ℕ) + 1 := fun h => hki (Fin.ext (by omega))
    rw [if_neg hki, if_neg hne]
    split_ifs
    · exact yA_mul_yA K
    · exact mul_zero _

lemma xA_smul_sVec (K : Type) [Field K] (m : ℕ) (i : Fin m) :
    xA K • sVec K m i = 0 := by
  funext k
  change xA K * (if k = i then xyA K else 0) = 0
  split_ifs <;> simp [xA_mul_xyA]

lemma yA_smul_sVec (K : Type) [Field K] (m : ℕ) (i : Fin m) :
    yA K • sVec K m i = 0 := by
  funext k
  change yA K * (if k = i then xyA K else 0) = 0
  split_ifs <;> simp [yA_mul_xyA]

lemma bVec_linearIndependent (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m) :
    LinearIndependent K (bVec K m) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcoord : ∀ k : Fin m,
      g (Sum.inl k.succ) = 0 ∧ g (Sum.inl k.castSucc) = 0 ∧ g (Sum.inr k) = 0 := by
    intro k
    have hk0 : (∑ x, g x • bVec K m x) k = 0 := congr_fun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, Fintype.sum_sum_type, bVec, Sum.elim_inl,
      Sum.elim_inr] at hk0
    have h1 : (∑ j : Fin (m + 1), (g (Sum.inl j) • vVec K m j k)) +
        (∑ i : Fin m, (g (Sum.inr i) • sVec K m i k)) = 0 := hk0
    have hfst_snd : (∑ j : Fin (m + 1), (g (Sum.inl j) • vVec K m j k)).fst.snd +
        (∑ i : Fin m, (g (Sum.inr i) • sVec K m i k)).fst.snd = 0 := by
      have := congr_arg (fun z : DualNumber (DualNumber K) => z.fst.snd) h1
      simpa [TrivSqZeroExt.fst_add] using this
    have hsnd_fst : (∑ j : Fin (m + 1), (g (Sum.inl j) • vVec K m j k)).snd.fst +
        (∑ i : Fin m, (g (Sum.inr i) • sVec K m i k)).snd.fst = 0 := by
      have := congr_arg (fun z : DualNumber (DualNumber K) => z.snd.fst) h1
      simpa [TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_add] using this
    have hsnd_snd : (∑ j : Fin (m + 1), (g (Sum.inl j) • vVec K m j k)).snd.snd +
        (∑ i : Fin m, (g (Sum.inr i) • sVec K m i k)).snd.snd = 0 := by
      have := congr_arg (fun z : DualNumber (DualNumber K) => z.snd.snd) h1
      simpa [TrivSqZeroExt.snd_add] using this
    have hc1 : g (Sum.inl k.succ) = 0 := by
      have hs0 : (∑ i : Fin m, (g (Sum.inr i) • sVec K m i k)).fst.snd = 0 := by
        simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_smul,
          TrivSqZeroExt.snd_smul, sVec]
        apply Finset.sum_eq_zero
        intro i _
        split_ifs <;> simp [xyA]
      rw [hs0, add_zero] at hfst_snd
      have hv0 : (∑ j : Fin (m + 1), (g (Sum.inl j) • vVec K m j k)).fst.snd =
          g (Sum.inl k.succ) := by
        simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_smul,
          TrivSqZeroExt.snd_smul, vVec]
        rw [Finset.sum_eq_single k.succ]
        · simp [xA, smul_eq_mul]
        · intro j _ hj
          have hjval : (k : ℕ) + 1 ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
          split_ifs with h1'
          · simp [yA]
          · simp [xA, hjval]
        · intro hmem
          exact absurd (Finset.mem_univ k.succ) hmem
      rwa [hv0] at hfst_snd
    have hc2 : g (Sum.inl k.castSucc) = 0 := by
      have hs0 : (∑ i : Fin m, (g (Sum.inr i) • sVec K m i k)).snd.fst = 0 := by
        simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_smul,
          TrivSqZeroExt.fst_smul, sVec]
        apply Finset.sum_eq_zero
        intro i _
        split_ifs <;> simp [xyA]
      rw [hs0, add_zero] at hsnd_fst
      have hv0 : (∑ j : Fin (m + 1), (g (Sum.inl j) • vVec K m j k)).snd.fst =
          g (Sum.inl k.castSucc) := by
        simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.fst_sum, TrivSqZeroExt.snd_smul,
          TrivSqZeroExt.fst_smul, vVec]
        rw [Finset.sum_eq_single k.castSucc]
        · simp [yA, smul_eq_mul]
        · intro j _ hj
          have hjval : (k : ℕ) ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
          rw [if_neg hjval]
          split_ifs <;> simp [xA]
        · intro hmem
          exact absurd (Finset.mem_univ k.castSucc) hmem
      rwa [hv0] at hsnd_fst
    have hc3 : g (Sum.inr k) = 0 := by
      have hv0 : (∑ j : Fin (m + 1), (g (Sum.inl j) • vVec K m j k)).snd.snd = 0 := by
        simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul, vVec]
        apply Finset.sum_eq_zero
        intro j _
        split_ifs <;> simp [yA, xA]
      rw [hv0, zero_add] at hsnd_snd
      have hs0 : (∑ i : Fin m, (g (Sum.inr i) • sVec K m i k)).snd.snd = g (Sum.inr k) := by
        simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_smul, sVec]
        rw [Finset.sum_eq_single k]
        · simp [xyA, smul_eq_mul]
        · intro i _ hi
          have hki : k ≠ i := hi.symm
          simp [hki]
        · intro hmem
          exact absurd (Finset.mem_univ k) hmem
      rwa [hs0] at hsnd_snd
    exact ⟨hc1, hc2, hc3⟩
  intro x
  rcases x with j | i
  · by_cases hj : (j : ℕ) < m
    · have hjk : j = (⟨j, hj⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hjk]
      exact (hcoord ⟨j, hj⟩).2.1
    · have hjm : (j : ℕ) = m := by omega
      have hjk : j = (⟨m - 1, by omega⟩ : Fin m).succ := Fin.ext (by simp; omega)
      rw [hjk]
      exact (hcoord ⟨m - 1, by omega⟩).1
  · exact (hcoord i).2.2

lemma mod_diag_eq {K : Type} [Field K] (m : ℕ) (a : Fin (m + 1) → Fin (m + 1) → K)
    (hstep : ∀ i l : Fin m, a i.castSucc l.castSucc = a i.succ l.succ)
    (hlast : ∀ l : Fin m, a (Fin.last m) l.castSucc = 0)
    (hzero : ∀ l : Fin m, a 0 l.succ = 0) :
    (∀ j k : Fin (m + 1), j ≠ k → a j k = 0) ∧
      (∀ j : Fin (m + 1), a j j = a 0 0) := by
  have hshift : ∀ d j k : ℕ, (hj : j + d < m + 1) → (hk : k + d < m + 1) →
      a ⟨j, by omega⟩ ⟨k, by omega⟩ = a ⟨j + d, hj⟩ ⟨k + d, hk⟩ := by
    intro d
    induction d with
    | zero =>
      intro j k hj hk
      simp
    | succ d ih =>
      intro j k hj hk
      have hj' : j + d < m + 1 := by omega
      have hk' : k + d < m + 1 := by omega
      rw [ih j k hj' hk']
      let i0 : Fin m := ⟨j + d, by omega⟩
      let l0 : Fin m := ⟨k + d, by omega⟩
      exact hstep i0 l0
  refine ⟨?_, ?_⟩
  · intro j k hjk
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
    · let d := (j : ℕ)
      have hj : 0 + d < m + 1 := by simp [d]; omega
      have hk : ((k : ℕ) - (j : ℕ)) + d < m + 1 := by simp [d]; omega
      have heq := hshift d 0 ((k : ℕ) - (j : ℕ)) hj hk
      have h1 : (⟨0 + d, hj⟩ : Fin (m + 1)) = j := Fin.ext (by simp [d])
      have h2 : (⟨((k : ℕ) - (j : ℕ)) + d, hk⟩ : Fin (m + 1)) = k := Fin.ext (by simp [d]; omega)
      rw [h1, h2] at heq
      rw [← heq]
      let l0 : Fin m := ⟨(k : ℕ) - (j : ℕ) - 1, by omega⟩
      have hl0 : (⟨(k : ℕ) - (j : ℕ), by omega⟩ : Fin (m + 1)) = l0.succ :=
        Fin.ext (by simp [l0]; omega)
      rw [hl0]
      exact hzero l0
    · let d := m - (j : ℕ)
      have hj : (j : ℕ) + d < m + 1 := by simp [d]; omega
      have hk : (k : ℕ) + d < m + 1 := by simp [d]; omega
      have heq := hshift d (j : ℕ) (k : ℕ) hj hk
      rw [heq]
      have h1 : (⟨(j : ℕ) + d, hj⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [d]; omega)
      let l0 : Fin m := ⟨(k : ℕ) + d, by simp [d]; omega⟩
      have h2 : (⟨(k : ℕ) + d, hk⟩ : Fin (m + 1)) = l0.castSucc := Fin.ext rfl
      rw [h1, h2]
      exact hlast l0
  · intro j
    have hj : 0 + (j : ℕ) < m + 1 := by omega
    have heq := hshift (j : ℕ) 0 0 hj hj
    have h1 : (⟨0 + (j : ℕ), hj⟩ : Fin (m + 1)) = j := Fin.ext (by simp)
    rw [h1] at heq
    exact heq.symm

def dual2SubmodK (K : Type) [Field K] (m : ℕ) :
    Submodule K (Fin m → DualNumber (DualNumber K)) :=
  Submodule.span K (Set.range (bVec K m))

lemma dual2SubmodK_xA_mem (K : Type) [Field K] (m : ℕ) {w : Fin m → DualNumber (DualNumber K)}
    (hw : w ∈ dual2SubmodK K m) : xA K • w ∈ dual2SubmodK K m := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨idx, rfl⟩ := hz
    rcases idx with j | i
    · by_cases hj : (j : ℕ) < m
      · have hjk : j = (⟨j, hj⟩ : Fin m).castSucc := Fin.ext rfl
        rw [bVec, Sum.elim_inl, hjk, xA_smul_vVec_castSucc]
        exact Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩
      · have hjm : j = Fin.last m := Fin.ext (by simp; omega)
        rw [bVec, Sum.elim_inl, hjm, xA_smul_vVec_last]
        exact (dual2SubmodK K m).zero_mem
    · rw [bVec, Sum.elim_inr, xA_smul_sVec]
      exact (dual2SubmodK K m).zero_mem
  | zero =>
    rw [smul_zero]
    exact (dual2SubmodK K m).zero_mem
  | add _ _ _ _ hx hy =>
    rw [smul_add]
    exact (dual2SubmodK K m).add_mem hx hy
  | smul c _ _ hx =>
    rw [smul_comm]
    exact (dual2SubmodK K m).smul_mem c hx

lemma dual2SubmodK_yA_mem (K : Type) [Field K] (m : ℕ) {w : Fin m → DualNumber (DualNumber K)}
    (hw : w ∈ dual2SubmodK K m) : yA K • w ∈ dual2SubmodK K m := by
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨idx, rfl⟩ := hz
    rcases idx with j | i
    · by_cases hj0 : (j : ℕ) = 0
      · have hjz : j = 0 := Fin.ext hj0
        rw [bVec, Sum.elim_inl, hjz, yA_smul_vVec_zero]
        exact (dual2SubmodK K m).zero_mem
      · have hjpos : j = (⟨(j : ℕ) - 1, by omega⟩ : Fin m).succ :=
          Fin.ext (by simp; omega)
        rw [bVec, Sum.elim_inl, hjpos, yA_smul_vVec_succ]
        exact Submodule.subset_span ⟨Sum.inr ⟨(j : ℕ) - 1, by omega⟩, rfl⟩
    · rw [bVec, Sum.elim_inr, yA_smul_sVec]
      exact (dual2SubmodK K m).zero_mem
  | zero =>
    rw [smul_zero]
    exact (dual2SubmodK K m).zero_mem
  | add _ _ _ _ hx hy =>
    rw [smul_add]
    exact (dual2SubmodK K m).add_mem hx hy
  | smul c _ _ hx =>
    rw [smul_comm]
    exact (dual2SubmodK K m).smul_mem c hx

lemma dual2_smul_mul {K : Type} [Field K] (c : K) (a b : DualNumber (DualNumber K)) :
    (c • a) * b = c • (a * b) := by
  apply dual2_ext <;>
    simp [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, smul_eq_mul] <;> ring

lemma dual2_mul_smul {K : Type} [Field K] (c : K) (a b : DualNumber (DualNumber K)) :
    a * (c • b) = c • (a * b) := by
  apply dual2_ext <;>
    simp [TrivSqZeroExt.fst_smul, TrivSqZeroExt.snd_smul, smul_eq_mul] <;> ring

lemma pi_dual2_smul_assoc (K : Type) [Field K] (m : ℕ)
    (c : K) (a : DualNumber (DualNumber K)) (w : Fin m → DualNumber (DualNumber K)) :
    (c • a) • w = c • (a • w) := by
  funext i
  exact dual2_smul_mul c a (w i)

def dual2SubmodA (K : Type) [Field K] (m : ℕ) :
    Submodule (DualNumber (DualNumber K)) (Fin m → DualNumber (DualNumber K)) where
  carrier := dual2SubmodK K m
  add_mem' := (dual2SubmodK K m).add_mem'
  zero_mem' := (dual2SubmodK K m).zero_mem'
  smul_mem' := fun r w hw => by
    have hr := dual2_decomp r
    have hxy : xyA K • w = xA K • (yA K • w) := by
      rw [← mul_smul, xA_mul_yA]
    have hrw : r • w = r.fst.fst • w + r.fst.snd • (xA K • w) +
        r.snd.fst • (yA K • w) + r.snd.snd • (xA K • (yA K • w)) := by
      conv_lhs => rw [hr]
      simp only [add_smul, pi_dual2_smul_assoc, one_smul, hxy]
    rw [hrw]
    refine (dual2SubmodK K m).add_mem ((dual2SubmodK K m).add_mem ((dual2SubmodK K m).add_mem ?_ ?_) ?_) ?_
    · exact (dual2SubmodK K m).smul_mem _ hw
    · exact (dual2SubmodK K m).smul_mem _ (dual2SubmodK_xA_mem K m hw)
    · exact (dual2SubmodK K m).smul_mem _ (dual2SubmodK_yA_mem K m hw)
    · exact (dual2SubmodK K m).smul_mem _ (dual2SubmodK_xA_mem K m (dual2SubmodK_yA_mem K m hw))

set_option maxHeartbeats 400000 in
lemma dual2Submod_indecomp (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m)
    (e : dual2SubmodA K m →ₗ[DualNumber (DualNumber K)] dual2SubmodA K m)
    (he : e.comp e = e) :
    e = 0 ∨ e = LinearMap.id := by
  let A := DualNumber (DualNumber K)
  let S_K := dual2SubmodK K m
  let M := dual2SubmodA K m
  have hli := bVec_linearIndependent K m hm
  let B : Module.Basis (Fin (m + 1) ⊕ Fin m) K S_K := Module.Basis.span hli
  let vS : Fin (m + 1) → S_K := fun j => ⟨vVec K m j, Submodule.subset_span ⟨Sum.inl j, rfl⟩⟩
  let sS : Fin m → S_K := fun i => ⟨sVec K m i, Submodule.subset_span ⟨Sum.inr i, rfl⟩⟩
  have hvS_eq : ∀ j, B (Sum.inl j) = vS j := fun j => by
    apply Subtype.ext
    exact Module.Basis.coe_span_apply hli (Sum.inl j)
  have hsS_eq : ∀ i, B (Sum.inr i) = sS i := fun i => by
    apply Subtype.ext
    exact Module.Basis.coe_span_apply hli (Sum.inr i)
  let mulX : S_K →ₗ[K] S_K :=
    { toFun := fun w => ⟨xA K • w.1, dual2SubmodK_xA_mem K m w.2⟩
      map_add' := fun u v => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c w => Subtype.ext (by
        funext k
        exact dual2_mul_smul c (xA K) (w.1 k)) }
  let mulY : S_K →ₗ[K] S_K :=
    { toFun := fun w => ⟨yA K • w.1, dual2SubmodK_yA_mem K m w.2⟩
      map_add' := fun u v => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c w => Subtype.ext (by
        funext k
        exact dual2_mul_smul c (yA K) (w.1 k)) }
  let eK : S_K →ₗ[K] S_K :=
    { toFun := fun w => ⟨(e ⟨w.1, w.2⟩).1, (e ⟨w.1, w.2⟩).2⟩
      map_add' := fun u v => Subtype.ext (congr_arg Subtype.val (e.map_add ⟨u.1, u.2⟩ ⟨v.1, v.2⟩))
      map_smul' := fun c w => Subtype.ext (by
        have hcw : (⟨c • w.1, S_K.smul_mem c w.2⟩ : M) = (c • (1 : A)) • (⟨w.1, w.2⟩ : M) := by
          apply Subtype.ext
          funext k
          change c • w.1 k = (c • (1 : A)) * w.1 k
          rw [dual2_smul_mul, one_mul]
        have he1 := congr_arg Subtype.val (e.map_smul (c • (1 : A)) ⟨w.1, w.2⟩)
        change (e ⟨c • w.1, S_K.smul_mem c w.2⟩).1 = c • (e ⟨w.1, w.2⟩).1
        rw [hcw, e.map_smul]
        funext k
        change (c • (1 : A)) * (e ⟨w.1, w.2⟩).1 k = c • (e ⟨w.1, w.2⟩).1 k
        rw [dual2_smul_mul, one_mul]) }
  have heK_mulX : ∀ w : S_K, eK (mulX w) = mulX (eK w) := fun w => by
    apply Subtype.ext
    exact congr_arg Subtype.val (e.map_smul (xA K) ⟨w.1, w.2⟩)
  have heK_mulY : ∀ w : S_K, eK (mulY w) = mulY (eK w) := fun w => by
    apply Subtype.ext
    exact congr_arg Subtype.val (e.map_smul (yA K) ⟨w.1, w.2⟩)
  have hx_sS : ∀ i : Fin m, mulX (vS i.castSucc) = sS i := fun i =>
    Subtype.ext (xA_smul_vVec_castSucc K m i)
  have hx_last : mulX (vS (Fin.last m)) = 0 := Subtype.ext (xA_smul_vVec_last K m)
  have hy_zero : mulY (vS 0) = 0 := Subtype.ext (yA_smul_vVec_zero K m)
  have hy_sS : ∀ i : Fin m, mulY (vS i.succ) = sS i := fun i =>
    Subtype.ext (yA_smul_vVec_succ K m i)
  have hx_s : ∀ i : Fin m, mulX (sS i) = 0 := fun i => Subtype.ext (xA_smul_sVec K m i)
  have hy_s : ∀ i : Fin m, mulY (sS i) = 0 := fun i => Subtype.ext (yA_smul_sVec K m i)
  have hx_decomp : ∀ w : S_K,
      mulX w = ∑ i : Fin m, B.repr w (Sum.inl i.castSucc) • sS i := by
    intro w
    have hw : w = ∑ idx, B.repr w idx • B idx := (B.sum_repr w).symm
    conv_lhs => rw [hw, map_sum]
    rw [Fintype.sum_sum_type]
    have hsum_s : (∑ i : Fin m, mulX (B.repr w (Sum.inr i) • B (Sum.inr i))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, hsS_eq, hx_s, smul_zero]
    rw [hsum_s, add_zero, Fin.sum_univ_castSucc]
    have hterm_last : mulX (B.repr w (Sum.inl (Fin.last m)) • B (Sum.inl (Fin.last m))) = 0 := by
      rw [map_smul, hvS_eq, hx_last, smul_zero]
    rw [hterm_last, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hvS_eq, hx_sS]
  have hy_decomp : ∀ w : S_K,
      mulY w = ∑ i : Fin m, B.repr w (Sum.inl i.succ) • sS i := by
    intro w
    have hw : w = ∑ idx, B.repr w idx • B idx := (B.sum_repr w).symm
    conv_lhs => rw [hw, map_sum]
    rw [Fintype.sum_sum_type]
    have hsum_s : (∑ i : Fin m, mulY (B.repr w (Sum.inr i) • B (Sum.inr i))) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [map_smul, hsS_eq, hy_s, smul_zero]
    rw [hsum_s, add_zero, Fin.sum_univ_succ]
    have hterm_zero : mulY (B.repr w (Sum.inl 0) • B (Sum.inl 0)) = 0 := by
      rw [map_smul, hvS_eq, hy_zero, smul_zero]
    rw [hterm_zero, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hvS_eq, hy_sS]
  have hrepr_sS : ∀ (c : Fin m → K) (idx : Fin (m + 1) ⊕ Fin m),
      B.repr (∑ i : Fin m, c i • sS i) idx = match idx with
        | Sum.inl _ => 0
        | Sum.inr i => c i := by
    intro c idx
    have hterm : ∀ i : Fin m, B.repr (c i • sS i) idx = if idx = Sum.inr i then c i else 0 := by
      intro i
      rw [← hsS_eq, LinearEquiv.map_smul, B.repr_self, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      by_cases h : idx = Sum.inr i <;> simp [h, eq_comm]
    rw [map_sum, Finsupp.coe_finset_sum, Finset.sum_apply]
    simp_rw [hterm]
    rcases idx with k | l
    · apply Finset.sum_eq_zero
      intro i _
      simp
    · rw [Finset.sum_eq_single l]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro hmem
        exact absurd (Finset.mem_univ l) hmem
  let a : Fin (m + 1) → Fin (m + 1) → K := fun j k => B.repr (eK (vS j)) (Sum.inl k)
  have hstep : ∀ i l : Fin m, a i.castSucc l.castSucc = a i.succ l.succ := by
    intro i l
    have h1 : eK (sS i) = mulX (eK (vS i.castSucc)) := by
      rw [← hx_sS i, heK_mulX]
    have h2 : eK (sS i) = mulY (eK (vS i.succ)) := by
      rw [← hy_sS i, heK_mulY]
    have h12 : mulX (eK (vS i.castSucc)) = mulY (eK (vS i.succ)) := h1.symm.trans h2
    rw [hx_decomp, hy_decomp] at h12
    have := congr_arg (fun z : S_K => B.repr z (Sum.inr l)) h12
    simpa only [hrepr_sS] using this
  have hlast : ∀ l : Fin m, a (Fin.last m) l.castSucc = 0 := by
    intro l
    have h0 : mulX (eK (vS (Fin.last m))) = 0 := by
      rw [← heK_mulX, hx_last, map_zero]
    rw [hx_decomp] at h0
    have := congr_arg (fun z : S_K => B.repr z (Sum.inr l)) h0
    simpa only [hrepr_sS, map_zero, Finsupp.coe_zero, Pi.zero_apply] using this
  have hzero : ∀ l : Fin m, a 0 l.succ = 0 := by
    intro l
    have h0 : mulY (eK (vS 0)) = 0 := by
      rw [← heK_mulY, hy_zero, map_zero]
    rw [hy_decomp] at h0
    have := congr_arg (fun z : S_K => B.repr z (Sum.inr l)) h0
    simpa only [hrepr_sS, map_zero, Finsupp.coe_zero, Pi.zero_apply] using this
  obtain ⟨hoff, hdiag⟩ := mod_diag_eq m a hstep hlast hzero
  let lam : K := a 0 0
  have he_s : ∀ i : Fin m, eK (sS i) = lam • sS i := by
    intro i
    have h1 : eK (sS i) = mulX (eK (vS i.castSucc)) := by
      rw [← hx_sS i, heK_mulX]
    rw [h1, hx_decomp]
    rw [Finset.sum_eq_single i]
    · have hii : B.repr (eK (vS i.castSucc)) (Sum.inl i.castSucc) = lam := hdiag i.castSucc
      rw [hii]
    · intro l _ hli
      have hne : i.castSucc ≠ l.castSucc := fun h => hli (Fin.ext (congr_arg Fin.val h).symm)
      have hil : B.repr (eK (vS i.castSucc)) (Sum.inl l.castSucc) = 0 :=
        hoff i.castSucc l.castSucc hne
      rw [hil, zero_smul]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  let t : S_K →ₗ[K] S_K := eK - lam • LinearMap.id
  have ht_s : ∀ i : Fin m, t (sS i) = 0 := by
    intro i
    simp [t, he_s i, sub_self]
  have ht_v_repr : ∀ j k : Fin (m + 1), B.repr (t (vS j)) (Sum.inl k) = 0 := by
    intro j k
    have hv1 : B.repr (eK (vS j)) (Sum.inl k) = a j k := rfl
    have hv2 : B.repr (vS j) (Sum.inl k) = if j = k then 1 else 0 := by
      rw [← hvS_eq, Module.Basis.repr_self, Finsupp.single_apply]
      simp [eq_comm]
    simp only [t, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
      map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hv1, hv2]
    split_ifs with hjk
    · subst hjk
      rw [hdiag j, mul_one, sub_self]
    · rw [hoff j k hjk, mul_zero, sub_zero]
  have ht_mem_s : ∀ w : S_K, t w = ∑ i : Fin m, B.repr (t w) (Sum.inr i) • sS i := by
    intro w
    have hw_t : t w = ∑ idx, B.repr (t w) idx • B idx := (B.sum_repr (t w)).symm
    conv_lhs => rw [hw_t]
    rw [Fintype.sum_sum_type]
    have hsum_v : (∑ k : Fin (m + 1), B.repr (t w) (Sum.inl k) • B (Sum.inl k)) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hwk : B.repr (t w) (Sum.inl k) = 0 := by
        have hw : w = ∑ idx, B.repr w idx • B idx := (B.sum_repr w).symm
        conv_lhs => rw [hw]
        rw [map_sum, map_sum, Fintype.sum_sum_type]
        simp only [map_smul, Finsupp.coe_add, Finsupp.coe_finset_sum, Finsupp.coe_smul,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : (∑ j : Fin (m + 1), B.repr w (Sum.inl j) * B.repr (t (B (Sum.inl j))) (Sum.inl k)) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [hvS_eq, ht_v_repr j k, mul_zero]
        have h2 : (∑ i : Fin m, B.repr w (Sum.inr i) * B.repr (t (B (Sum.inr i))) (Sum.inl k)) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          rw [hsS_eq, ht_s i, map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
        rw [h1, h2, add_zero]
      rw [hwk, zero_smul]
    rw [hsum_v, zero_add]
    apply Finset.sum_congr rfl
    intro i _
    rw [hsS_eq]
  have htt : ∀ w : S_K, t (t w) = 0 := by
    intro w
    rw [ht_mem_s w, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul, ht_s i, smul_zero]
  have he_id_t : ∀ w : S_K, eK w = lam • w + t w := fun w => by
    simp [t, add_sub_cancel]
  have heK_idem : ∀ w : S_K, eK (eK w) = eK w := fun w =>
    Subtype.ext (congr_arg Subtype.val (LinearMap.congr_fun he ⟨w.1, w.2⟩))
  have hee : ∀ w : S_K, (lam * lam - lam) • w + (lam + lam - 1) • t w = 0 := by
    intro w
    have h1 : eK (eK w) = eK w := heK_idem w
    have h2 : eK (eK w) = (lam * lam) • w + (lam + lam) • t w := by
      rw [he_id_t w, map_add, map_smul, he_id_t w, he_id_t (t w), htt w, add_zero,
        smul_add, smul_smul, add_assoc, ← add_smul]
    rw [h2, he_id_t w] at h1
    have hsub : ∀ (r s : K) (z : S_K), (r - s) • z = r • z - s • z := fun r s z =>
      eq_sub_of_add_eq (by rw [← add_smul, sub_add_cancel])
    rw [hsub, hsub, one_smul]
    calc
      (lam * lam) • w - lam • w + ((lam + lam) • t w - t w)
          = ((lam * lam) • w + (lam + lam) • t w) - (lam • w + t w) := by abel
      _ = 0 := sub_eq_zero.mpr h1
  let i0 : Fin m := ⟨0, hm⟩
  have hlam : lam = 0 ∨ lam = 1 := by
    have hs0 := hee (sS i0)
    rw [ht_s i0, smul_zero, add_zero] at hs0
    have hsnz : sS i0 ≠ 0 := by
      intro h
      have hc := congr_arg (fun z : S_K => B.repr z (Sum.inr i0)) h
      rw [← hsS_eq, Module.Basis.repr_self, map_zero] at hc
      have h10 : (1 : K) = 0 := by simpa [Finsupp.single_apply] using hc
      exact one_ne_zero h10
    have hsq : lam * lam - lam = 0 := by
      by_contra hne
      have : sS i0 = 0 := by
        calc
          sS i0 = (lam * lam - lam)⁻¹ • ((lam * lam - lam) • sS i0) := by
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = 0 := by rw [hs0, smul_zero]
      exact hsnz this
    have hfac : lam * (lam - 1) = 0 := by
      rw [mul_sub, mul_one, hsq]
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hlam with hlam0 | hlam1
  · left
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have hw := hee ⟨w.1, w.2⟩
    rw [hlam0, mul_zero, sub_self, zero_smul, zero_add] at hw
    have htw : t ⟨w.1, w.2⟩ = 0 := by simpa [neg_one_smul] using hw
    have hew := he_id_t ⟨w.1, w.2⟩
    rw [hlam0, zero_smul, htw, zero_add] at hew
    exact congr_arg Subtype.val hew
  · right
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    have hw := hee ⟨w.1, w.2⟩
    have hw0 : lam * lam - lam = 0 := by rw [hlam1, mul_one, sub_self]
    have hw1 : lam + lam - 1 = 1 := by rw [hlam1]; exact add_sub_cancel_right (1 : K) 1
    rw [hw0, hw1, zero_smul, zero_add, one_smul] at hw
    calc
      (e w).1 = (eK ⟨w.1, w.2⟩).1 := rfl
      _ = (lam • (⟨w.1, w.2⟩ : S_K) + t ⟨w.1, w.2⟩).1 := congr_arg Subtype.val (he_id_t ⟨w.1, w.2⟩)
      _ = (⟨w.1, w.2⟩ : S_K).1 := by rw [hw, add_zero, hlam1, one_smul]
      _ = (LinearMap.id w).1 := rfl

lemma dual2Submod_no_embed (K : Type) [Field K] (m : ℕ) (hm : 1 ≤ m)
    (n : ℕ) (hn : n < m) :
    ¬ ∃ f : dual2SubmodA K m →ₗ[DualNumber (DualNumber K)] (Fin n → DualNumber (DualNumber K)),
      Function.Injective f := by
  intro ⟨f, hf⟩
  let A := DualNumber (DualNumber K)
  let S_K := dual2SubmodK K m
  let M := dual2SubmodA K m
  let J : Set A := {xA K, yA K}
  have hli := bVec_linearIndependent K m hm
  letI : Module K (↥M) := S_K.module
  have hMfin : Module.Finite K (↥M) := Module.Finite.of_basis (Module.Basis.span hli)
  have hAfin : Module.Finite K A := dual2_finite K
  letI : IsScalarTower K A (↥M) :=
    { smul_assoc := fun c a x => by
        apply Subtype.ext
        exact pi_dual2_smul_assoc K m c a (x : Fin m → A) }
  have hbound := part2 K A (↥M) J n f hf
  dsimp only at hbound
  let annM : Submodule K (↥M) :=
    { carrier := {x : ↥M | ∀ a ∈ J, a • x = 0}
      add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
      zero_mem' := fun a _ => smul_zero a
      smul_mem' := fun c x hx a ha => by
        rw [← algebraMap_smul A c x, ← mul_smul, ← Algebra.commutes, mul_smul,
          hx a ha, smul_zero] }
  let annA : Submodule K A :=
    { carrier := {r : A | ∀ a ∈ J, a * r = 0}
      add_mem' := fun hx hy a ha => by rw [mul_add, hx a ha, hy a ha, add_zero]
      zero_mem' := fun a _ => mul_zero a
      smul_mem' := fun c r hr a ha => by
        rw [Algebra.smul_def c r, ← mul_assoc, ← Algebra.commutes, mul_assoc,
          hr a ha, mul_zero] }
  have hannA : Module.finrank K annA ≤ 1 := by
    have hxy_mem : xyA K ∈ annA := by
      intro a ha
      rcases ha with rfl | rfl
      · exact xA_mul_xyA K
      · exact yA_mul_xyA K
    apply finrank_le_one ⟨xyA K, hxy_mem⟩
    intro ⟨r, hr⟩
    refine ⟨r.snd.snd, Subtype.ext ?_⟩
    have hxr := hr (xA K) (Set.mem_insert _ _)
    have hyr := hr (yA K) (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hx_comp := xA_mul_apply r
    have hy_comp := yA_mul_apply r
    have h0 : r.fst.fst = 0 := by
      have := congr_arg (fun z : A => z.fst.snd) hxr
      simpa [hx_comp.2.1] using this
    have h1 : r.fst.snd = 0 := by
      have := congr_arg (fun z : A => z.snd.snd) hyr
      simpa [hy_comp.2.2] using this
    have h2 : r.snd.fst = 0 := by
      have := congr_arg (fun z : A => z.snd.snd) hxr
      simpa [hx_comp.2.2] using this
    calc
      r.snd.snd • xyA K
          = r.fst.fst • (1 : A) + r.fst.snd • xA K + r.snd.fst • yA K + r.snd.snd • xyA K := by
        rw [h0, h1, h2, zero_smul, zero_smul, zero_smul, zero_add, zero_add, zero_add]
      _ = r := (dual2_decomp r).symm
  have hannM : m ≤ Module.finrank K annM := by
    let sM : Fin m → ↥M := fun i => ⟨sVec K m i, Submodule.subset_span ⟨Sum.inr i, rfl⟩⟩
    have hs_mem : ∀ i : Fin m, sM i ∈ annM := by
      intro i a ha
      rcases ha with rfl | rfl
      · exact Subtype.ext (xA_smul_sVec K m i)
      · exact Subtype.ext (yA_smul_sVec K m i)
    let sAnn : Fin m → annM := fun i => ⟨sM i, hs_mem i⟩
    have hsAnn_li : LinearIndependent K sAnn := by
      have hli_s : LinearIndependent K (sVec K m) :=
        hli.comp Sum.inr Sum.inr_injective
      let emb : annM →ₗ[K] (Fin m → A) :=
        { toFun := fun x => (x.1 : Fin m → A)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact LinearIndependent.of_comp emb hli_s
    have hcard : Module.finrank K (Submodule.span K (Set.range sAnn)) = m := by
      rw [finrank_span_eq_card hsAnn_li, Fintype.card_fin]
    calc
      m = Module.finrank K (Submodule.span K (Set.range sAnn)) := hcard.symm
      _ ≤ Module.finrank K annM := Submodule.finrank_le _
  have hm_le_n : m ≤ n := by
    calc
      m ≤ Module.finrank K annM := hannM
      _ ≤ n * Module.finrank K annA := hbound
      _ ≤ n * 1 := Nat.mul_le_mul_left n hannA
      _ = n := Nat.mul_one n
  omega

lemma part3 (K : Type) [Field K] :
    let A := DualNumber (DualNumber K)
    Module.finrank K A = 4 ∧
    ∀ m : ℕ, 1 ≤ m →
      ∃ (M : Submodule A (Fin m → A)) (M_K : Submodule K (Fin m → A)),
        (M_K : Set (Fin m → A)) = (M : Set (Fin m → A)) ∧
        Module.finrank K M_K = 2 * m + 1 ∧
        (∀ e : M →ₗ[A] M, e.comp e = e → e = 0 ∨ e = LinearMap.id) ∧
        (∀ n : ℕ, n < m → ¬ ∃ f : M →ₗ[A] (Fin n → A), Function.Injective f) := by
  intro A
  refine ⟨dual2_finrank K, fun m hm => ?_⟩
  refine ⟨dual2SubmodA K m, dual2SubmodK K m, rfl, ?_, ?_, ?_⟩
  · have hli := bVec_linearIndependent K m hm
    rw [dual2SubmodK, finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  · exact fun e he => dual2Submod_indecomp K m hm e he
  · exact fun n hn => dual2Submod_no_embed K m hm n hn

end DualDual

end OMA.P_mo_318881

theorem OMA.solution : type_of% @OMA.S_mo_318881.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ A _ _ M _ _ _ _ _ I ι hι
    exact OMA.P_mo_318881.part1 K A M I ι hι
  · intro K _ A _ _ P _ _ _ _ I p s hp M _
    exact OMA.P_mo_318881.part1_proj K A P I p s hp M
  · intro K _ A _ _ _ M _ _ _ _ _ J n f hf
    exact OMA.P_mo_318881.part2 K A M J n f hf
  · intro K _
    exact OMA.P_mo_318881.part3 K
