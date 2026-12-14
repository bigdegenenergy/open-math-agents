import OMAStatements.S_mo_48636
import Mathlib

open OMA.S_mo_48636
open Function Module Module.End

namespace OMA.P_mo_48636

variable {k V : Type} [Field k] [AddCommGroup V] [Module k V]

def hEnd {c : k} (M : SmithMod k c V) : End k V :=
  ⟨⟨M.actH, M.actH_add⟩, M.actH_smul⟩

theorem central {c : k} (M : SmithMod k c V) (v : V) :
    casimir M (M.actH v) = M.actH (casimir M v) ∧
    casimir M (M.actE v) = M.actE (casimir M v) ∧
    casimir M (M.actF v) = M.actF (casimir M v) := by
  let H := hEnd M
  let E : End k V := ⟨⟨M.actE, M.actE_add⟩, M.actE_smul⟩
  let F : End k V := ⟨⟨M.actF, M.actF_add⟩, M.actF_smul⟩
  let C := algebraMap k (End k V) c
  have he : H * E = E * H + E := LinearMap.ext M.comm_HE
  have hf : H * F = F * H - F := LinearMap.ext M.comm_HF
  have fe : F * E = E * F + 3 * (H * H) + 3 * H - C := by
    ext w
    have h := M.comm_EF w
    simp only [C, Module.algebraMap_end_apply, LinearMap.sub_apply, LinearMap.add_apply, mul_apply]
    change M.actF (M.actE w) = M.actE (M.actF w) +
      (3 : ℕ) • M.actH (M.actH w) + (3 : ℕ) • M.actH w - c • w
    rw [← Nat.cast_smul_eq_nsmul k, ← Nat.cast_smul_eq_nsmul k]
    abel_nf at h ⊢
    grind
  have he' (x : End k V) : H * (E * x) = E * (H * x) + E * x := by
    rw [← mul_assoc, he, add_mul, mul_assoc]
  have hf' (x : End k V) : H * (F * x) = F * (H * x) - F * x := by
    rw [← mul_assoc, hf, sub_mul, mul_assoc]
  have fe' (x : End k V) : F * (E * x) = (E * F + 3 * (H * H) + 3 * H - C) * x := by
    rw [← mul_assoc, fe]
  have hc (x : End k V) : C * x = x * C := Algebra.commutes c x
  let P := E * F - (H * (H * H) - H - C * H)
  have pH : P * H = H * P := by dsimp only [P]; noncomm_ring [he', hf, hc H]
  have hc' (y x : End k V) : C * (y * x) = y * (C * x) := by rw [← mul_assoc, hc y, mul_assoc]
  have pE : P * E = E * P := by dsimp only [P]; noncomm_ring [he, he', fe, hc E, hc' E]
  have pF : P * F = F * P := by dsimp only [P]; noncomm_ring [hf, hf', fe', hc F, hc' F]
  exact ⟨LinearMap.congr_fun pH v, LinearMap.congr_fun pE v, LinearMap.congr_fun pF v⟩

theorem finite (h : IsFiniteDim k V) : Module.Finite k V := by
  obtain ⟨n, b, hb⟩ := h
  let S := Submodule.span k (Set.range b)
  have hs : S = ⊤ := by
    have aux (m : ℕ) (f : Fin m → V) (hf : ∀ i, f i ∈ S) : finSum f ∈ S := by
      induction m with
      | zero => exact S.zero_mem
      | succ m ih => exact S.add_mem (hf 0) (ih _ fun i => hf i.succ)
    exact top_unique fun v _ => by
      obtain ⟨a, rfl⟩ := hb v
      exact aux _ _ fun i => S.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  exact .of_fg_top (hs ▸ Submodule.fg_span (Set.finite_range b))

theorem endpoint [CharZero k] [Module.Finite k V] (H : End k V) (T : V → V)
    (d : k) (hd : d ≠ 0)
    (step : ∀ (a : k) (u : V), H u = a • u → H (T u) = (a + d) • T u)
    {a : k} {v : V} (hv : v ≠ 0) (hw : H v = a • v) :
    ∃ (n : ℕ) (u : V), u ≠ 0 ∧ T u = 0 ∧ H u = (a + (n : k) * d) • u := by
  have h (n : ℕ) : H (T^[n] v) = (a + (n : k) * d) • T^[n] v := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact step _ _ ih
  by_contra! hn
  have nz (n : ℕ) : T^[n] v ≠ 0 := by
    induction n with
    | zero => exact hv
    | succ n ih => rw [iterate_succ_apply']; exact fun hz => hn n _ ih hz (h n)
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => a + (n : k) * d) (by
    intro i j hij
    exact Nat.cast_injective (mul_right_cancel₀ hd (add_left_cancel hij))))
  apply H.finite_hasEigenvalue.subset
  rintro _ ⟨n, rfl⟩
  exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (h n), nz n⟩

theorem line {c : k} (M : SmithMod k c V) (hi : IsIrreducible M) {a : k} {v : V}
    (hn : v ≠ 0) (hw : M.actH v = a • v) (he : M.actE v = 0) (hf : M.actF v = 0)
    (N : SmithMod k c k) (hN : ∀ x, N.actH x = a * x)
    (eN : ∀ x, N.actE x = 0) (fN : ∀ x, N.actF x = 0) : IsIso M N := by
  let g : k →ₗ[k] V := LinearMap.toSpanSingleton k V v
  have hinj : Function.Injective g := by
    intro x y hxy
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp (show (x - y) • v = 0 by rw [sub_smul]; exact sub_eq_zero.mpr hxy)).resolve_right hn
  have hsur : Function.Surjective g := by
    rcases hi.2 (fun u => ∃ x : k, x • v = u) ⟨⟨0, zero_smul _ _⟩,
      by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, add_smul _ _ _⟩,
      by rintro b _ ⟨x, rfl⟩; exact ⟨b * x, mul_smul _ _ _⟩,
      by rintro _ ⟨x, rfl⟩; exact ⟨x * a, by rw [M.actH_smul, hw, mul_smul]⟩,
      by rintro _ ⟨x, rfl⟩; exact ⟨0, by rw [M.actE_smul, he, smul_zero, zero_smul]⟩,
      by rintro _ ⟨x, rfl⟩; exact ⟨0, by rw [M.actF_smul, hf, smul_zero, zero_smul]⟩⟩ with h | h
    · exact False.elim (hn (h v ⟨1, one_smul _ _⟩))
    · exact h
  let e := LinearEquiv.ofBijective g ⟨hinj, hsur⟩
  have eg (x : k) : e x = x • v := rfl
  refine ⟨e.symm, e, e.apply_symm_apply, e.symm_apply_apply, e.symm.map_add, e.symm.map_smul, ?_, ?_, ?_⟩
  all_goals
    intro u
    obtain ⟨x, rfl⟩ := e.surjective u
    apply e.injective
    simp only [e.apply_symm_apply, e.symm_apply_apply]
    simp only [eg]
  · rw [M.actH_smul, hw, hN, mul_comm a x, mul_smul]
  · rw [eN, zero_smul, M.actE_smul, he, smul_zero]
  · rw [fN, zero_smul, M.actF_smul, hf, smul_zero]

theorem classify [CharZero k] (M : SmithMod k 0 V)
    (hc : HasTrivialCentralChar M) (hi : IsIrreducible M) (hd : IsFiniteDim k V)
    (hw : HasWeightVec M) : IsIso M (irrepNeg1 k) ∨ IsIso M (irrepZero k) := by
  letI := finite hd
  let H := hEnd M
  have up (a : k) (v : V) (h : H v = a • v) : H (M.actE v) = (a + 1) • M.actE v := by
    change M.actH v = _ at h
    exact (M.comm_HE v).trans (by rw [h, M.actE_smul, add_smul, one_smul])
  have dn (a : k) (v : V) (h : H v = a • v) : H (M.actF v) = (a + -1) • M.actF v := by
    change M.actH v = _ at h
    exact (M.comm_HF v).trans (by rw [h, M.actF_smul, add_smul, neg_smul, one_smul, sub_eq_add_neg])
  have ef (a : k) (v : V) (h : H v = a • v) :
      M.actE (M.actF v) = ((a + 1) * a * (a - 1)) • v := by
    change M.actH v = _ at h
    have hz := sub_eq_zero.mp (hc v)
    change M.actE (M.actF v) = M.actH (M.actH (M.actH v)) - M.actH v - (0 : k) • M.actH v at hz
    simp only [h, M.actH_smul, zero_smul, sub_zero, smul_smul, ← sub_smul] at hz
    rw [hz]
    congr 1
    ring
  have fe (a : k) (v : V) (h : H v = a • v) :
      M.actF (M.actE v) = ((a + 2) * (a + 1) * a) • v := by
    have hh : M.actH v = _ := h
    have hz := M.comm_EF v
    simp only [ef a v h, hh, M.actH_smul, zero_smul, add_zero, smul_smul,
      ← neg_smul, ← sub_smul] at hz
    have hsub : M.actF (M.actE v) =
        (((a + 1) * a * (a - 1)) - (-(3 * (a * a)) - 3 * a)) • v := by
      rw [sub_smul, ← hz]; abel
    rw [hsub]
    congr 1
    ring
  have zE : M.actE (0 : V) = 0 := by simpa using M.actE_smul (0 : k) (0 : V)
  have zF : M.actF (0 : V) = 0 := by simpa using M.actF_smul (0 : k) (0 : V)
  have lower (z : ℤ) (u : V) (hu : u ≠ 0) (hz : H u = (z : k) • u) : -1 ≤ z := by
    obtain ⟨n, w, hn, hf, hh⟩ := endpoint H M.actF (-1) (neg_ne_zero.mpr one_ne_zero) dn hu hz
    have hh' : H w = ((z - (n : ℤ) : ℤ) : k) • w := by
      rw [hh, Int.cast_sub, Int.cast_natCast, mul_neg_one, sub_eq_add_neg]
    have hroot := ef _ _ hh'
    rw [hf, zE] at hroot
    have h0 : (z - (n : ℤ) + 1) * (z - (n : ℤ)) * (z - (n : ℤ) - 1) = 0 := by
      exact_mod_cast (smul_eq_zero.mp hroot.symm).resolve_right hn
    rcases mul_eq_zero.mp h0 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h0 | h0 <;> omega
    · omega
  obtain ⟨a, v, hn, hv⟩ := hw
  obtain ⟨n, w, hne, he, hh⟩ := endpoint H M.actE 1 one_ne_zero up hn hv
  let b := a + (n : k) * 1
  change H w = b • w at hh
  have hr := fe _ _ hh
  rw [he, zF] at hr
  have hb : b = -2 ∨ b = -1 ∨ b = 0 := by
    rcases mul_eq_zero.mp ((smul_eq_zero.mp hr.symm).resolve_right hne) with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl (eq_neg_of_add_eq_zero_left h)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left h))
    · exact Or.inr (Or.inr h)
  rcases hb with hb | hb | hb
  · have := lower (-2) w hne (by simpa [hb] using hh)
    omega
  · left
    have hh' : M.actH w = (-1 : k) • w := show H w = _ from hb ▸ hh
    apply line M hi hne hh' he (N := irrepNeg1 k)
    · by_contra h
      have hH := dn _ _ hh
      have := lower (-2) _ h (by rw [hH, hb]; norm_num)
      omega
    · intro x; rfl
    · intro x; rfl
    · intro x; rfl
  · have hh' : H w = (0 : k) • w := hb ▸ hh
    by_cases hw0 : M.actF w = 0
    · right
      exact line M hi hne hh' he hw0 (irrepZero k) (fun x => (zero_mul x).symm)
        (fun _ => rfl) (fun _ => rfl)
    · left
      have h1 : H (M.actF w) = (-1 : k) • M.actF w := by simpa using dn _ _ hh'
      apply line M hi hw0 h1 (N := irrepNeg1 k)
      · simpa using ef _ _ hh'
      · by_contra h
        have := lower (-2) _ h (by rw [dn _ _ h1]; norm_num)
        omega
      · intro x; rfl
      · intro x; rfl
      · intro x; rfl

def delta (k : Type) [Field k] (n : ℕ) : FinSeq k :=
  ⟨fun i => if i = n then 1 else 0, ⟨n + 1, fun i h => if_neg (by omega)⟩⟩

theorem delta_ne (n : ℕ) : delta k n ≠ 0 := by
  intro h
  have hh := congrArg (fun u : FinSeq k => u.1 n) h
  change (if n = n then 1 else 0 : k) = 0 at hh
  simpa using hh

theorem shiftSimple (M : SmithMod k 0 (FinSeq k)) (U D : FinSeq k → FinSeq k)
    (c : ℕ → k) (hc : ∀ i, c i ≠ 0)
    (hu : ∀ n, U (delta k n) = delta k (n + 1))
    (hd : ∀ u i, (D u).1 i = c i * u.1 (i + 1))
    (closed : ∀ S, IsSubmod M S → ∀ u, S u → S (U u) ∧ S (D u)) :
    IsIrreducible M := by
  classical
  refine ⟨⟨delta k 0, delta_ne 0⟩, fun S hS => ?_⟩
  by_cases h : ∀ u, S u → u = 0
  · exact Or.inl h
  right
  push_neg at h
  obtain ⟨u, hsu, hne⟩ := h
  have hd0 : S (delta k 0) := by
    have aux (n : ℕ) (w : FinSeq k) (hs : S w) (hn : w ≠ 0)
        (ht : ∀ i, n ≤ i → w.1 i = 0) : S (delta k 0) := by
      induction n generalizing w with
      | zero =>
        exact (hn (Subtype.ext (funext fun i => ht i (Nat.zero_le i)))).elim
      | succ n ih =>
        by_cases hD : D w = 0
        · have hz (i : ℕ) : w.1 (i + 1) = 0 := by
            have hh := hd w i
            rw [hD] at hh
            exact (mul_eq_zero.mp hh.symm).resolve_left (hc i)
          have eq : w = w.1 0 • delta k 0 := by
            apply Subtype.ext
            funext i
            change w.1 i = w.1 0 * (if i = 0 then 1 else 0)
            cases i with
            | zero => simp
            | succ i => simp [hz i]
          have hv : w.1 0 ≠ 0 := by
            intro h0
            exact hn (by rw [eq, h0, zero_smul])
          have h' := hS.2.2.1 (w.1 0)⁻¹ w hs
          have heq := congrArg (fun x => (w.1 0)⁻¹ • x) eq
          change (w.1 0)⁻¹ • w = (w.1 0)⁻¹ • (w.1 0 • delta k 0) at heq
          rw [← mul_smul, inv_mul_cancel₀ hv, one_smul] at heq
          exact heq ▸ h'
        · exact ih _ (closed S hS w hs).2 hD (fun i hi => by
            rw [hd, ht _ (Nat.succ_le_succ hi), mul_zero])
    obtain ⟨n, hn⟩ := u.2
    exact aux n u hsu hne hn
  have allDelta (n : ℕ) : S (delta k n) := by
    induction n with
    | zero => exact hd0
    | succ n ih => simpa only [hu] using (closed S hS _ ih).1
  have span (n : ℕ) (w : FinSeq k) (ht : ∀ i, n ≤ i → w.1 i = 0) : S w := by
    induction n generalizing w with
    | zero =>
      have eq : w = 0 := Subtype.ext (funext fun i => ht i (Nat.zero_le i))
      rw [eq]; exact hS.1
    | succ n ih =>
      let x : FinSeq k := w.1 n • delta k n
      have hx : S x := hS.2.2.1 _ _ (allDelta n)
      have hz : S (w - x) := ih (w - x) (fun i hi => by
        change w.1 i - w.1 n * (if i = n then 1 else 0) = 0
        by_cases h : i = n
        · subst i; simp
        · simp [h, ht i (by omega)])
      simpa using hS.2.1 (w - x) x hz hx
  intro w
  obtain ⟨n, hn⟩ := w.2
  exact span n w hn

theorem noFinite : ¬ IsFiniteDim k (FinSeq k) := by
  classical
  rintro ⟨n, b, hb⟩
  choose N hN using fun j => (b j).2
  let m := Finset.univ.sup N
  have hz (j : Fin n) : (b j).1 m = 0 := hN j m (Finset.le_sup (Finset.mem_univ j))
  have sumZero (r : ℕ) (f : Fin r → FinSeq k) (hf : ∀ j, (f j).1 m = 0) :
      (finSum f).1 m = 0 := by
    induction r with
    | zero => rfl
    | succ r ih =>
      change (f 0).1 m + (finSum (fun i => f i.succ)).1 m = 0
      rw [hf, ih _ (fun i => hf i.succ), add_zero]
  obtain ⟨a, ha⟩ := hb (delta k m)
  have h := sumZero n (fun j => a j • b j) (fun j => by change a j * (b j).1 m = 0; rw [hz, mul_zero])
  rw [← ha] at h
  change (if m = m then 1 else 0 : k) = 0 at h
  simpa using h

theorem cubicNonzero [CharZero k] (n : ℕ) :
    cubicQ ((n + 2 : ℕ) : k) ≠ 0 ∧ cubicQ (-((n + 2 : ℕ) : k)) ≠ 0 := by
  have h0 (m : ℕ) : ((m + 1 : ℕ) : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have h : cubicQ ((n + 2 : ℕ) : k) = ((n + 3 : ℕ) : k) * ((n + 2 : ℕ) : k) * ((n + 1 : ℕ) : k) := by
    push_cast
    unfold cubicQ
    ring
  have hn := mul_ne_zero (mul_ne_zero (h0 (n+2)) (h0 (n+1))) (h0 n)
  rw [← h] at hn
  refine ⟨hn, ?_⟩
  have hh (x : k) : cubicQ (-x) = -cubicQ x := by unfold cubicQ; ring
  exact hh _ ▸ neg_ne_zero.mpr hn

theorem irreps [CharZero k] :
    IsIrreducible (vermaNeg2 k) ∧ IsIrreducible (lowestPos1 k) := by
  have shift (U : FinSeq k → FinSeq k) (h0 : ∀ u, (U u).1 0 = 0)
      (hs : ∀ u i, (U u).1 (i + 1) = u.1 i) (n : ℕ) : U (delta k n) = delta k (n + 1) := by
    apply Subtype.ext
    funext i
    cases i with
    | zero => simpa [delta] using h0 (delta k n)
    | succ i => simp [hs, delta]
  exact ⟨shiftSimple _ _ _ _ (fun i => (cubicNonzero i).2) (shift _ (fun _ => rfl) (fun _ _ => rfl))
      (fun _ _ => rfl) (fun _ h u hu => ⟨h.2.2.2.2.2 u hu, h.2.2.2.2.1 u hu⟩),
    shiftSimple _ _ _ _ (fun i => (cubicNonzero i).1) (shift _ (fun _ => rfl) (fun _ _ => rfl))
      (fun _ _ => rfl) (fun _ h u hu => ⟨h.2.2.2.2.1 u hu, h.2.2.2.2.2 u hu⟩)⟩

theorem negChar : HasTrivialCentralChar (vermaNeg2 k) := by
  intro u
  apply Subtype.ext
  funext i
  change cubicQ (-((i + 2 : ℕ) : k)) * u.1 i -
    (-((i + 2 : ℕ) : k) * (-((i + 2 : ℕ) : k) * (-((i + 2 : ℕ) : k) * u.1 i)) -
      -((i + 2 : ℕ) : k) * u.1 i - 0 * (-((i + 2 : ℕ) : k) * u.1 i)) = 0
  unfold cubicQ
  ring

theorem posChar : HasTrivialCentralChar (lowestPos1 k) := by
  intro u
  apply Subtype.ext
  funext i
  cases i with
  | zero =>
    change (0 : k) - ((↑(1 : ℕ) : k) * ((↑(1 : ℕ) : k) * ((↑(1 : ℕ) : k) * u.1 0)) -
      (↑(1 : ℕ) : k) * u.1 0 - 0 * ((↑(1 : ℕ) : k) * u.1 0)) = 0
    simp
  | succ i =>
    change cubicQ ((i + 2 : ℕ) : k) * u.1 (i + 1) -
      (((i + 2 : ℕ) : k) * (((i + 2 : ℕ) : k) * (((i + 2 : ℕ) : k) * u.1 (i + 1))) -
        ((i + 2 : ℕ) : k) * u.1 (i + 1) - 0 * (((i + 2 : ℕ) : k) * u.1 (i + 1))) = 0
    unfold cubicQ
    ring

theorem noIso {c : k} {W : Type} [AddCommGroup W] [Module k W]
    (M : SmithMod k c V) (N : SmithMod k c W) (v : V) (hn : v ≠ 0)
    (a : V → V) (b : W → W) (ha : a v = 0) (hb : ∀ w, b w = 0 → w = 0)
    (comm : ∀ f : V → W, (∀ v, f (M.actH v) = N.actH (f v)) →
      (∀ v, f (M.actE v) = N.actE (f v)) → ∀ v, f (a v) = b (f v)) : ¬ IsIso M N := by
  rintro ⟨f, g, hg, _, _, hs, hH, hE, _⟩
  have hz : f 0 = 0 := by simpa using hs (0 : k) (0 : V)
  have hv := comm f hH hE v
  rw [ha, hz] at hv
  exact hn (LeftInverse.injective hg ((hb _ hv.symm).trans hz.symm))

theorem oneDim (M : SmithMod k 0 k) : IsIrreducible M := by
  refine ⟨⟨1, one_ne_zero⟩, fun S h => ?_⟩
  by_cases hs : ∀ v, S v → v = 0
  · exact Or.inl hs
  push_neg at hs
  obtain ⟨v, hv, hn⟩ := hs
  exact Or.inr fun w => by
    have hh := h.2.2.1 (w * v⁻¹) v hv
    change S ((w * v⁻¹) * v) at hh
    simpa [mul_assoc, inv_mul_cancel₀ hn] using hh

theorem charZ (h : FieldCharZero k) : CharZero k :=
  charZero_of_inj_zero (fun n hn => by cases n with | zero => rfl | succ n => exact (h n hn).elim)

end OMA.P_mo_48636

open OMA.P_mo_48636

theorem OMA.solution : type_of% @OMA.S_mo_48636.main := by
  refine ⟨fun _ _ _ _ _ _ M v => central M v, ?_, ?_, ?_⟩
  · intro k _ h
    letI := charZ h
    refine ⟨?_, ?_, oneDim _, oneDim _, ⟨1, fun _ => 1, fun x => ⟨fun _ => x, ?_⟩⟩,
      ?_, fun _ _ _ M => classify M⟩
    · intro x; change (0 : k) - ((-1) * ((-1) * ((-1) * x)) - (-1) * x - 0 * ((-1) * x)) = 0
      ring
    · intro x; change (0 : k) - (0 - 0 - 0 * (0 : k)) = 0; simp
    · change x = x * 1 + 0; simp
    · rintro ⟨f, g, hg, _, _, hs, hH, _, _⟩
      have hz : f 0 = 0 := by simpa using hs (0 : k) 0
      have hh := hH (-1)
      change f ((-1) * (-1)) = 0 at hh
      rw [neg_one_mul, neg_neg] at hh
      exact one_ne_zero (LeftInverse.injective hg (hh.trans hz.symm))
  · refine ⟨(0, 1, 2), (0, 2, 1), by unfold IsSYT21; decide,
      by unfold IsSYT21; decide, by decide, ?_⟩
    unfold IsSYT21
    decide +kernel
  · intro k _ h
    letI := charZ h
    refine ⟨negChar, posChar, irreps.1, irreps.2, noFinite, ?_⟩
    refine noIso _ _ (delta k 0) (delta_ne 0) _ _ ?_ ?_ (fun _ _ hE => hE)
    · apply Subtype.ext
      funext i
      change cubicQ (-((i + 2 : ℕ) : k)) * (if i + 1 = 0 then 1 else 0) = 0
      simp
    · intro u hu
      apply Subtype.ext
      funext i
      exact congrArg (fun w : FinSeq k => w.1 (i + 1)) hu
