import OMAStatements.S_mo_140405
import Mathlib

open OMA.S_mo_140405

namespace OMA.P_mo_140405
end OMA.P_mo_140405

theorem OMA.solution : type_of% @OMA.S_mo_140405.main := by
  intro p g d N R G _ _ U hR hU hiso hfin
  generalize g * d = m at hiso ⊢
  obtain ⟨hprime, hcancel, hnu, hval, hdens, hunit⟩ := hR
  obtain ⟨hU0, hUadd, hUneg⟩ := hU
  obtain ⟨toVec, fromVec, htadd, hfU, hfadd, hft, htf'⟩ := hiso
  obtain ⟨hN1, reps, hreps⟩ := hfin
  choose idx hidx using hreps
  let US : AddSubgroup G :=
    { carrier := {x | U x}
      add_mem' := fun {a b} ha hb => hUadd a b ha hb
      zero_mem' := hU0
      neg_mem' := fun {a} ha => hUneg a ha }
  have h01 : (0 : R) ≠ 1 := by
    intro h; exact hnu 0 (by rw [mul_zero]; exact h)
  haveI : Nontrivial R := ⟨⟨0, 1, h01⟩⟩
  have hpp : Nat.Prime p := Nat.prime_def.mpr hprime
  let φ : (Fin m → R) →+ G := AddMonoidHom.mk' fromVec (fun v w => hfadd v w)
  have hf0 : fromVec 0 = 0 := φ.map_zero
  have htv0 : toVec 0 = 0 := by have := htf' 0; rwa [hf0] at this
  -- torsion subgroup
  have hTsub : IsAddSubgroup (G := G) IsTorsion := by
    refine ⟨⟨1, le_rfl, smul_zero _⟩, ?_, ?_⟩
    · rintro x y ⟨n, hn, hx⟩ ⟨k, hk, hy⟩
      refine ⟨n * k, Nat.mul_pos hn hk, ?_⟩
      have h1 : (n * k) • x = 0 := by rw [mul_comm, mul_smul, hx, smul_zero]
      have h2 : (n * k) • y = 0 := by rw [mul_smul, hy, smul_zero]
      rw [smul_add, h1, h2, add_zero]
    · rintro x ⟨n, hn, hx⟩
      exact ⟨n, hn, by rw [smul_neg, hx, neg_zero]⟩
  have hU_nsmul : ∀ x, U x → ∀ n : ℕ, toVec (n • x) = n • toVec x := by
    intro x hx n
    induction n with
    | zero => simp [htv0]
    | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      funext i
      rw [Pi.add_apply, htadd _ _ (US.nsmul_mem hx n) hx i, ih]
  have hUT : ∀ x : G, U x → IsTorsion x → x = 0 := by
    rintro x hx ⟨n, hn, hnx⟩
    have h := hU_nsmul x hx n
    rw [hnx, htv0] at h
    have : toVec x = 0 := funext fun i => hcancel n hn _ (by
      have := congrFun h i
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at this
      exact this.symm)
    rw [← hft x hx, this, hf0]
  -- exponent
  have hEU : ∀ x : G, U (N.factorial • x) := by
    intro x
    have key : ∀ j1 j2 : ℕ, j1 < j2 → j2 ≤ N → idx (j1 • x) = idx (j2 • x) →
        U (N.factorial • x) := by
      intro j1 j2 hlt hle heq
      have h1 := hidx (j1 • x)
      have h2 := hidx (j2 • x)
      rw [heq] at h1
      have h3 : (j2 - j1) • x ∈ US := by
        have : (j2 - j1) • x = (j2 • x - reps (idx (j2 • x))) - (j1 • x - reps (idx (j2 • x))) := by
          rw [sub_nsmul x hlt.le]
          abel
        rw [this]; exact US.sub_mem h2 h1
      obtain ⟨t, ht⟩ := Nat.dvd_factorial (by omega : 0 < j2 - j1) (by omega : j2 - j1 ≤ N)
      have : N.factorial • x = t • ((j2 - j1) • x) := by rw [ht, mul_comm, mul_smul]
      rw [this]; exact US.nsmul_mem h3 t
    obtain ⟨a, b, hab, habeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun j : Fin (N + 1) => idx ((j : ℕ) • x)) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · exact key a b h (by omega) habeq
    · exact key b a h (by omega) habeq.symm
  let ψ : G →+ (Fin m → R) := AddMonoidHom.mk' (fun x => toVec (N.factorial • x))
    (fun x y => by
      simp only [smul_add]
      funext i
      exact htadd _ _ (hEU x) (hEU y) i)
  have hψφ : ∀ u, ψ (φ u) = N.factorial • u := by
    intro u
    show toVec (N.factorial • fromVec u) = _
    rw [show N.factorial • fromVec u = fromVec (N.factorial • u) from (map_nsmul φ N.factorial u).symm]
    exact htf' _
  have hker : ∀ x, ψ x = 0 → N.factorial • x = 0 := by
    intro x hx
    have := hft _ (hEU x)
    rw [show toVec (N.factorial • x) = 0 from hx, hf0] at this
    exact this.symm
  have hK : ∀ x y, ψ x = ψ y → N.factorial • x = N.factorial • y := by
    intro x y h
    have := hker (x - y) (by rw [map_sub, h, sub_self])
    rwa [smul_sub, sub_eq_zero] at this
  have hTψ : ∀ t, IsTorsion t → ψ t = 0 := by
    rintro t ⟨n, hn, hnt⟩
    have h0 : N.factorial • t = 0 := by
      apply hUT _ (hEU t)
      exact ⟨n, hn, by rw [smul_comm, hnt, smul_zero]⟩
    show toVec (N.factorial • t) = 0
    rw [h0, htv0]
  have hψT : ∀ x, ψ x = 0 → IsTorsion x := fun x h =>
    ⟨N.factorial, Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N), hker x h⟩
  -- ring structure
  have hval' : ∀ r : R, r ≠ 0 → ∃ (k : ℕ) (u v : R), u * v = 1 ∧ r = (p : R) ^ k * u := by
    intro r hr
    obtain ⟨k, u, v, h1, h2⟩ := hval r hr
    exact ⟨k, u, v, h1, by rw [h2]; push_cast; rfl⟩
  have hpk0 : ∀ k : ℕ, (p : R) ^ k ≠ 0 := by
    intro k h
    apply h01
    symm
    exact hcancel (p ^ k) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hpp.ne_zero)) 1
      (by push_cast; rw [mul_one]; exact h)
  haveI : NoZeroDivisors R := ⟨fun {a b} hab => by
    by_contra hne
    push_neg at hne
    obtain ⟨k, u, v, huv, rfl⟩ := hval' a hne.1
    obtain ⟨j, u', v', huv', rfl⟩ := hval' b hne.2
    apply hpk0 (k + j)
    have : (p : R) ^ (k + j) = ((p : R) ^ k * u) * ((p : R) ^ j * u') * (v * v') := by
      rw [pow_add]
      linear_combination (-((p : R) ^ k * (p : R) ^ j)) * huv
        - ((p : R) ^ k * (p : R) ^ j * u * v) * huv'
    rw [this, hab, zero_mul]⟩
  haveI : IsDomain R := NoZeroDivisors.to_isDomain R
  haveI : IsPrincipalIdealRing R := ⟨fun I => by
    classical
    by_cases hI : ∃ x ∈ I, x ≠ 0
    · have hex : ∃ k : ℕ, (p : R) ^ k ∈ I := by
        obtain ⟨x, hx, hx0⟩ := hI
        obtain ⟨k, u, v, huv, rfl⟩ := hval' x hx0
        exact ⟨k, by have := I.mul_mem_right v hx; rwa [mul_assoc, huv, mul_one] at this⟩
      refine ⟨⟨(p : R) ^ (Nat.find hex), ?_⟩⟩
      apply le_antisymm
      · intro y hy
        by_cases hy0 : y = 0
        · rw [hy0]; exact Submodule.zero_mem _
        obtain ⟨j, u, v, huv, rfl⟩ := hval' y hy0
        have hj : (p : R) ^ j ∈ I := by
          have := I.mul_mem_right v hy; rwa [mul_assoc, huv, mul_one] at this
        have hle := Nat.find_min' hex hj
        rw [Submodule.mem_span_singleton]
        refine ⟨(p : R) ^ (j - Nat.find hex) * u, ?_⟩
        rw [smul_eq_mul, show (p : R) ^ j = (p : R) ^ (j - Nat.find hex) * (p : R) ^ (Nat.find hex) by
          rw [← pow_add, Nat.sub_add_cancel hle]]
        ring
      · rw [Submodule.span_le, Set.singleton_subset_iff]; exact Nat.find_spec hex
    · push_neg at hI
      refine ⟨⟨0, ?_⟩⟩
      rw [Submodule.span_singleton_eq_bot.mpr rfl]
      exact eq_bot_iff.mpr fun x hx => (Submodule.mem_bot R).mpr (hI x hx)⟩
  -- integers divisible by p in R
  have hZ1 : ∀ k : ℤ, ∀ r : R, (k : R) = (p : R) * r → (p : ℤ) ∣ k := by
    intro k r hk
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hpp.pos
    have hnn := Int.emod_nonneg k hp0.ne'
    have hlt := Int.emod_lt_of_pos k hp0
    by_contra hnd
    have hne : k % p ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
    have hρz : (((k % p).toNat : ℕ) : ℤ) = k % p := Int.toNat_of_nonneg hnn
    have hρpos : (k % p).toNat ≠ 0 := by omega
    have hρlt : (k % p).toNat < p := by omega
    obtain ⟨w', hw'⟩ := hunit _ (Nat.coprime_of_lt_prime hρpos hρlt hpp).symm
    have hρR : (((k % p).toNat : ℕ) : R) = (p : R) * (r - ((k / p : ℤ) : R)) := by
      have h1 : (((k % p).toNat : ℕ) : R) = ((k % p : ℤ) : R) := by
        rw [← Int.cast_natCast, hρz]
      rw [h1, Int.emod_def]
      push_cast
      rw [hk]; ring
    apply hnu ((r - ((k / p : ℤ) : R)) * w')
    rw [← mul_assoc, ← hρR, hw']
  have hZ : ∀ c : ℕ, ∀ a : ℤ, ∀ r : R, (a : R) = (p : R) ^ c * r → (p : ℤ) ^ c ∣ a := by
    intro c
    induction c with
    | zero => intro a r _; simp
    | succ c ih =>
      intro a r h
      obtain ⟨k, hk⟩ := ih a (p * r) (by rw [h, pow_succ, mul_assoc])
      have h2 : (p : R) ^ c * ((k : R) - p * r) = 0 := by
        have h3 : (a : R) = ((p : ℤ) ^ c * k : ℤ) := by rw [hk]
        push_cast at h3
        rw [pow_succ] at h
        linear_combination -h3 + h
      have h4 := (mul_eq_zero.mp h2).resolve_left (hpk0 c)
      obtain ⟨k', hk'⟩ := hZ1 k r (by linear_combination h4)
      exact ⟨k', by rw [hk, hk', pow_succ, mul_assoc]⟩
  -- factor the exponent
  obtain ⟨c, q, hpq, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.factorial_ne_zero N) p
    hpp.one_lt.ne'
  obtain ⟨wq, hw⟩ := hunit q ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpq).symm
  have hPw : (N.factorial : R) * wq = (p : R) ^ c := by
    rw [he]; push_cast; rw [mul_assoc, hw, mul_one]
  have heZ : (N.factorial : ℤ) = (p : ℤ) ^ c * q := by rw [he]; push_cast; ring
  have hNR : (N.factorial : R) ≠ 0 := by
    intro h; apply hpk0 c; rw [← hPw, h, zero_mul]
  have hd : ∀ r : R, ∃ (a : ℤ) (s : R), r = (a : R) + (p : R) ^ c * s := by
    intro r
    obtain ⟨a, s, h⟩ := hdens r c
    exact ⟨a, s, by rw [h]; push_cast; ring⟩
  have hd' := hd
  choose α β hαβ using hd
  -- the lattice L
  let L : Submodule R (Fin m → R) :=
    { carrier := {v | ∃ x, ψ x = v}
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add ψ x y⟩
      zero_mem' := ⟨0, map_zero ψ⟩
      smul_mem' := by
        rintro r _ ⟨x, rfl⟩
        obtain ⟨a, s, hr⟩ := hd' r
        refine ⟨a • x + φ ((wq * s) • ψ x), ?_⟩
        rw [hr, map_add, map_zsmul, hψφ, add_smul, Int.cast_smul_eq_zsmul R,
          ← Nat.cast_smul_eq_nsmul R, smul_smul,
          show (N.factorial : R) * (wq * s) = (p : R) ^ c * s by rw [← mul_assoc, hPw]] }
  have hmemL : ∀ x, ψ x ∈ L := by
    intro x; show ∃ y, ψ y = ψ x; exact ⟨x, rfl⟩
  have hpre : ∀ v : Fin m → R, ∃ x : G, v ∈ L → ψ x = v := by
    intro v
    by_cases h : v ∈ L
    · obtain ⟨x, hx⟩ := h; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose lam hlam using hpre
  -- basis of L
  obtain ⟨n, bL⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin m)) L
  haveI : Module.Finite R L := Module.Finite.of_basis bL
  let emb : (Fin m → R) →ₗ[R] L := LinearMap.codRestrict L ((N.factorial : R) • LinearMap.id)
    (fun v => by
      show ∃ y, ψ y = _
      exact ⟨φ v, by rw [hψφ, LinearMap.smul_apply, LinearMap.id_apply, Nat.cast_smul_eq_nsmul]⟩)
  have hinj : Function.Injective emb := by
    intro v1 v2 h
    have h2 : (N.factorial : R) • v1 = (N.factorial : R) • v2 := congrArg Subtype.val h
    exact smul_right_injective (Fin m → R) hNR h2
  have hn : n = m := by
    have h1 : Module.finrank R L = n := by rw [Module.finrank_eq_card_basis bL, Fintype.card_fin]
    have h2 : Module.finrank R L ≤ m := by
      have := Submodule.finrank_le L; rwa [Module.finrank_fin_fun] at this
    have h3 : m ≤ Module.finrank R L := by
      have := LinearMap.finrank_le_finrank_of_injective hinj; rwa [Module.finrank_fin_fun] at this
    omega
  let bL' : Module.Basis (Fin m) R L := bL.reindex (finCongr hn)
  -- rank one pieces
  let F : (Fin m → R) → ℤ → R → G := fun f a s =>
    (a * (q : ℤ)) • lam (wq • f) + N.factorial • lam ((wq * s) • f)
  have hFψ : ∀ f ∈ L, ∀ a s, ψ (F f a s) = ((a : R) + (p : R) ^ c * s) • f := by
    intro f hf a s
    simp only [F]
    rw [map_add, map_zsmul, map_nsmul, hlam _ (L.smul_mem wq hf), hlam _ (L.smul_mem _ hf),
      ← Int.cast_smul_eq_zsmul R, ← Nat.cast_smul_eq_nsmul R, smul_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    linear_combination (a : R) * hw + s * hPw
  have hFwd : ∀ f ∈ L, ∀ (a a' : ℤ) (s s' : R), (a : R) + (p : R) ^ c * s = a' + (p : R) ^ c * s' →
      F f a s = F f a' s' := by
    intro f hf a a' s s' h
    obtain ⟨k, hk⟩ := hZ c (a - a') (s' - s) (by push_cast; linear_combination h)
    have hks : s' = s + k := by
      have h5 : (p : R) ^ c * ((k : R) - (s' - s)) = 0 := by
        have h2 : ((a - a' : ℤ) : R) = (((p : ℤ) ^ c * k : ℤ) : R) := by rw [hk]
        push_cast at h2
        linear_combination -h2 + h
      have := (mul_eq_zero.mp h5).resolve_left (hpk0 c)
      linear_combination -this
    have hk2 : a * (q : ℤ) = a' * q + (N.factorial : ℤ) * k := by
      rw [heZ]; linear_combination (q : ℤ) * hk
    have hKB : N.factorial • (k • lam (wq • f) + lam ((wq * s) • f)) =
        N.factorial • lam ((wq * s') • f) := by
      apply hK
      rw [map_add, map_zsmul, hlam _ (L.smul_mem _ hf), hlam _ (L.smul_mem _ hf),
        hlam _ (L.smul_mem _ hf), hks, ← Int.cast_smul_eq_zsmul R, smul_smul, ← add_smul]
      congr 1; ring
    simp only [F]
    rw [hk2, add_smul, mul_smul (N.factorial : ℤ) k, natCast_zsmul, ← hKB, smul_add]
    abel
  have hFadd : ∀ f ∈ L, ∀ (a1 a2 : ℤ) (s1 s2 : R),
      F f a1 s1 + F f a2 s2 = F f (a1 + a2) (s1 + s2) := by
    intro f hf a1 a2 s1 s2
    have hKB : N.factorial • (lam ((wq * s1) • f) + lam ((wq * s2) • f)) =
        N.factorial • lam ((wq * (s1 + s2)) • f) := by
      apply hK
      rw [map_add, hlam _ (L.smul_mem _ hf), hlam _ (L.smul_mem _ hf),
        hlam _ (L.smul_mem _ hf), ← add_smul]
      congr 1; ring
    simp only [F]
    rw [← hKB, smul_add, add_mul, add_smul]
    abel
  let τ : Fin m → R → G := fun i r => F (bL' i) (α r) (β r)
  have hτψ : ∀ i r, ψ (τ i r) = r • ((bL' i : L) : Fin m → R) := by
    intro i r
    show ψ (F (bL' i) (α r) (β r)) = _
    rw [hFψ _ (bL' i).2, ← hαβ r]
  have hτadd : ∀ i r1 r2, τ i (r1 + r2) = τ i r1 + τ i r2 := by
    intro i r1 r2
    show F (bL' i) (α (r1 + r2)) (β (r1 + r2)) = F (bL' i) (α r1) (β r1) + F (bL' i) (α r2) (β r2)
    rw [hFadd _ (bL' i).2]
    apply hFwd _ (bL' i).2
    have e1 := hαβ r1
    have e2 := hαβ r2
    have e3 := hαβ (r1 + r2)
    push_cast
    linear_combination e1 + e2 - e3
  let σ : (Fin m → R) → G := fun v => ∑ i, τ i (v i)
  have hσψ : ∀ v, ψ (σ v) = ((bL'.equivFun.symm v : L) : Fin m → R) := by
    intro v
    show ψ (∑ i, τ i (v i)) = _
    rw [map_sum, Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
    congr 1
    funext i
    rw [hτψ, Submodule.coe_smul]
  have hβinj : Function.Injective (fun v => ((bL'.equivFun.symm v : L) : Fin m → R)) :=
    Subtype.val_injective.comp bL'.equivFun.symm.injective
  refine ⟨hTsub, hUT, ⟨idx, ?_⟩, σ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hx hy hxy
    have h1 := hidx x
    have h2 := hidx y
    rw [hxy] at h1
    have hxy' : x - y ∈ US := by
      have := US.sub_mem h1 h2
      rwa [sub_sub_sub_cancel_right] at this
    have ht : IsTorsion (x - y) := by
      rw [sub_eq_add_neg]; exact hTsub.2.1 _ _ hx (hTsub.2.2 _ hy)
    exact sub_eq_zero.mp (hUT _ hxy' ht)
  · intro v w
    show ∑ i, τ i (v i + w i) = ∑ i, τ i (v i) + ∑ i, τ i (w i)
    rw [← Finset.sum_add_distrib]
    congr 1
    funext i
    exact hτadd i _ _
  · intro v1 v2 h
    apply hβinj
    show ((bL'.equivFun.symm v1 : L) : Fin m → R) = ((bL'.equivFun.symm v2 : L) : Fin m → R)
    rw [← hσψ v1, ← hσψ v2, h]
  · intro v hv
    apply hβinj
    show ((bL'.equivFun.symm v : L) : Fin m → R) =
      ((bL'.equivFun.symm (fun _ => 0) : L) : Fin m → R)
    rw [← hσψ, hTψ _ hv, show (fun _ : Fin m => (0 : R)) = 0 from rfl, map_zero]
    rfl
  · intro x
    refine ⟨bL'.equivFun ⟨ψ x, hmemL x⟩, x - σ (bL'.equivFun ⟨ψ x, hmemL x⟩), hψT _ ?_, by abel⟩
    rw [map_sub, hσψ, LinearEquiv.symm_apply_apply, sub_self]
  · intro v1 v2 t1 t2 ht1 ht2 h
    have h' := congrArg ψ h
    rw [map_add, map_add, hTψ _ ht1, hTψ _ ht2, add_zero, add_zero, hσψ, hσψ] at h'
    have hv := hβinj h'
    refine ⟨hv, ?_⟩
    rw [hv] at h
    exact add_left_cancel h
