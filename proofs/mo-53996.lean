import OMAStatements.S_mo_53996
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.Linarith

open OMA.S_mo_53996

namespace OMA.P_mo_53996

universe u

theorem pairing (N : ℕ) [NeZero N] (m : ℕ) :
    ∀ (H : Type u) [AddCommGroup H] [Finite H], Nat.card H = m →
      ∀ B : H →+ H →+ ZMod N, (∀ x, B x x = 0) →
        (∀ x, (∀ y, B x y = 0) → x = 0) → IsSquare m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H _ _ hm B ha hn
    classical
    by_cases hs : Subsingleton H
    · letI := hs
      rw [← hm, Nat.card_unique]
      exact ⟨1, by simp⟩
    letI : Nontrivial H := not_subsingleton_iff_nontrivial.mp hs
    have skew (a b : H) : B a b = -B b a := by
      have h := ha (a + b)
      simp only [map_add, AddMonoidHom.add_apply, ha, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
    let e := AddMonoid.exponent H
    have he : 1 < e := AddMonoid.one_lt_exponent
    obtain ⟨x, hx⟩ : ∃ x : H, addOrderOf x = e :=
      AddMonoid.exists_addOrderOf_eq_exponent
        ⟨e, by omega, AddMonoid.exponent_nsmul_eq_zero⟩
    let C := (nsmulAddMonoidHom (α := ZMod N) e).ker
    have killed (a b : H) : B a b ∈ C := by
      change e • B a b = 0
      rw [← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero]
    let liftB (a : H) : H →+ C := (B a).codRestrict C (killed a)
    let f₁ := liftB x
    have cle : Nat.card C ≤ e := by
      rw [← IsAddCyclic.exponent_eq_card]
      apply Nat.le_of_dvd (by omega)
      apply AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr
      intro c
      apply Subtype.ext
      exact c.property
    have rge : e ≤ Nat.card f₁.range := by
      rw [← IsAddCyclic.exponent_eq_card]
      have hd : e ∣ AddMonoid.exponent f₁.range := by
        rw [← hx, addOrderOf_dvd_iff_nsmul_eq_zero]
        apply hn
        intro b
        rw [map_nsmul, AddMonoidHom.nsmul_apply]
        let c : f₁.range := ⟨f₁ b, ⟨b, rfl⟩⟩
        exact congrArg (fun v : f₁.range => ((v : C) : ZMod N))
          (AddMonoid.exponent_nsmul_eq_zero c)
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite) hd
    have hr : f₁.range = ⊤ := by
      apply SetLike.ext'
      apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      rw [Set.ncard_univ, ← Nat.card_coe_set_eq]
      exact cle.trans rge
    have hc : Nat.card C = e := by
      rw [hr, AddSubgroup.card_top] at rge
      exact le_antisymm cle rge
    obtain ⟨t, ht⟩ := IsAddCyclic.exists_generator (α := C)
    obtain ⟨y, hy⟩ := AddMonoidHom.range_eq_top.mp hr t
    let f := f₁.prod (liftB y)
    have values (a b : C) : ∃ w : H, f w = (a, b) ∧
        ∀ z : f.ker, B (z : H) w = 0 := by
      obtain ⟨i, hi⟩ := ht a
      obtain ⟨j, hj⟩ := ht b
      have hi' := congrArg (fun c : C => (c : ZMod N)) hi
      have hj' := congrArg (fun c : C => (c : ZMod N)) hj
      have hxy : B x y = (t : ZMod N) := congrArg (fun c : C => (c : ZMod N)) hy
      refine ⟨i • y - j • x, ?_, ?_⟩
      · apply Prod.ext <;> apply Subtype.ext
        · change B x (i • y - j • x) = (a : ZMod N)
          simpa [map_sub, map_zsmul, ha, hxy] using hi'
        · change B y (i • y - j • x) = (b : ZMod N)
          have hyx : B y x = -(t : ZMod N) := by rw [skew y x, hxy]
          simpa [map_sub, map_zsmul, ha, hyx] using hj'
      · intro z
        have hz : f (z : H) = 0 := z.property
        have hz₁ : B x z = 0 := congrArg (fun p : C × C => (p.1 : ZMod N)) hz
        have hz₂ : B y z = 0 := congrArg (fun p : C × C => (p.2 : ZMod N)) hz
        have hzx : B z x = 0 := by rw [skew, hz₁, neg_zero]
        have hzy : B z y = 0 := by rw [skew, hz₂, neg_zero]
        simp [map_sub, map_zsmul, hzx, hzy]
    have hf : Function.Surjective f := by
      rintro ⟨a, b⟩
      obtain ⟨w, hw, _⟩ := values a b
      exact ⟨w, hw⟩
    have hcard : Nat.card f.ker * (e * e) = m := by
      have h := f.ker.card_mul_index
      rwa [AddSubgroup.index_ker, f.range_eq_top_of_surjective hf, AddSubgroup.card_top,
        Nat.card_prod, hc, hm] at h
    have hlt : Nat.card f.ker < m := by
      have hp : 0 < Nat.card f.ker := Nat.card_pos
      have hee : 1 < e * e := by nlinarith
      nlinarith
    let B' := (B.comp f.ker.subtype).compl₂ f.ker.subtype
    have hn' (z : f.ker) (hz : ∀ w, B' z w = 0) : z = 0 := by
      apply Subtype.ext
      apply hn
      intro w
      obtain ⟨v, hv, hvz⟩ := values (f w).1 (f w).2
      have hv' : f v = f w := hv
      have hk : w - v ∈ f.ker := by change f (w - v) = 0; rw [map_sub, hv', sub_self]
      have hzero : B (z : H) (w - v) = 0 := hz ⟨w - v, hk⟩
      rwa [map_sub, hvz z, sub_zero] at hzero
    obtain ⟨r, hr⟩ := ih _ hlt f.ker rfl B' (fun z => ha z) hn'
    exact ⟨r * e, by rw [← hcard, hr]; ac_rfl⟩

theorem factor (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p ∣ d) → IsSquare (p ^ (N.factorization p))) :
    ∃ k m : ℕ, 1 ≤ k ∧ 1 ≤ m ∧ k ∣ 2 * d ∧ N = k * m ^ 2 := by
  let a := N.factorization.mapRange (· % 2) rfl
  let b := N.factorization.mapRange (· / 2) rfl
  have ha : a ≤ N.factorization := fun p => Nat.mod_le _ _
  have hb : b ≤ N.factorization := fun p => Nat.div_le_self _ _
  have hn : N ≠ 0 := by omega
  have hd' : 2 * d ≠ 0 := by omega
  let k := a.prod (· ^ ·)
  let m := b.prod (· ^ ·)
  have hk := Nat.prod_pow_dvd_of_le_factorization ha
  have hm := Nat.prod_pow_dvd_of_le_factorization hb
  have hk0 : k ≠ 0 := fun hz => hn (by simpa [k, hz] using hk)
  have hm0 : m ≠ 0 := fun hz => hn (by simpa [m, hz] using hm)
  have hka : k.factorization = a := Nat.factorization_prod_pow_eq_self_of_le_factorization ha
  have hmb : m.factorization = b := Nat.factorization_prod_pow_eq_self_of_le_factorization hb
  refine ⟨k, m, by omega, by omega, ?_, ?_⟩
  · rw [← Nat.factorization_le_iff_dvd hk0 hd', hka]
    intro p
    change N.factorization p % 2 ≤ (2 * d).factorization p
    by_cases hp : p ∈ N.primeFactors
    · have hprime := Nat.prime_of_mem_primeFactors hp
      by_cases hdiv : p ∣ 2 * d
      · have := hprime.factorization_pos_of_dvd hd' hdiv
        omega
      · have hp2 : p ≠ 2 := fun e => hdiv (e ▸ dvd_mul_right 2 d)
        have hpd : ¬ p ∣ d := fun hpd => hdiv (dvd_mul_of_dvd_right hpd 2)
        obtain ⟨r, hr⟩ := h p hprime hp2 hpd
        have he : N.factorization p = 2 * r.factorization p :=
          Nat.exponent_eq_exponent_mul_factorization_of_prime_pow_eq_base_pow
            hprime (a := r) (by simpa only [pow_two] using hr)
        omega
    · have hz : N.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]
  · apply Nat.eq_of_factorization_eq hn (mul_ne_zero hk0 (pow_ne_zero _ hm0))
    intro p
    rw [Nat.factorization_mul hk0 (pow_ne_zero _ hm0), Nat.factorization_pow, hka, hmb,
      Finsupp.add_apply, Finsupp.smul_apply]
    change N.factorization p = N.factorization p % 2 + 2 * (N.factorization p / 2)
    omega

end OMA.P_mo_53996

theorem OMA.solution : type_of% @OMA.S_mo_53996.main := by
  constructor
  · intro H _ _ N _ _ B ha hn
    exact OMA.P_mo_53996.pairing N _ H Nat.card_eq_fintype_card B ha hn
  · exact OMA.P_mo_53996.factor
