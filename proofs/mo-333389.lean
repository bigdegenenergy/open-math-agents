import OMAStatements.S_mo_333389
import Mathlib.Algebra.Order.Ring.Int

open OMA.S_mo_333389

namespace OMA.P_mo_333389

lemma sum_single (D : IntDomain) (f : Nat → D.carrier) (j : Nat)
    (hz : ∀ i, i ≠ j → f i = D.zero) (n : Nat) :
    finSum D f n = if j < n then f j else D.zero := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    rw [finSum, ih]
    by_cases e : n = j
    · subst n
      simp [D.zero_add]
    · rw [hz n e, D.add_zero]
      have h : j < n + 1 ↔ j < n := by omega
      simp only [h]

lemma highest (D : IntDomain) (p : Poly D) (h0 : p.coeff 0 ≠ D.zero)
    (b : Nat) (hb : ∀ i, b < i → p.coeff i = D.zero) :
    ∃ j, p.coeff j ≠ D.zero ∧ ∀ i, j < i → p.coeff i = D.zero := by
  induction b with
  | zero => exact ⟨0, h0, hb⟩
  | succ b ih =>
    letI := D.decZero (p.coeff b.succ)
    by_cases h : p.coeff b.succ = D.zero
    · apply ih
      intro i hi
      by_cases e : i = b.succ
      · simpa [e] using h
      · exact hb i (by omega)
    · exact ⟨b.succ, h, hb⟩

lemma unit_coeff (D : IntDomain) (u : Poly D) (hu : IsPolyUnit D u) :
    u.coeff 0 ≠ D.zero ∧ ∀ i : Nat, 0 < i → u.coeff i = D.zero := by
  obtain ⟨v, hv⟩ := hu
  have h0 := hv 0
  change D.add D.zero (D.mul (u.coeff 0) (v.coeff 0)) = D.one at h0
  rw [D.zero_add] at h0
  have hu0 : u.coeff 0 ≠ D.zero := by
    intro h
    rw [h, D.zero_mul] at h0
    exact D.one_ne_zero h0.symm
  have hv0 : v.coeff 0 ≠ D.zero := by
    intro h
    rw [h, D.mul_zero] at h0
    exact D.one_ne_zero h0.symm
  obtain ⟨j, hj, hju⟩ := highest D u hu0 u.bound u.coeff_gt
  obtain ⟨k, hk, hkv⟩ := highest D v hv0 v.bound v.coeff_gt
  refine ⟨hu0, ?_⟩
  intro i hi
  apply hju i
  by_contra h
  have hs : 0 < j + k := by omega
  have he := hv (j + k)
  change finSum D (fun a => D.mul (u.coeff a) (v.coeff (j + k - a)))
    (j + k + 1) = (polyConst D D.one).coeff (j + k) at he
  rw [sum_single D _ j (by
    intro a ha
    by_cases hja : j < a
    · rw [hju a hja, D.zero_mul]
    · rw [hkv (j + k - a) (by omega), D.mul_zero]),
    if_pos (by omega), show j + k - j = k by omega,
    (polyConst D D.one).coeff_gt (j + k) hs] at he
  exact (D.mul_eq_zero _ _ he).elim hj hk

lemma const_mul (D : IntDomain) (a : D.carrier) (p : Poly D) (i : Nat) :
    (polyMul D (polyConst D a) p).coeff i = D.mul a (p.coeff i) := by
  change finSum D (fun j => D.mul ((polyConst D a).coeff j) (p.coeff (i - j)))
    (i + 1) = D.mul a (p.coeff i)
  rw [sum_single D _ 0 (by
    intro j hj
    rw [(polyConst D a).coeff_gt j (show 0 < j by omega), D.zero_mul]),
    if_pos (Nat.zero_lt_succ i)]
  rfl

lemma const_pow (D : IntDomain) (a : D.carrier) (n i : Nat) :
    (polyPow D (polyConst D a) n).coeff i = (polyConst D (domPow D a n)).coeff i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polyPow, domPow, const_mul, ih]
    cases i with
    | zero => rfl
    | succ i => exact D.mul_zero a

end OMA.P_mo_333389

open OMA.P_mo_333389

theorem OMA.solution : type_of% @OMA.S_mo_333389.main := by
  refine ⟨?_, ?_, unit_coeff, ?_, ?_⟩
  · intro G H Q X P f
    constructor
    · exact ⟨fun ⟨g, hg⟩ => ⟨fun x => ⟨g x, hg x⟩⟩,
        fun ⟨g⟩ => ⟨fun x => (g x).val, fun x => (g x).property⟩⟩
    · intro f1 f2 h1 h2 x
      obtain ⟨h, hh⟩ := (P.pi_eq_iff _ _).mp ((h1 x).trans (h2 x).symm)
      refine ⟨h, hh, fun h' hh' => P.incl_inj _ _ ?_⟩
      have e := congrArg (G.mul (G.inv (f1 x))) (hh'.trans hh.symm)
      simpa only [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] using e
  · intro A B C E ha hc b
    obtain ⟨a, rfl⟩ := E.exact b (hc (E.q b))
    rw [ha a, E.iota_pt]
  · intro D n hinv hroot u hu
    obtain ⟨hu0, huz⟩ := unit_coeff D u hu
    obtain ⟨a, ha, ha0⟩ : ∃ a, domPow D a n = u.coeff 0 ∧ a ≠ D.zero := by
      cases n with
      | zero =>
        obtain ⟨r, hr⟩ := hroot _ hu0
        exact ⟨D.one, hr, D.one_ne_zero⟩
      | succ n =>
        obtain ⟨r, hr⟩ := hroot _ hu0
        refine ⟨r, hr, fun h => hu0 ?_⟩
        rw [← hr, domPow, h, D.zero_mul]
    obtain ⟨b, hb⟩ := hinv a ha0
    refine ⟨polyConst D a, ⟨polyConst D b, ?_⟩, ?_⟩
    · intro i
      rw [const_mul]
      cases i with
      | zero => exact hb
      | succ i => exact D.mul_zero a
    · intro i
      rw [const_pow, ha]
      cases i with
      | zero => rfl
      | succ i => exact (huz _ (Nat.zero_lt_succ i)).symm
  · intro L degL t ht n hn h
    obtain ⟨v, hv⟩ := h
    have hd : ∀ m : Nat, degL.deg (grpPow L v m) = (m : Int) * degL.deg v := by
      intro m
      induction m with
      | zero => simp [grpPow, degL.deg_one]
      | succ m ih => simp [grpPow, degL.deg_mul, ih, Nat.cast_succ, add_mul, add_comm]
    have hdiv : (n : Int) ∣ 1 := ⟨degL.deg v, by rw [← hd n, hv, ht]⟩
    have hle := Int.le_of_dvd (by decide : (0 : Int) < 1) hdiv
    omega
