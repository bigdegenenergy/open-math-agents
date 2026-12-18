import OMAReductions.R_PartitionParity_zheng_odd_R3

/-!
Credit: @bigdegenenergy.

We sieve the progression by prime squares, and count reduced forms in slices
with fixed leading coefficient. The latter count bounds the number of
discriminants discarded for having too many reduced forms.
-/

open Finset

namespace OMA

private def slice (t : ℕ) (a : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  ({a} : Finset ℤ) ×ˢ (Icc (-a) a ×ˢ Icc 1 (9 * (t : ℤ)^2 / a))

private def box (t : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Icc 1 (3 * (t : ℤ))).biUnion (slice t)

private lemma mem_box {t D : ℕ} (hD : 0 < D) (hDt : D ≤ 24 * t^2)
    {z : ℤ × ℤ × ℤ} (hz : PartitionParity.IsReducedForm D z.1 z.2.1 z.2.2) :
    z ∈ box t := by
  rcases z with ⟨a,b,c⟩
  obtain ⟨he,hb,hc,_,_⟩ := hz
  change b^2 - 4*a*c = -(D : ℤ) at he
  change |b| ≤ a at hb
  change a ≤ c at hc
  obtain ⟨hbl,hbu⟩ := abs_le.mp hb
  have hD' : (0 : ℤ) < D := by exact_mod_cast hD
  have hDt' : (D : ℤ) ≤ 24 * (t : ℤ)^2 := by exact_mod_cast hDt
  have ha0 : 0 ≤ a := (abs_nonneg b).trans hb
  have ha : 0 < a := by
    by_contra hn
    have ea : a = 0 := by omega
    rw [ea] at he
    nlinarith [sq_nonneg b]
  have hs : b^2 ≤ a^2 := by
    nlinarith [mul_nonneg (show 0 ≤ a-b by omega) (show 0 ≤ a+b by omega)]
  have ha2 : 3*a^2 ≤ (D : ℤ) := by
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr hc)]
  have hat : a ≤ 3*(t : ℤ) := by
    by_contra hn
    have hpos : 0 ≤ a - 3*(t : ℤ) := by omega
    have ht0 : 0 ≤ (t : ℤ) := by positivity
    nlinarith [mul_nonneg hpos (show 0 ≤ a + 3*(t : ℤ) by omega)]
  have hac : c*a ≤ 9*(t : ℤ)^2 := by
    nlinarith
  apply mem_biUnion.mpr
  refine ⟨a, mem_Icc.mpr ⟨by omega,hat⟩, ?_⟩
  simp only [slice, mem_product, mem_singleton, mem_Icc, true_and]
  exact ⟨⟨hbl,hbu⟩, by omega, (Int.le_ediv_iff_mul_le ha).2 hac⟩

private lemma slice_card (t : ℕ) {a : ℤ} (ha : 1 ≤ a) :
    (slice t a).card ≤ 27*t^2 := by
  have hq : 0 ≤ 9*(t : ℤ)^2 / a := Int.ediv_nonneg (by positivity) (by omega)
  have hm : (9*(t : ℤ)^2 / a)*a ≤ 9*(t : ℤ)^2 :=
    Int.ediv_mul_le _ (by omega)
  simp only [slice, card_product, card_singleton, one_mul, Int.card_Icc]
  have hb : a + 1 - -a = 2*a+1 := by ring
  rw [hb]
  simp only [add_sub_cancel_right]
  have hh : (2*a+1)*(9*(t : ℤ)^2/a) ≤ 27*(t : ℤ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) hq]
  have hb0 : 0 ≤ 2*a+1 := by omega
  exact_mod_cast (show (((2*a+1).toNat * (9*(t : ℤ)^2/a).toNat : ℕ) : ℤ) ≤
    27*(t : ℤ)^2 by simpa only [Nat.cast_mul, Int.toNat_of_nonneg hb0,
      Int.toNat_of_nonneg hq] using hh)

private lemma box_card (t : ℕ) : (box t).card ≤ 81*t^3 := by
  unfold box
  have h := card_biUnion_le_card_mul (Icc 1 (3 * (t : ℤ))) (slice t) (27*t^2)
    (fun a ha => slice_card t (mem_Icc.mp ha).1)
  have hc : (Icc 1 (3 * (t : ℤ))).card = 3*t := by
    simp only [Int.card_Icc, add_sub_cancel_right]
    omega
  rw [hc] at h
  convert h using 1 <;> ring

private def formSet (D : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {z | PartitionParity.IsReducedForm D z.1 z.2.1 z.2.2}

private noncomputable def forms (t D : ℕ) : Finset (ℤ × ℤ × ℤ) := by
  classical
  exact (box t).filter (· ∈ formSet D)

private lemma forms_card {t D : ℕ} (hD : 0 < D) (hDt : D ≤ 24*t^2) :
    (forms t D).card = (formSet D).ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext z
  simp only [forms, mem_coe, mem_filter]
  exact ⟨And.right, fun hz => ⟨mem_box hD hDt hz,hz⟩⟩

private lemma sum_forms_le (t : ℕ) (s : Finset ℕ) :
    (∑ D ∈ s, (forms t D).card) ≤ 81*t^3 := by
  classical
  rw [← card_biUnion (s := s) (t := forms t)]
  · refine le_trans (card_le_card ?_) (box_card t)
    intro z hz
    obtain ⟨D,_,h⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp h).1
  · intro D _ E _ hne
    refine disjoint_left.mpr fun z hD hE => hne ?_
    have eD := ((mem_filter.mp hD).2 : z ∈ formSet D)
    have eE := ((mem_filter.mp hE).2 : z ∈ formSet E)
    have h1 := eD.1
    have h2 := eE.1
    omega

private def prog (t : ℕ) : Finset ℕ :=
  (range (t^2)).image (fun n => 24*n+23)

private lemma prog_card (t : ℕ) : (prog t).card = t^2 := by
  rw [prog, card_image_of_injective, card_range]
  intro a b h
  dsimp at h
  omega

private lemma mem_prog {t D : ℕ} (h : D ∈ prog t) :
    0 < D ∧ D ≤ 24*t^2 ∧ D % 24 = 23 := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp h
  have := mem_range.mp hn
  omega

private lemma sq_mod24 {p : ℕ} (h2 : p % 2 ≠ 0) (h3 : p % 3 ≠ 0) :
    p^2 % 24 = 1 := by
  have h := Nat.mod_lt p (by decide : 0 < 24)
  have h2' : p % 24 % 2 ≠ 0 := by omega
  have h3' : p % 24 % 3 ≠ 0 := by omega
  rw [pow_two, Nat.mul_mod]
  generalize p % 24 = r at h h2' h3' ⊢
  interval_cases r <;> (try norm_num at h2') <;> (try norm_num at h3') <;> decide

private def pSlice (t p : ℕ) : Finset ℕ := (prog t).filter (fun D => p^2 ∣ D)

private lemma slice_quot {t p D : ℕ} (hp : 0 < p) (h : D ∈ pSlice t p) :
    D = p^2 * (D / p^2) ∧ (D / p^2) % 24 = 23 ∧ p^2 * (D / p^2 / 24) ≤ t^2 := by
  obtain ⟨hD,hd⟩ := mem_filter.mp h
  obtain ⟨_,hle,hmod⟩ := mem_prog hD
  have he : p^2 * (D / p^2) = D := Nat.mul_div_cancel' hd
  have hpmod (k : ℕ) (hk : k = 2 ∨ k = 3) : p % k ≠ 0 := by
    intro hz
    have hpp : p ∣ p^2 := by simpa [pow_two] using (dvd_mul_right p p : p ∣ p*p)
    have hkd : k ∣ D := (Nat.dvd_iff_mod_eq_zero.mpr hz).trans (hpp.trans hd)
    rcases hk with rfl | rfl <;> have := Nat.dvd_iff_mod_eq_zero.mp hkd <;> omega
  have hqmod : (D / p^2) % 24 = 23 := by
    rwa [← he, Nat.mul_mod, sq_mod24 (hpmod 2 (Or.inl rfl)) (hpmod 3 (Or.inr rfl)),
      one_mul, Nat.mod_mod] at hmod
  refine ⟨he.symm,hqmod,?_⟩
  have hdiv := Nat.div_add_mod (D / p^2) 24
  have hk : 24*(D / p^2 / 24) ≤ D / p^2 := by omega
  have hm := Nat.mul_le_mul_left (p^2) hk
  rw [he, ← Nat.mul_assoc, Nat.mul_comm (p^2) 24, Nat.mul_assoc] at hm
  omega

private lemma pSlice_card (t p : ℕ) (hp : 0 < p) :
    (pSlice t p).card ≤ t^2 / p^2 + 1 := by
  rw [← card_range (t^2 / p^2 + 1)]
  refine card_le_card_of_injOn (fun D => D / p^2 / 24) (fun D hD => ?_) ?_
  · apply mem_range.mpr
    have h := (slice_quot hp hD).2.2
    rw [Nat.mul_comm] at h
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by positivity)).mpr h)
  · intro D hD E hE h
    obtain ⟨heD,hmD,_⟩ := slice_quot hp hD
    obtain ⟨heE,hmE,_⟩ := slice_quot hp hE
    change D / p^2 / 24 = E / p^2 / 24 at h
    have hq : D / p^2 = E / p^2 := by
      have h1 := Nat.div_add_mod (D / p^2) 24
      have h2 := Nat.div_add_mod (E / p^2) 24
      omega
    exact heD.trans ((congrArg (p^2 * ·) hq).trans heE.symm)

private lemma pSlice_rat (t k : ℕ) :
    ((pSlice t (k+5)).card : ℚ) ≤ (t : ℚ)^2 *
      (1/((k : ℚ)+4) - 1/((k : ℚ)+5)) + 1 := by
  have h := pSlice_card t (k+5) (by omega)
  have h' : ((pSlice t (k+5)).card : ℚ) ≤ ((t^2 / (k+5)^2 : ℕ) : ℚ) + 1 := by
    exact_mod_cast h
  refine h'.trans (add_le_add_left ?_ 1)
  have hprod : (t^2 / (k+5)^2) * (k+5)^2 ≤ t^2 := Nat.div_mul_le_self _ _
  have hp : (0:ℚ) < (k:ℚ)+5 := by positivity
  have hq : (0:ℚ) < (k:ℚ)+4 := by positivity
  calc
    ((t^2 / (k+5)^2 : ℕ) : ℚ) ≤ (t:ℚ)^2 / ((k:ℚ)+5)^2 := by
      apply (le_div_iff₀ (by positivity)).2
      exact_mod_cast hprod
    _ ≤ (t:ℚ)^2 * (1/((k:ℚ)+4) - 1/((k:ℚ)+5)) := by
      have hr : 1/((k:ℚ)+4) - 1/((k:ℚ)+5) = 1/(((k:ℚ)+4)*((k:ℚ)+5)) := by
        field_simp
        <;> ring
      rw [hr, mul_one_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith

private lemma telescope (N : ℕ) :
    (∑ k ∈ range N, (1 / ((k : ℚ)+4) - 1 / ((k : ℚ)+5))) =
      1/4 - 1/((N:ℚ)+4) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, show (N:ℚ)+1+4 = (N:ℚ)+5 by ring]
    ring

private noncomputable def sfProg (t : ℕ) : Finset ℕ := by
  classical
  exact (prog t).filter Squarefree

private lemma nonsq_cover {t D : ℕ} (hD : D ∈ prog t) (hs : ¬ Squarefree D) :
    D ∈ (range (5*t)).biUnion (fun k => pSlice t (k+5)) := by
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hpd⟩ := hs
  obtain ⟨hpos,hle,hmod⟩ := mem_prog hD
  have hpd' : p^2 ∣ D := by simpa [pow_two] using hpd
  have hp5 : 5 ≤ p := by
    have h2 : p ≠ 2 := fun h => by
      subst p
      have h : 2 ∣ D := (show 2 ∣ 2^2 by decide).trans hpd'
      have := Nat.dvd_iff_mod_eq_zero.mp h
      omega
    have h3 : p ≠ 3 := fun h => by
      subst p
      have h : 3 ∣ D := (show 3 ∣ 3^2 by decide).trans hpd'
      have := Nat.dvd_iff_mod_eq_zero.mp h
      omega
    have h4 : p ≠ 4 := by
      rintro rfl
      exact (by decide : ¬ Nat.Prime 4) hp
    have := hp.two_le
    omega
  have hpt : p ≤ 5*t := by
    have h := (Nat.le_of_dvd hpos hpd').trans hle
    by_contra hn
    have hm := Nat.mul_le_mul (show 5*t ≤ p by omega) (show 5*t ≤ p by omega)
    have ht : t ≠ 0 := by rintro rfl; simp at hle; omega
    nlinarith
  refine mem_biUnion.mpr ⟨p-5, mem_range.mpr (by omega), ?_⟩
  rw [show p-5+5 = p by omega]
  exact mem_filter.mpr ⟨hD,hpd'⟩

private lemma sfProg_card (t : ℕ) (ht : 10 ≤ t) : t^2 ≤ 4*(sfProg t).card := by
  classical
  let bad := (prog t).filter (fun D => ¬ Squarefree D)
  have hsplit : (sfProg t).card + bad.card = t^2 := by
    dsimp only [sfProg, bad]
    rw [card_filter_add_card_filter_not, prog_card]
  have hle : (bad.card : ℚ) ≤ (t:ℚ)^2/4 + 5*t := by
    calc
      (bad.card : ℚ) ≤ ((range (5*t)).biUnion (fun k => pSlice t (k+5))).card := by
        exact_mod_cast (card_le_card (fun D hD =>
          nonsq_cover (mem_filter.mp hD).1 (mem_filter.mp hD).2) : bad.card ≤ _)
      _ ≤ ∑ k ∈ range (5*t), ((pSlice t (k+5)).card : ℚ) := by
        exact_mod_cast (card_biUnion_le (s := range (5*t)) (t := fun k => pSlice t (k+5)))
      _ ≤ ∑ k ∈ range (5*t), ((t:ℚ)^2 * (1/((k:ℚ)+4) - 1/((k:ℚ)+5)) + 1) :=
        sum_le_sum (fun k _ => pSlice_rat t k)
      _ ≤ (t:ℚ)^2/4 + 5*t := by
        rw [sum_add_distrib, ← mul_sum, telescope]
        simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, mul_one]
        have hnon : 0 ≤ (t:ℚ)^2 * (1/(5*(t:ℚ)+4)) := by positivity
        nlinarith
  have hs' : ((sfProg t).card : ℚ) + bad.card = (t:ℚ)^2 := by exact_mod_cast hsplit
  have ht' : (10:ℚ) ≤ t := by exact_mod_cast ht
  have hh : (t:ℚ)^2 ≤ 4*((sfProg t).card : ℚ) := by
    nlinarith [mul_nonneg (show (0:ℚ) ≤ t by positivity) (sub_nonneg.mpr ht')]
  exact_mod_cast hh

end OMA

open OMA in
theorem OMA.solution : OMA.R_PartitionParity_zheng_odd_R3.H2 := by
  classical
  intro t ht
  by_cases ht10 : 10 ≤ t
  · let S := sfProg t
    let good := S.filter (fun D => (formSet D).ncard ≤ 60000*t)
    let bad := S.filter (fun D => ¬ (formSet D).ncard ≤ 60000*t)
    have hsplit : good.card + bad.card = S.card := card_filter_add_card_filter_not _
    have hbad : bad.card * (60000*t) ≤ 81*t^3 := by
      calc
        bad.card * (60000*t) = ∑ D ∈ bad, (60000*t) := by simp [sum_const, nsmul_eq_mul]
        _ ≤ ∑ D ∈ bad, (forms t D).card := by
          apply sum_le_sum
          intro D hD
          obtain ⟨hS,hh⟩ := mem_filter.mp hD
          have hP : D ∈ prog t := (mem_filter.mp hS).1
          obtain ⟨hP0,hPle,_⟩ := mem_prog hP
          rw [forms_card hP0 hPle]
          exact le_of_lt (lt_of_not_ge hh)
        _ ≤ _ := sum_forms_le t bad
    have hbad' : 60000*bad.card ≤ 81*t^2 := by
      have hh : (60000*bad.card)*t ≤ (81*t^2)*t := by
        convert hbad using 1 <;> ring
      exact Nat.le_of_mul_le_mul_right hh ht
    have hS : t^2 ≤ 4*S.card := sfProg_card t ht10
    refine ⟨good, by omega, ?_⟩
    intro D hD
    obtain ⟨hS,hgood⟩ := mem_filter.mp hD
    obtain ⟨hP,hsf⟩ := mem_filter.mp hS
    obtain ⟨_,hle,hm⟩ := mem_prog hP
    exact ⟨hle,hm,hsf,hgood⟩
  · refine ⟨{23}, ?_, ?_⟩
    · have hh : t ≤ 9 := by omega
      have hh' := Nat.mul_le_mul hh hh
      simp only [card_singleton]
      nlinarith
    · intro D hD
      simp only [mem_singleton] at hD
      subst D
      have h23 : Squarefree (23 : ℕ) := (by decide : Nat.Prime 23).squarefree
      have hh : (formSet 23).ncard ≤ 81 := by
        rw [← forms_card (t := 1) (D := 23) (by decide) (by decide)]
        exact (card_filter_le _ _).trans (box_card 1)
      refine ⟨by nlinarith, by decide, h23, ?_⟩
      change (formSet 23).ncard ≤ 60000*t
      omega

