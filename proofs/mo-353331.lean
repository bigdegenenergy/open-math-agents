import OMAStatements.S_mo_353331

open OMA.S_mo_353331
open Set Ordinal Cardinal Order

namespace OMA.P_mo_353331

abbrev W := {a : Ordinal.{0} // a < omega1}

theorem succ_lt_w {a : Ordinal.{0}} (h : a < omega1) : succ a < omega1 :=
  (isSuccLimit_omega 1).succ_lt h

theorem nat_lt_w (n : ℕ) : (n : Ordinal.{0}) < omega1 :=
  (natCast_lt_omega0 n).trans omega0_lt_omega_one

theorem cof_w : omega1.cof = Cardinal.aleph.{0} 1 := cof_omega_one

theorem climb (F : W → W) (hF : ∀ x, x < F x) (a : W) :
    ∃ b : W, a < b ∧ ∀ g : Ordinal.{0}, g < b.val → ∃ x : W, g < x.val ∧ F x < b := by
  let s : ℕ → W := Nat.rec a (fun _ x => F x)
  let b : Ordinal.{0} := ⨆ n, (s n).val
  have hb : b < omega1 := Ordinal.iSup_lt_of_lt_cof
    (by rw [cof_w, mk_nat]; exact aleph0_lt_aleph_one) (fun n => (s n).2)
  have hs (n : ℕ) : (s n).val < b :=
    (show (s n).val < (s (n + 1)).val from hF (s n)).trans_le (Ordinal.le_iSup (fun i => (s i).val) (n + 1))
  refine ⟨⟨b, hb⟩, hs 0, fun g hg => ?_⟩
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp (show g < b from hg)
  exact ⟨s n, hn, hs (n + 1)⟩

theorem tail (a : Ordinal.{0}) (ha : a < omega1) : IsClub (Ioo a omega1) := by
  refine ⟨fun _ h => h.2, fun b hb => ?_, fun b hb h _ => ?_⟩
  · exact ⟨succ (max a b), ⟨(le_max_left a b).trans_lt (lt_succ _),
      succ_lt_w (max_lt ha hb)⟩, (le_max_right a b).trans_lt (lt_succ _)⟩
  · obtain ⟨c, hc, hcb⟩ := h
    exact ⟨hc.1.trans hcb, hb⟩

theorem clubs (C : ℕ → Set Ordinal.{0}) (h : ∀ n, IsClub (C n)) :
    IsClub (⋂ n, C n) := by
  classical
  choose f hf hlt using fun (x : W) n => (h n).2.1 x x.2
  let F (x : W) : W := ⟨⨆ n, f x n + 1, Ordinal.iSup_add_one_lt_of_lt_cof
    (by rw [cof_w, mk_nat]; exact aleph0_lt_aleph_one) (fun n => (h n).1 _ (hf x n))⟩
  have hbound (x : W) (n : ℕ) : f x n < (F x : Ordinal.{0}) :=
    Ordinal.lt_iSup_add_one (f x) n
  refine ⟨fun _ hx => (h 0).1 _ (mem_iInter.mp hx 0), fun a ha => ?_,
    fun b hb hne hco => mem_iInter.mpr fun n => (h n).2.2 b hb ?_ ?_⟩
  · obtain ⟨b, hab, hco⟩ := climb F (fun x => (hlt x 0).trans (hbound x 0)) ⟨a, ha⟩
    have hp (n : ℕ) (g : Ordinal.{0}) (hg : g < b.val) :
        ∃ z ∈ C n, g < z ∧ z < b.val := by
      obtain ⟨x, hx, hxb⟩ := hco g hg
      exact ⟨f x n, hf x n, hx.trans (hlt x n), (hbound x n).trans hxb⟩
    exact ⟨b, mem_iInter.mpr fun n => (h n).2.2 b b.2
      (let ⟨z, hz, _, hzb⟩ := hp n a hab; ⟨z, hz, hzb⟩) (hp n), hab⟩
  · obtain ⟨z, hz, hzb⟩ := hne
    exact ⟨z, mem_iInter.mp hz n, hzb⟩
  · intro g hg
    obtain ⟨z, hz, hgz, hzb⟩ := hco g hg
    exact ⟨z, mem_iInter.mp hz n, hgz, hzb⟩

theorem inter_club {C D : Set Ordinal.{0}} (hC : IsClub C) (hD : IsClub D) :
    IsClub (C ∩ D) := by
  have h := clubs (fun n => if n = 0 then C else D) (fun n => by split <;> assumption)
  convert h using 1
  ext x
  simp only [mem_inter_iff, mem_iInter]
  exact ⟨fun hx n => by split <;> tauto, fun hx => ⟨by simpa using hx 0, by simpa using hx 1⟩⟩

theorem pair_exists : Nonempty (W × W ↪ W) := by
  apply (Cardinal.le_def _ _).mp
  have hw : #W = Cardinal.aleph.{1} 1 := by
    change #(Iio omega1) = _
    rw [Cardinal.mk_Iio_ordinal, card_omega, lift_aleph]
    simp
  rw [mk_prod, Cardinal.lift_id, hw, mul_eq_left (aleph0_le_aleph _) le_rfl (aleph_pos _).ne']

theorem close_pair (P : W → W → W) :
    IsClub {a | a < omega1 ∧ ∀ x y : W, x.val < a → y.val < a → (P x y).val < a} := by
  let p (a : W) (i : Iio a.val × Iio a.val) :=
    (P ⟨i.1, (show i.1.val < a.val from i.1.2).trans a.2⟩ ⟨i.2, (show i.2.val < a.val from i.2.2).trans a.2⟩).val
  have hs (a : W) : (⨆ i, p a i + 1) < omega1 := by
    apply Ordinal.lift_iSup_add_one_lt_of_lt_cof _ (fun i => (P _ _).2)
    have hc : #(Iio a.val) ≤ Cardinal.aleph0.{1} := by
      rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0]
      exact lt_aleph_one_iff.mp (lt_omega_iff_card_lt.mp a.2)
    rw [Cardinal.lift_uzero, ← lift_cof, cof_w, lift_aleph, Ordinal.lift_one]
    rw [mk_prod, Cardinal.lift_id]
    calc
      _ ≤ Cardinal.aleph0.{1} * Cardinal.aleph0.{1} := mul_le_mul' hc hc
      _ = Cardinal.aleph0.{1} := aleph0_mul_aleph0
      _ < _ := aleph0_lt_aleph_one
  let F (a : W) : W := ⟨max (succ a.val) (⨆ i, p a i + 1), max_lt (succ_lt_w a.2) (hs a)⟩
  refine ⟨fun _ h => h.1, fun a ha => ?_, fun a ha _ hco => ⟨ha, ?_⟩⟩
  · obtain ⟨b, hab, hb⟩ := climb F
      (fun x => (lt_succ x.val).trans_le (le_max_left _ _)) ⟨a, ha⟩
    refine ⟨b, ⟨b.2, fun x y hx hy => ?_⟩, hab⟩
    obtain ⟨c, hc, hcb⟩ := hb _ (max_lt hx hy)
    let i : Iio c.val × Iio c.val :=
      (⟨x, (le_max_left _ _).trans_lt hc⟩, ⟨y, (le_max_right _ _).trans_lt hc⟩)
    exact (Ordinal.lt_iSup_add_one (p c) i).trans_le (le_max_right _ _) |>.trans hcb
  · intro x y hx hy
    obtain ⟨c, hc, hxc, hca⟩ := hco _ (max_lt hx hy)
    exact (hc.2 x y ((le_max_left _ _).trans_lt hxc)
      ((le_max_right _ _).trans_lt hxc)).trans hca

def encode (p : W × W ↪ W) (R : W → W → Prop) : Set Ordinal.{0} :=
  {a | ∃ x y, R x y ∧ (p (x, y)).val = a}

theorem mem_code (p : W × W ↪ W) (R : W → W → Prop) (x y : W) :
    (p (x, y)).val ∈ encode p R ↔ R x y := by
  refine ⟨?_, fun h => ⟨x, y, h, rfl⟩⟩
  rintro ⟨u, v, huv, he⟩
  have he' := p.injective (Subtype.ext he)
  cases Prod.mk.inj he' with
  | intro h₁ h₂ => simpa [h₁, h₂] using huv

theorem code_subset (p : W × W ↪ W) (R : W → W → Prop) :
    encode p R ⊆ Iio omega1 := by
  rintro _ ⟨x, y, _, rfl⟩
  exact (p (x, y)).2

theorem ch (hd : Diamond) : Cardinal.continuum.{0} = Cardinal.aleph.{0} 1 := by
  classical
  obtain ⟨A, _, hA⟩ := hd
  let U (s : Set ℕ) := (fun n : ℕ => (n : Ordinal.{0})) '' s
  have hg (s : Set ℕ) : ∃ a : omega1.ToType,
      ∀ n, n ∈ s ↔ (n : Ordinal.{0}) ∈ A (Ordinal.ToType.toOrd a).val := by
    obtain ⟨b, hb, _, he⟩ := hA (U s) (by rintro _ ⟨n, _, rfl⟩; exact nat_lt_w n)
      _ (tail Ordinal.omega0 omega0_lt_omega_one)
    refine ⟨Ordinal.ToType.mk ⟨b, hb.2⟩, fun n => ?_⟩
    change n ∈ s ↔ (n : Ordinal.{0}) ∈ A (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨b, hb.2⟩)).val
    rw [OrderIso.symm_apply_apply, ← he]
    constructor
    · exact fun hn => ⟨⟨n, hn, rfl⟩, (natCast_lt_omega0 n).trans hb.1⟩
    · rintro ⟨⟨m, hm, hmn⟩, _⟩
      rwa [show m = n from Nat.cast_injective hmn] at hm
  choose a ha using hg
  have hinj : Function.Injective a := by
    intro s t he
    ext n
    rw [ha s n, he, ← ha t n]
  have hle := Cardinal.mk_le_of_injective hinj
  rw [mk_set_nat, mk_toType, card_omega] at hle
  exact hle.antisymm aleph_one_le_continuum

theorem minus_to_diamond (p : W × W ↪ W) (hd : DiamondMinus) : Diamond := by
  classical
  obtain ⟨B, _, hB⟩ := hd
  let A (n : ℕ) (a : Ordinal.{0}) : Set Ordinal.{0} :=
    {x | x < a ∧ ∃ hx : x < omega1, (p (⟨n, nat_lt_w n⟩, ⟨x, hx⟩)).val ∈ B a n}
  by_contra hn
  have hf (n : ℕ) : ∃ X : Set Ordinal.{0}, X ⊆ Iio omega1 ∧
      ∃ C : Set Ordinal.{0}, IsClub C ∧ ∀ a ∈ C, X ∩ Iio a ≠ A n a := by
    have hbad : ¬ ∀ X : Set Ordinal.{0}, X ⊆ Iio omega1 →
        IsStationary {a | a < omega1 ∧ X ∩ Iio a = A n a} :=
      fun h => hn ⟨A n, fun _ _ _ hx => hx.1, h⟩
    unfold IsStationary at hbad
    push_neg at hbad
    obtain ⟨X, hX, C, hC, he⟩ := hbad
    exact ⟨X, hX, C, hC, fun a ha h => he a ha ⟨hC.1 a ha, h⟩⟩
  choose X hX C hC he using hf
  let R (x y : W) := ∃ n : ℕ, x.val = n ∧ y.val ∈ X n
  have hc := inter_club (clubs C hC)
    (inter_club (tail Ordinal.omega0 omega0_lt_omega_one) (close_pair (fun x y => p (x, y))))
  obtain ⟨a, ⟨haC, haT, haP⟩, ha, n, hn'⟩ := hB (encode p R) (code_subset p R) _ hc
  apply he n a (mem_iInter.mp haC n)
  ext x
  constructor
  · rintro ⟨hx, hxa⟩
    refine ⟨hxa, hX n hx, ?_⟩
    rw [← hn']
    exact ⟨(mem_code p R _ _).2 ⟨n, rfl, hx⟩,
      haP.2 _ _ ((natCast_lt_omega0 n).trans haT.1) hxa⟩
  · rintro ⟨hxa, hx, hm⟩
    rw [← hn'] at hm
    obtain ⟨m, hnm, hxm⟩ := (mem_code p R _ _).1 hm.1
    exact ⟨by rwa [← Nat.cast_injective hnm] at hxm, hxa⟩

theorem diamond_to_func (p : W × W ↪ W) (hd : Diamond) : DiamondFunc := by
  classical
  obtain ⟨A, _, hA⟩ := hd
  let Q (a : Ordinal.{0}) (x y : W) := y.val < a ∧ (p (x, y)).val ∈ A a
  refine ⟨fun a x => if hx : x < omega1 then
    if h : ∃ y, Q a ⟨x, hx⟩ y then (Classical.choose h).val else 0 else 0, ?_⟩
  intro f hf C hC
  let R (x y : W) := f x.val = y.val
  obtain ⟨a, ⟨haC, haP, haF⟩, ha, he⟩ :=
    hA (encode p R) (code_subset p R) _
      (inter_club hC (inter_club (close_pair (fun x y => p (x, y)))
        (close_pair (fun x _ => ⟨f x.val, hf _ x.2⟩))))
  refine ⟨a, haC, ha, fun x hxa => ?_⟩
  have hx := hxa.trans ha
  let u : W := ⟨x, hx⟩
  let v : W := ⟨f x, hf x hx⟩
  have hva : v.val < a := haF.2 u u hxa hxa
  have hq : ∃ y, Q a u y := ⟨v, hva, by
    rw [← he]
    exact ⟨(mem_code p R u v).2 rfl, haP.2 u v hxa hva⟩⟩
  simp only [dif_pos hx]
  change f x = (if h : ∃ y, Q a u y then (Classical.choose h).val else 0)
  rw [dif_pos hq]
  have hm := (Classical.choose_spec hq).2
  rw [← he] at hm
  exact (mem_code p R u (Classical.choose hq)).1 hm.1

theorem func_to_diamond (hd : DiamondFunc) : Diamond := by
  classical
  obtain ⟨G, hG⟩ := hd
  refine ⟨fun a => {x | x < a ∧ G a x = 1}, fun _ _ _ h => h.1, ?_⟩
  intro X _ C hC
  let f (x : Ordinal.{0}) := if x ∈ X then (1 : Ordinal.{0}) else 0
  have hf : ∀ x < omega1, f x < omega1 := fun x _ => by
    unfold f
    split
    · simpa using nat_lt_w 1
    · simpa using nat_lt_w 0
  obtain ⟨a, haC, ha, he⟩ := hG f hf C hC
  refine ⟨a, haC, ha, ?_⟩
  ext x
  by_cases hx : x < a
  · simp [hx, ← he x hx, f]
  · simp [hx]

end OMA.P_mo_353331

open OMA.P_mo_353331

theorem OMA.solution : type_of% @OMA.S_mo_353331.main := by
  obtain ⟨p⟩ := pair_exists
  refine ⟨tail, clubs, ch, ⟨?_, minus_to_diamond p⟩, ⟨diamond_to_func p, func_to_diamond⟩⟩
  rintro ⟨A, hA, h⟩
  refine ⟨fun a _ => A a, fun a ha _ => hA a ha, fun X hX C hC => ?_⟩
  obtain ⟨a, haC, ha, he⟩ := h X hX C hC
  exact ⟨a, haC, ha, 0, he⟩
