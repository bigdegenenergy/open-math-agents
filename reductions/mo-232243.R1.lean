import OMAStatements.S_mo_232243
import Mathlib

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_232243_R1
open OMA.S_mo_232243

/-- Degree-zero boundaries are detected by evaluation. -/
def H1 : Prop :=
  ∀ (K : FieldData) (A : AugAlg K) (z : Cobar0 K A),
    cobarEval A z = A.zero ↔ IsCobarBdry A z

/-- Powers are right ideals and multiplication adds the power indices. -/
def H2 : Prop :=
  ∀ (K : FieldData) (A : AugAlg K) (p q : Nat) (x y : A.Carrier),
    InAugPower A p x → InAugPower A q y → InAugPower A (p + q) (A.mul x y)

/-- The weighted multiplication admits the required connected grading over the two-element field. -/
def H3 : Prop :=
  ∃ (F2 : FieldData) (hF2 : F2.Carrier = Fin 2)
    (W : GradedConnectedAlg F2) (hW : W.Carrier = W5Carrier),
    (∀ x y : W.Carrier, cast hW (W.mul x y) = w5Mul (cast hW x) (cast hW y)) ∧
    (∀ x : W.Carrier, cast hF2 (W.aug x) = (cast hW x).1) ∧
    cast hW W.zero = (0, 0, 0, 0, 0) ∧
    (∀ x y : W.Carrier, cast hW (W.add x y) = cast hW x + cast hW y) ∧
    (∀ c x, cast hW (W.smul c x) =
      (cast hF2 c * (cast hW x).1, cast hF2 c * (cast hW x).2.1,
       cast hF2 c * (cast hW x).2.2.1, cast hF2 c * (cast hW x).2.2.2.1,
       cast hF2 c * (cast hW x).2.2.2.2))

/-- Squaring to zero gives smaller fibers for the weighted multiplication. -/
def H4 : Prop :=
  Fintype.card {a : W5Carrier // w5Mul a a = (0, 0, 0, 0, 0)} <
    Fintype.card {a : W5Carrier // grW5Mul a a = (0, 0, 0, 0, 0)}

section

private theorem add_zeroA {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.add x A.zero = x := by rw [A.add_comm, A.zero_add]

private theorem add_cancelA {K : FieldData} (A : AugAlg K) {a b c : A.Carrier}
    (h : A.add a b = A.add a c) : b = c := by
  have e := congrArg (A.add (A.neg a)) h
  simpa only [← A.add_assoc, A.add_comm (A.neg a) a, A.add_neg, A.zero_add] using e

private theorem add_left_commA {K : FieldData} (A : AugAlg K) (a b c : A.Carrier) :
    A.add a (A.add b c) = A.add b (A.add a c) := by
  rw [← A.add_assoc, A.add_comm a b, A.add_assoc]

private theorem neg_uniqueA {K : FieldData} (A : AugAlg K) {x y : A.Carrier}
    (h : A.add x y = A.zero) : y = A.neg x :=
  add_cancelA A (h.trans (A.add_neg x).symm)

private theorem zero_mulA {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.mul A.zero x = A.zero := by
  apply add_cancelA A (a := A.mul A.zero x)
  rw [← A.right_distrib, A.zero_add, add_zeroA]

private theorem mul_zeroA {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.mul x A.zero = A.zero := by
  apply add_cancelA A (a := A.mul x A.zero)
  rw [← A.left_distrib, A.zero_add, add_zeroA]

private theorem smul_zeroA {K : FieldData} (A : AugAlg K) (c : K.Carrier) :
    A.smul c A.zero = A.zero := by
  apply add_cancelA A (a := A.smul c A.zero)
  rw [← A.smul_add, A.zero_add, add_zeroA]

private theorem add_cancelK (K : FieldData) {a b c : K.Carrier}
    (h : K.add a b = K.add a c) : b = c := by
  have e := congrArg (K.add (K.neg a)) h
  simpa only [← K.add_assoc, K.add_comm (K.neg a) a, K.add_neg, K.zero_add] using e

private theorem mul_zeroK (K : FieldData) (x : K.Carrier) : K.mul x K.zero = K.zero := by
  apply add_cancelK K (a := K.mul x K.zero)
  rw [← K.left_distrib, K.zero_add, K.add_comm _ K.zero, K.zero_add]

private theorem aug_zeroA {K : FieldData} (A : AugAlg K) : A.aug A.zero = K.zero := by
  apply add_cancelK K (a := A.aug A.zero)
  rw [← A.aug_add, A.zero_add, K.add_comm _ K.zero, K.zero_add]

private theorem zero_smulA {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    A.smul K.zero x = A.zero := by
  apply add_cancelA A (a := A.smul K.zero x)
  rw [← A.add_smul, K.zero_add, add_zeroA]

private theorem augment_split {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    ∃ a : AugElem A, A.add (A.smul (A.aug x) A.one) a.val = x := by
  let u := A.smul (A.aug x) A.one
  have hu : A.aug u = A.aug x := by
    simp only [u, A.aug_smul, A.aug_one, K.mul_comm _ K.one, K.one_mul]
  have hn : A.aug (A.neg u) = K.neg (A.aug x) := by
    apply add_cancelK K (a := A.aug x)
    rw [← hu, ← A.aug_add, A.add_neg, aug_zeroA, hu, K.add_neg]
  refine ⟨⟨A.add (A.neg u) x, ?_⟩, ?_⟩
  · rw [A.aug_add, hn, K.add_comm, K.add_neg]
  · change A.add u (A.add (A.neg u) x) = x
    rw [← A.add_assoc, A.add_neg, A.zero_add]

private theorem eval_append {K : FieldData} (A : AugAlg K) (z w : Cobar0 K A) :
    cobarEval A (z ++ w) = A.add (cobarEval A z) (cobarEval A w) := by
  induction z with
  | nil => exact (A.zero_add _).symm
  | cons t z ih =>
    rcases t with ⟨c, v⟩
    simp only [List.cons_append, cobarEval, ih, A.add_assoc]

private theorem eval_left {K : FieldData} (A : AugAlg K) (a : AugElem A) (z : Cobar0 K A) :
    cobarEval A (z.map (fun t => (t.1, a :: t.2))) = A.mul a.val (cobarEval A z) := by
  induction z with
  | nil => exact (mul_zeroA A _).symm
  | cons t z ih =>
    rcases t with ⟨c, v⟩
    simp only [List.map_cons, cobarEval, wordProd, A.left_distrib, A.smul_mul_right, ih]

private theorem eval_scale {K : FieldData} (A : AugAlg K) (c : K.Carrier) (z : Cobar0 K A) :
    cobarEval A (z.map (fun t => (K.mul c t.1, t.2))) = A.smul c (cobarEval A z) := by
  induction z with
  | nil => exact (smul_zeroA A _).symm
  | cons t z ih =>
    rcases t with ⟨s, v⟩
    simp only [List.map_cons, cobarEval, A.smul_add, A.mul_smul, ih]

private theorem eval_surj {K : FieldData} (A : AugAlg K) (x : A.Carrier) :
    ∃ z : Cobar0 K A, cobarEval A z = x := by
  obtain ⟨a, ha⟩ := augment_split A x
  refine ⟨[(A.aug x, []), (K.one, [a])], ?_⟩
  simpa only [cobarEval, wordProd, A.one_smul, A.mul_one, add_zeroA] using ha

private theorem word_power {K : FieldData} (A : AugAlg K) (w : List (AugElem A))
    (p : Nat) (h : p ≤ w.length) : InAugPower A p (wordProd A w) := by
  induction w generalizing p with
  | nil =>
    have : p = 0 := Nat.eq_zero_of_le_zero h
    subst p
    exact .zero _
  | cons a w ih =>
    cases p with
    | zero => exact .zero _
    | succ p => exact .prod a.property (ih p (Nat.le_of_succ_le_succ h))

private theorem filt_equiv {K : FieldData} (A : AugAlg K) (p : Nat) (x : A.Carrier) :
    (∃ z : Cobar0 K A, InCobarFilt p z ∧ cobarEval A z = x) ↔ InAugPower A p x := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    induction z with
    | nil => exact .zero_elem _
    | cons t z ih =>
      rcases t with ⟨c, v⟩
      exact .add (.smul c (word_power A v p (hz _ (List.mem_cons_self ..))))
        (ih (fun t ht => hz t (List.mem_cons_of_mem _ ht)))
  · intro hx
    induction hx with
    | zero x =>
      obtain ⟨z, hz⟩ := eval_surj A x
      exact ⟨z, fun _ _ => Nat.zero_le _, hz⟩
    | zero_elem p => exact ⟨[], by simp [InCobarFilt], rfl⟩
    | @prod p a x ha _ ih =>
      obtain ⟨z, hz, hval⟩ := ih
      let b : AugElem A := ⟨a, ha⟩
      refine ⟨z.map (fun t => (t.1, b :: t.2)), ?_, ?_⟩
      · intro t ht
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
        exact Nat.succ_le_succ (hz s hs)
      · rw [eval_left, hval]
    | add _ _ ih ih' =>
      obtain ⟨z, hz, hval⟩ := ih
      obtain ⟨w, hw, hval'⟩ := ih'
      refine ⟨z ++ w, ?_, by rw [eval_append, hval, hval']⟩
      intro t ht
      exact (List.mem_append.mp ht).elim (hz t) (hw t)
    | smul c _ ih =>
      obtain ⟨z, hz, hval⟩ := ih
      refine ⟨z.map (fun t => (K.mul c t.1, t.2)), ?_, by rw [eval_scale, hval]⟩
      intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact hz s hs

private theorem graded_vanish {K : FieldData} (G : GradedConnectedAlg K)
    (p : Nat) (x : G.Carrier) (hx : InAugPower G.toAugAlg p x) :
    ∀ d, d < p → G.proj d x = G.zero := by
  have z (d : Nat) : G.proj d G.zero = G.zero := by
    apply add_cancelA G.toAugAlg (a := G.proj d G.zero)
    change G.add (G.proj d G.zero) (G.proj d G.zero) = G.add (G.proj d G.zero) G.zero
    rw [← G.proj_add, G.zero_add, add_zeroA]
  induction hx with
  | zero x => intro d hd; omega
  | zero_elem p => exact fun d _ => z d
  | @prod p a x ha _ ih =>
    rw [Nat.add_comm p 1]
    apply G.proj_mul_vanish 1 p
    · intro d hd
      have : d = 0 := by omega
      subst d
      rw [G.proj_zero_eq, ha, zero_smulA]
    · exact ih
  | add _ _ ih ih' => intro d hd; rw [G.proj_add, ih d hd, ih' d hd, G.zero_add]
  | smul c _ ih => intro d hd; rw [G.proj_smul, ih d hd, smul_zeroA]

private theorem diff_prod {K : FieldData} (A : AugAlg K) (a b c d : A.Carrier) :
    A.add (A.mul a c) (A.neg (A.mul b d)) =
      A.add (A.mul (A.add a (A.neg b)) c) (A.mul b (A.add c (A.neg d))) := by
  have hn := neg_uniqueA A (x := A.mul b c) (y := A.mul (A.neg b) c) (by
    rw [← A.right_distrib, A.add_neg, zero_mulA])
  have hn' := neg_uniqueA A (x := A.mul b d) (y := A.mul b (A.neg d)) (by
    rw [← A.left_distrib, A.add_neg, mul_zeroA])
  rw [A.right_distrib, A.left_distrib, hn, hn', A.add_assoc,
    add_left_commA A (A.neg (A.mul b c)), ← A.add_assoc (A.mul b c), A.add_neg, A.zero_add]

private theorem gr_absorb (a : W5Carrier) : grW5Mul (0, 0, 0, 0, 0) a = (0, 0, 0, 0, 0) := by
  rcases a with ⟨a, b, c, d, e⟩
  simp [grW5Mul]

private theorem not_mult_bij (h4 : H4) : ¬ ∃ f : W5Carrier → W5Carrier,
    (∀ a b, f a = f b → a = b) ∧ (∀ y, ∃ a, f a = y) ∧
    (∀ a b, f (w5Mul a b) = grW5Mul (f a) (f b)) := by
  rintro ⟨f, hi, hs, hm⟩
  have h0 : f (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) := by
    obtain ⟨a, ha⟩ := hs (0, 0, 0, 0, 0)
    have hz : ∀ b : W5Carrier, w5Mul b (0, 0, 0, 0, 0) = (0, 0, 0, 0, 0) := by
      rintro ⟨a, b, c, d, e⟩
      simp [w5Mul]
    simpa only [ha, gr_absorb, hz] using hm a (0, 0, 0, 0, 0)
  have he (a : W5Carrier) : w5Mul a a = (0, 0, 0, 0, 0) ↔
      grW5Mul (f a) (f a) = (0, 0, 0, 0, 0) := by
    exact ⟨fun h => (hm a a).symm.trans ((congrArg f h).trans h0),
      fun h => hi _ _ ((hm a a).trans (h.trans h0.symm))⟩
  let g : {a : W5Carrier // w5Mul a a = (0, 0, 0, 0, 0)} →
      {a : W5Carrier // grW5Mul a a = (0, 0, 0, 0, 0)} :=
    fun a => ⟨f a.val, (he _).mp a.property⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      exact Subtype.ext (hi _ _ (congrArg Subtype.val hab))
    · intro b
      obtain ⟨a, ha⟩ := hs b.val
      exact ⟨⟨a, (he a).mpr (ha.symm ▸ b.property)⟩, Subtype.ext ha⟩
  exact (Nat.ne_of_lt h4) (Fintype.card_congr (Equiv.ofBijective g hg))

private theorem weighted_witness (h3 : H3) (h4 : H4) :
    ∃ (F2 : FieldData) (hF2 : F2.Carrier = Fin 2)
       (W : GradedConnectedAlg F2) (hW : W.Carrier = W5Carrier),
      (∀ x y : W.Carrier, cast hW (W.mul x y) = w5Mul (cast hW x) (cast hW y)) ∧
      (∀ x : W.Carrier, cast hF2 (W.aug x) = (cast hW x).1) ∧
      (∃ x : W.Carrier,
        cast hW x = (0, 0, 1, 0, 0) ∧ InAugPower W.toAugAlg 1 x ∧
        ¬ InAugPower W.toAugAlg 2 x ∧ W.mul x x ≠ W.zero ∧
        InAugPower W.toAugAlg 3 (W.mul x x)) ∧
      (¬ ∃ f : W5Carrier → W5Carrier,
        (∀ a b, f a = f b → a = b) ∧ (∀ y, ∃ a, f a = y) ∧
        (∀ a b, f (w5Mul a b) = grW5Mul (f a) (f b))) := by
  obtain ⟨K, hk, W, hw, hm, ha, hz, hadd, hs⟩ := h3
  refine ⟨K, hk, W, hw, hm, ha, ?_, not_mult_bij h4⟩
  let x := cast hw.symm (0, 0, 1, 0, 0)
  let y := cast hw.symm (0, 1, 0, 0, 0)
  have hx : cast hw x = (0, 0, 1, 0, 0) := by simp [x]
  have hy : cast hw y = (0, 1, 0, 0, 0) := by simp [y]
  have hkz : cast hk K.zero = 0 := by rw [← aug_zeroA W.toAugAlg, ha, hz]
  have aug (a : W.Carrier) : W.aug a = K.zero ↔ (cast hw a).1 = 0 := by
    rw [← hkz, ← ha, cast_inj]
  have ax : W.aug x = K.zero := (aug x).mpr (congrArg Prod.fst hx)
  have ay : W.aug y = K.zero := (aug y).mpr (congrArg Prod.fst hy)
  have wx : cast hw (W.mul x x) = (0, 0, 0, 0, 1) := by rw [hm, hx]; decide
  have wy : cast hw (W.mul y (W.mul y y)) = (0, 0, 0, 0, 1) := by
    simp only [hm, hy]; decide
  have pow0 (p : Nat) (a : W.Carrier) (h : InAugPower W.toAugAlg p a) :
      (0 < p → (cast hw a).1 = 0) ∧ (1 < p → (cast hw a).2.2.1 = 0) := by
    induction h with
    | zero => exact ⟨by omega, by omega⟩
    | zero_elem => rw [show cast hw W.toAugAlg.zero = _ from hz]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    | @prod p a b hab _ ih =>
      have hza := (aug a).mp hab
      change (0 < p + 1 → (cast hw (W.mul a b)).1 = 0) ∧ _
      constructor
      · intro _
        rw [hm]
        change (cast hw a).1 * (cast hw b).1 = 0
        rw [hza, zero_mul]
      · intro hp
        change (cast hw (W.mul a b)).2.2.1 = 0
        rw [hm]
        change (cast hw a).1 * (cast hw b).2.2.1 + (cast hw a).2.2.1 * (cast hw b).1 = 0
        rw [hza, ih.1 (by omega), zero_mul, mul_zero, zero_add]
    | add _ _ ih ih' =>
      constructor <;> intro hp
      · change (cast hw (W.add _ _)).1 = 0
        rw [hadd]; change _ + _ = (0 : Fin 2)
        rw [ih.1 hp, ih'.1 hp, zero_add]
      · change (cast hw (W.add _ _)).2.2.1 = 0
        rw [hadd]; change _ + _ = (0 : Fin 2)
        rw [ih.2 hp, ih'.2 hp, zero_add]
    | smul c _ ih =>
      constructor <;> intro hp
      · change (cast hw (W.smul c _)).1 = 0
        rw [hs]; change _ * _ = (0 : Fin 2)
        rw [ih.1 hp, mul_zero]
      · change (cast hw (W.smul c _)).2.2.1 = 0
        rw [hs]; change _ * _ = (0 : Fin 2)
        rw [ih.2 hp, mul_zero]
  refine ⟨x, hx, ?_, ?_, ?_, ?_⟩
  · have h := InAugPower.prod ax (InAugPower.zero (A := W.toAugAlg) W.one)
    change InAugPower W.toAugAlg 1 (W.mul x W.one) at h
    rwa [W.mul_one] at h
  · intro h
    have e := (pow0 2 x h).2 (by decide)
    rw [hx] at e
    exact (by decide : (1 : Fin 2) ≠ 0) e
  · intro h
    rw [h, hz] at wx
    exact (by decide : ((0, 0, 0, 0, 0) : W5Carrier) ≠ (0, 0, 0, 0, 1)) wx
  · have eq : W.mul x x = W.mul y (W.mul y y) := by
      simpa using congrArg (cast hw.symm) (wx.trans wy.symm)
    rw [eq]
    have h := InAugPower.prod ay (InAugPower.zero (A := W.toAugAlg) W.one)
    change InAugPower W.toAugAlg 1 (W.mul y W.one) at h
    rw [W.mul_one] at h
    exact .prod ay (.prod ay h)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_232243.main := by
  intro h1 h2 h3 h4
  refine ⟨fun K A => ⟨eval_surj A, h1 K A, filt_equiv A⟩, ⟨?_, fun _ => graded_vanish⟩, weighted_witness h3 h4⟩
  intro K A
  refine ⟨?_, h2 K A, ?_⟩
  · intro p x hx
    obtain ⟨z, hz, hval⟩ := (filt_equiv A _ _).mpr hx
    exact (filt_equiv A _ _).mp ⟨z, fun t ht => Nat.le_of_succ_le (hz t ht), hval⟩
  · intro p q a b c d ha _ _ hd hab hcd
    rw [diff_prod]
    have h := h2 K A (p + 1) q _ _ hab (show InAugPower A q c from ‹InAugPower A q c›)
    have h' := h2 K A p (q + 1) _ _ (show InAugPower A p b from ‹InAugPower A p b›) hcd
    rw [show p + 1 + q = p + q + 1 by omega] at h
    exact .add h h'

end

end OMA.R_mo_232243_R1
