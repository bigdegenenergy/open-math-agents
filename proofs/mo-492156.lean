import OMAStatements.S_mo_492156

open OMA.S_mo_492156
open Cardinal

namespace OMA.P_mo_492156

universe u

variable {infiniteOnly : Bool}


/-! We express the obstruction to transferring suitability by a graph in the source
structure. A suitable model supplies a trace that meets every constraint in that graph. -/

abbrev Z := ZFSet.{u}

def TransitiveSet (T : Set Z.{u}) : Prop :=
  ∀ ⦃a b⦄, a ∈ b → b ∈ T → a ∈ T

def Covered (κ : Cardinal.{u + 1}) (X : Set Z.{u}) : Prop :=
  ∃ T : Set Z.{u}, TransitiveSet T ∧ X ⊆ T ∧ Cardinal.mk T < κ

theorem covered_mono {κ : Cardinal.{u + 1}} {X Y : Set Z.{u}}
    (h : Covered κ Y) (hXY : X ⊆ Y) : Covered κ X := by
  obtain ⟨T, ht, hYT, hc⟩ := h
  exact ⟨T, ht, hXY.trans hYT, hc⟩

theorem covered_union {κ : Cardinal.{u + 1}} {X Y : Set Z.{u}}
    (hκ : ℵ₀ ≤ κ) (hX : Covered κ X) (hY : Covered κ Y) : Covered κ (X ∪ Y) := by
  obtain ⟨T, ht, hXT, htc⟩ := hX
  obtain ⟨U, hu, hYU, huc⟩ := hY
  refine ⟨T ∪ U, ?_, Set.union_subset_union hXT hYU,
    (Cardinal.mk_union_le T U).trans_lt (add_lt_of_lt hκ htc huc)⟩
  intro a b hab hb
  exact hb.elim (fun h => Or.inl (ht hab h)) (fun h => Or.inr (hu hab h))

theorem covered_adjoin {κ : Cardinal.{u + 1}} {X Y : Set Z.{u}}
    (hκ : ℵ₀ ≤ κ) (hX : Covered κ X) (hY : Cardinal.mk Y < κ)
    (hsub : ∀ b ∈ Y, (b : Set Z.{u}) ⊆ X) : Covered κ (X ∪ Y) := by
  obtain ⟨T, ht, hXT, hc⟩ := hX
  refine ⟨T ∪ Y, ?_, Set.union_subset_union hXT le_rfl,
    (Cardinal.mk_union_le T Y).trans_lt (add_lt_of_lt hκ hc hY)⟩
  intro a b hab hb
  exact hb.elim (fun h => Or.inl (ht hab h)) (fun h => Or.inl (hXT (hsub b h hab)))

theorem covered_range {κ : Cardinal.{u + 1}} {X : Set Z.{u}}
    {ι : Type (u + 1)} (hκ : ℵ₀ ≤ κ) (hi : Cardinal.mk ι < κ)
    (hX : Covered κ X) (f : ι → Z.{u}) (hf : ∀ i, (f i : Set Z.{u}) ⊆ X) :
    Covered κ (X ∪ Set.range f) :=
  covered_adjoin hκ hX (mk_range_le.trans_lt hi) (by rintro _ ⟨i, rfl⟩; exact hf i)

theorem covered_pairs {κ : Cardinal.{u + 1}} {X : Set Z.{u}}
    {ι : Type (u + 1)} (hκ : ℵ₀ ≤ κ) (hi : Cardinal.mk ι < κ)
    (hX : Covered κ X) (f g : ι → Z.{u}) (hf : ∀ i, f i ∈ X) (hg : ∀ i, g i ∈ X) :
    Covered κ (Set.range fun i => ZFSet.pair (f i) (g i)) := by
  have h1 := covered_range hκ hi hX (fun i => ({f i} : Z.{u})) (by
    intro i a ha
    exact (ZFSet.mem_singleton.mp ha).symm ▸ hf i)
  have h2 := covered_range hκ hi h1 (fun i => ({f i, g i} : Z.{u})) (by
    intro i a ha
    exact Or.inl ((ZFSet.mem_pair.mp ha).elim (fun h => h.symm ▸ hf i) (fun h => h.symm ▸ hg i)))
  exact covered_mono (covered_range hκ hi h2 (fun i => ZFSet.pair (f i) (g i)) (by
    intro i a ha
    rcases ZFSet.mem_pair.mp ha with h | h
    · exact Or.inl (Or.inr ⟨i, h.symm⟩)
    · exact Or.inr ⟨i, h.symm⟩)) Set.subset_union_right

theorem covered_H {κ : Cardinal.{u}} {X : Set Z.{u}}
    (h : Covered (lift.{u + 1} κ) X) : X ⊆ H κ := by
  obtain ⟨T, ht, hXT, hc⟩ := h
  intro x hx
  exact ⟨T, ht, hXT hx, hc⟩

theorem H_covered {κ : Cardinal.{u}} {x : Z.{u}} (hx : x ∈ H κ) :
    Covered (lift.{u + 1} κ) {x} := by
  obtain ⟨T, ht, hxt, hc⟩ := hx
  exact ⟨T, ht, Set.singleton_subset_iff.mpr hxt, hc⟩

theorem H_trans (κ : Cardinal.{u}) : TransitiveSet (H κ) := by
  intro a b hab hb
  obtain ⟨T, ht, hbt, hc⟩ := hb
  exact ⟨T, ht, ht hab hbt, hc⟩

theorem covered_depth {κ : Cardinal.{u + 1}} {X Y : Set Z.{u}}
    (h : Covered κ X) (hXY : ∀ a ∈ Y, ∃ b ∈ X, a ∈ b) : Covered κ Y := by
  obtain ⟨T, ht, hXT, hc⟩ := h
  refine ⟨T, ht, ?_, hc⟩
  intro a ha
  obtain ⟨b, hb, hab⟩ := hXY a ha
  exact ht hab (hXT hb)

theorem covered_subset_mem {κ : Cardinal.{u}} {X : Set Z.{u}}
    (hκ : ℵ₀ < κ) (hX : Covered (lift.{u + 1} κ) X) {x : Z.{u}}
    (hx : (x : Set Z.{u}) ⊆ X) : x ∈ H κ := by
  have hk : ℵ₀ < lift.{u + 1} κ := by simpa using hκ
  apply covered_H (covered_adjoin hk.le hX (by rw [Cardinal.mk_singleton]; exact one_lt_aleph0.trans hk) ?_)
    (Set.mem_union_right _ (Set.mem_singleton x))
  intro b hb
  rwa [Set.mem_singleton_iff.mp hb]

theorem H_mono {κ θ : Cardinal.{u}} (h : κ ≤ θ) : H κ ⊆ H θ := by
  intro x hx
  obtain ⟨T, ht, hxt, hc⟩ := hx
  exact ⟨T, ht, hxt, hc.trans_le (lift_le.mpr h)⟩

theorem H_eventually (x : Z.{u}) : ∃ θ : Cardinal.{u}, x ∈ H θ := by
  obtain ⟨α, hα⟩ := ZFSet.exists_mem_vonNeumann x
  refine ⟨Order.succ (ZFSet.vonNeumann α).card, (ZFSet.vonNeumann α : Set Z.{u}),
    fun a b hab hb => (ZFSet.isTransitive_vonNeumann α).mem_trans hab hb, hα, ?_⟩
  change Cardinal.mk ↥(ZFSet.vonNeumann α) < _
  rw [ZFSet.cardinalMk_coe_sort, lift_lt]
  exact Order.lt_succ _

theorem mem_countableSubsets {s μ : Z.{u}} :
    s ∈ countableSubsets μ infiniteOnly ↔
      s ⊆ μ ∧ (s : Set Z.{u}).Countable ∧ (infiniteOnly = true → (s : Set Z.{u}).Infinite) := by
  simp [countableSubsets, ZFSet.mem_sep, ZFSet.mem_powerset]

theorem union_countableSubsets {μ : Z.{u}}
    (hC : (countableSubsets μ infiniteOnly : Set Z.{u}).Nonempty) :
    ZFSet.sUnion (countableSubsets μ infiniteOnly) = μ := by
  obtain ⟨a, ha⟩ := hC
  obtain ⟨haμ, hac, hai⟩ := mem_countableSubsets.mp ha
  ext x
  rw [ZFSet.mem_sUnion]
  refine ⟨fun ⟨s, hs, hx⟩ => (mem_countableSubsets.mp hs).1 hx, fun hx => ?_⟩
  refine ⟨insert x a, mem_countableSubsets.mpr ⟨?_, ?_, ?_⟩, ZFSet.mem_insert _ _⟩
  · intro y hy
    exact (ZFSet.mem_insert_iff.mp hy).elim (fun h => h ▸ hx) (fun h => haμ h)
  · rw [ZFSet.coe_insert]
    exact hac.insert x
  · intro hi
    rw [ZFSet.coe_insert]
    exact (hai hi).mono (Set.subset_insert _ _)

theorem mem_mu_of_S {κ : Cardinal.{u}} {μ : Z.{u}}
    (hκ : ℵ₀ < κ) (hS : countableSubsets μ infiniteOnly ∈ H κ)
    (hC : (countableSubsets μ infiniteOnly : Set Z.{u}).Nonempty) : μ ∈ H κ := by
  have hc : Covered (lift.{u + 1} κ) (μ : Set Z.{u}) :=
    covered_depth (covered_depth (H_covered hS)
      (fun _ ha => ⟨_, Set.mem_singleton _, ha⟩))
      (fun _ ha => ZFSet.mem_sUnion.mp ((union_countableSubsets hC).symm ▸ ha))
  exact covered_subset_mem hκ hc (fun _ hx => hx)

theorem large_index_finset {α : Type (u + 1)} {κ : Cardinal.{u + 1}}
    (hκ : ℵ₀ < κ) (ha : Cardinal.mk α < κ) : Cardinal.mk (Finset α) < κ := by
  let ι := ULift.{u + 1} ℕ ⊕ α
  have hι : Cardinal.mk ι < κ := by
    rw [mk_sum]
    simpa [ι] using add_lt_of_lt hκ.le hκ ha
  let e : α ↪ ι := ⟨Sum.inr, Sum.inr_injective⟩
  haveI : Infinite ι := Infinite.of_injective Sum.inl Sum.inl_injective
  exact (Cardinal.mk_le_of_injective (Finset.map_injective e)).trans_lt
    ((mk_finset_of_infinite ι).symm ▸ hι)

def Form.bound : Form → ℕ
  | .bot => 0
  | .eq i j | .mem i j => max i j + 1
  | .family i => i + 1
  | .and p q | .imp p q => max (Form.bound p) (Form.bound q)
  | .all i p | .ex i p => max (i + 1) (Form.bound p)

theorem eval_congr {D E : Set Z.{u}} (p : Form) {v w : ℕ → Z.{u}}
    (h : ∀ i < Form.bound p, v i = w i) : p.eval D E v ↔ p.eval D E w := by
  induction p generalizing v w with
  | bot => rfl
  | eq i j | mem i j =>
      simp only [Form.bound] at h
      simp only [Form.eval, h i (by omega), h j (by omega)]
  | family i =>
      simp only [Form.bound] at h
      simp only [Form.eval, h i (by omega)]
  | and p q hp hq | imp p q hp hq =>
      simp only [Form.bound] at h
      simp only [Form.eval, hp (fun i hi => h i (by omega)), hq (fun i hi => h i (by omega))]
  | all i p hp | ex i p hp =>
      have he (a : Z.{u}) : p.eval D E (Function.update v i a) ↔
          p.eval D E (Function.update w i a) := by
        apply hp
        intro j hj
        by_cases hij : j = i
        · subst j
          simp
        · simp [Function.update_of_ne hij, h j (by simp only [Form.bound]; omega)]
      simp only [Form.eval, he]

noncomputable def extend (b : Z.{u}) {n : ℕ} (v : Fin n → Z.{u}) (i : ℕ) : Z.{u} :=
  if h : i < n then v ⟨i, h⟩ else b

noncomputable def witness (D E : Set Z.{u}) (b : Z.{u}) (p : Form) (i : ℕ)
    (v : Fin (Form.bound p) → Z.{u}) : Z.{u} := by
  classical
  exact if h : ∃ a ∈ D, p.eval D E (Function.update (extend b v) i a) then
    h.choose
  else b

noncomputable def hullStep (D E : Set Z.{u}) (b : Z.{u}) (X : Set Z.{u}) : Set Z.{u} :=
  X ∪ ⋃ (p : Form) (i : ℕ), Set.range fun v : Fin (Form.bound p) → X =>
    witness D E b p i (Subtype.val ∘ v)

theorem hullStep_mono {D E : Set Z.{u}} {b : Z.{u}} {X Y : Set Z.{u}}
    (h : X ⊆ Y) : hullStep D E b X ⊆ hullStep D E b Y := by
  rintro a (ha | ha)
  · exact Or.inl (h ha)
  · simp only [Set.mem_iUnion, Set.mem_range] at ha ⊢
    obtain ⟨p, i, v, rfl⟩ := ha
    exact Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr
      ⟨i, ⟨fun j => ⟨(v j).val, h (v j).property⟩, rfl⟩⟩⟩)

noncomputable def hullStage (D E : Set Z.{u}) (b : Z.{u}) (X : Set Z.{u}) : ℕ → Set Z.{u}
  | 0 => X
  | n + 1 => hullStep D E b (hullStage D E b X n)

noncomputable def hull (D E : Set Z.{u}) (b : Z.{u}) (X : Set Z.{u}) : Set Z.{u} :=
  ⋃ n, hullStage D E b (insert b X) n

theorem stage_mono (D E : Set Z.{u}) (b : Z.{u}) (X : Set Z.{u}) :
    Monotone (hullStage D E b X) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

theorem subset_hull {D E : Set Z.{u}} {b : Z.{u}} {X : Set Z.{u}} :
    insert b X ⊆ hull D E b X := Set.subset_iUnion (hullStage D E b (insert b X)) 0

theorem hull_mono {D E : Set Z.{u}} {b : Z.{u}} {X Y : Set Z.{u}}
    (h : X ⊆ Y) : hull D E b X ⊆ hull D E b Y := by
  apply Set.iUnion_mono
  intro n
  induction n with
  | zero => exact Set.insert_subset_insert h
  | succ n ih => exact hullStep_mono ih

theorem hull_countable {D E : Set Z.{u}} {b : Z.{u}} {X : Set Z.{u}}
    (hX : X.Countable) : (hull D E b X).Countable := by
  apply Set.countable_iUnion
  intro n
  induction n with
  | zero => exact Set.Countable.insert b hX
  | succ n ih =>
    letI : Countable (hullStage D E b (insert b X) n) := ih
    exact ih.union (Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_range _)

theorem hull_elem {D E : Set Z.{u}} {b : Z.{u}} {X : Set Z.{u}}
    (hb : b ∈ D) (hX : X ⊆ D) : Elem D E (hull D E b X) := by
  classical
  have hsubset (n : ℕ) : hullStage D E b (insert b X) n ⊆ D := by
    induction n with
    | zero => exact Set.insert_subset hb hX
    | succ n ih =>
      intro a ha
      rcases ha with ha | ha
      · exact ih ha
      · simp only [Set.mem_iUnion, Set.mem_range] at ha
        obtain ⟨p, i, v, rfl⟩ := ha
        unfold witness
        split
        · exact ‹∃ a ∈ D, _›.choose_spec.1
        · exact hb
  refine ⟨Set.iUnion_subset hsubset, ⟨b, subset_hull (Set.mem_insert _ _)⟩, ?_⟩
  intro p i v hv hex
  have hi (j : Fin (Form.bound p)) : ∃ n, v j ∈ hullStage D E b (insert b X) n :=
    Set.mem_iUnion.mp (hv j)
  choose n hn using hi
  let m := Finset.univ.sup n
  have hm (j : Fin (Form.bound p)) : v j ∈ hullStage D E b (insert b X) m :=
    stage_mono D E b (insert b X) (Finset.le_sup (f := n) (Finset.mem_univ j)) (hn j)
  let t : Fin (Form.bound p) → hullStage D E b (insert b X) m := fun j => ⟨v j, hm j⟩
  have he (z : Z.{u}) : p.eval D E (Function.update (extend b (Subtype.val ∘ t)) i z) ↔
      p.eval D E (Function.update v i z) := by
    apply eval_congr
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · simp [Function.update_of_ne hji, extend, hj, t]
  have hw : ∃ a ∈ D, p.eval D E (Function.update (extend b (Subtype.val ∘ t)) i a) := by
    obtain ⟨a, ha, ha'⟩ := hex
    exact ⟨a, ha, (he a).mpr ha'⟩
  let a := witness D E b p i (Subtype.val ∘ t)
  refine ⟨a, Set.mem_iUnion.mpr ⟨m + 1, Or.inr ?_⟩, (he a).mp ?_⟩
  · simp only [Set.mem_iUnion, Set.mem_range]
    exact ⟨p, i, t, rfl⟩
  · simpa [a, witness, dif_pos hw] using hw.choose_spec.2

theorem H_empty {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) : (∅ : Z.{u}) ∈ H κ := by
  have h : ℵ₀ < lift.{u + 1} κ := by simpa using hκ
  refine ⟨{∅}, ?_, Set.mem_singleton _, ?_⟩
  · intro a b hab hb
    rw [Set.mem_singleton_iff] at hb
    exact (ZFSet.notMem_empty _ (hb ▸ hab)).elim
  · simpa using one_lt_aleph0.trans h

theorem H_insert {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {a b : Z.{u}}
    (ha : a ∈ H κ) (hb : b ∈ H κ) : insert a b ∈ H κ := by
  have h : ℵ₀ ≤ lift.{u + 1} κ := by simpa using hκ.le
  apply covered_subset_mem hκ
    (covered_union h (H_covered ha) (covered_depth (H_covered hb)
      (fun _ hx => ⟨b, Set.mem_singleton _, hx⟩)))
  intro x hx
  change x ∈ (insert a b : Z.{u}) at hx
  exact (ZFSet.mem_insert_iff.mp hx).elim Or.inl Or.inr

def numeral : ℕ → Z.{u}
  | 0 => ∅
  | n + 1 => insert (numeral n) (numeral n)

theorem mem_numeral {a : Z.{u}} {n : ℕ} :
    a ∈ numeral n ↔ ∃ j < n, numeral j = a := by
  induction n with
  | zero => simp [numeral, ZFSet.notMem_empty]
  | succ n ih =>
      rw [numeral, ZFSet.mem_insert_iff, ih]
      constructor
      · rintro (rfl | ⟨j, hj, he⟩)
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
        · exact ⟨j, by omega, he⟩
      · rintro ⟨j, hj, he⟩
        by_cases e : j = n
        · exact Or.inl (e ▸ he).symm
        · exact Or.inr ⟨j, by omega, he⟩

theorem numeral_injective : Function.Injective (numeral : ℕ → Z.{u}) := by
  intro a b h
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact False.elim (ZFSet.mem_irrefl _ (h ▸ mem_numeral.mpr ⟨a, hab, h⟩))
  · rfl
  · exact False.elim (ZFSet.mem_irrefl _ (h.symm ▸ mem_numeral.mpr ⟨b, hba, h.symm⟩))

noncomputable def omegaSet : Z.{u} := ZFSet.range (numeral : ℕ → Z.{u})

theorem numerals_covered {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    Covered (lift.{u + 1} κ) (Set.range (numeral : ℕ → Z.{u})) := by
  have h : ℵ₀ < lift.{u + 1} κ := by simpa using hκ
  refine ⟨_, ?_, (fun _ hx => hx), ?_⟩
  · rintro a b hab ⟨n, rfl⟩
    obtain ⟨j, _, hj⟩ := mem_numeral.mp hab
    exact ⟨j, hj⟩
  · haveI : Countable (Set.range (numeral : ℕ → Z.{u})) := Set.countable_range _
    exact Cardinal.mk_le_aleph0.trans_lt h

theorem omega_H {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) : omegaSet.{u} ∈ H κ := by
  apply covered_subset_mem hκ (numerals_covered hκ)
  intro x hx
  exact ZFSet.mem_range.mp hx

@[simp]
theorem update_numerals (v : ℕ → Z.{u}) (i j : ℕ) (x : Z.{u}) :
    Function.update v i x j = if j = i then x else v j :=
  Function.update_apply v i x j

def negF (p : Form) : Form := .imp p .bot
def orF (p q : Form) : Form := .imp (negF p) q
def iffF (p q : Form) : Form := .and (.imp p q) (.imp q p)
def allIn (i j : ℕ) (p : Form) : Form := .all i (.imp (.mem i j) p)
def exIn (i j : ℕ) (p : Form) : Form := .ex i (.and (.mem i j) p)

theorem eval_neg {D E : Set Z.{u}} {v : ℕ → Z.{u}} {p : Form} :
    (negF p).eval D E v ↔ ¬ p.eval D E v := Iff.rfl

theorem eval_or {D E : Set Z.{u}} {v : ℕ → Z.{u}} {p q : Form} :
    (orF p q).eval D E v ↔ p.eval D E v ∨ q.eval D E v := by
  change (¬ p.eval D E v → q.eval D E v) ↔ _
  tauto

theorem eval_iff {D E : Set Z.{u}} {v : ℕ → Z.{u}} {p q : Form} :
    (iffF p q).eval D E v ↔ (p.eval D E v ↔ q.eval D E v) := by
  unfold iffF
  simp only [Form.eval, iff_def]

theorem eval_allIn {D E : Set Z.{u}} {v : ℕ → Z.{u}} {p : Form} {i j : ℕ}
    (h : j ≠ i) :
    (allIn i j p).eval D E v ↔
      ∀ x ∈ D, x ∈ v j → p.eval D E (Function.update v i x) := by
  simp [allIn, Form.eval, Function.update_of_ne h]

theorem eval_exIn {D E : Set Z.{u}} {v : ℕ → Z.{u}} {p : Form} {i j : ℕ}
    (h : j ≠ i) :
    (exIn i j p).eval D E v ↔
      ∃ x ∈ D, x ∈ v j ∧ p.eval D E (Function.update v i x) := by
  simp [exIn, Form.eval, Function.update_of_ne h]

def emptyF (c : ℕ) : Form := .all 30 (negF (.mem 30 c))
def subsetF (a b : ℕ) : Form := allIn 30 a (.mem 30 b)
def insertF (a b c : ℕ) : Form :=
  .all 30 (iffF (.mem 30 c) (orF (.eq 30 a) (.mem 30 b)))
def singleF (a c : ℕ) : Form := .all 30 (iffF (.mem 30 c) (.eq 30 a))
def doubleF (a b c : ℕ) : Form :=
  .all 30 (iffF (.mem 30 c) (orF (.eq 30 a) (.eq 30 b)))

theorem eval_emptyF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    {c : ℕ} (hc : c < 30) (hv : v c ∈ D) :
    (emptyF c).eval D E v ↔ v c = ∅ := by
  simp only [emptyF, Form.eval, eval_neg, Function.update_self,
    Function.update_of_ne (show c ≠ 30 by omega)]
  exact ⟨fun h => ZFSet.eq_empty _ |>.mpr (fun z hz => h z (ht hz hv) hz),
    fun h z _ => h ▸ ZFSet.notMem_empty z⟩

theorem eval_subsetF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    {a b : ℕ} (ha : a < 30) (hb : b < 30) (hv : v a ∈ D) :
    (subsetF a b).eval D E v ↔ v a ⊆ v b := by
  rw [subsetF, eval_allIn (by omega)]
  simp only [Form.eval, Function.update_self, Function.update_of_ne (show b ≠ 30 by omega)]
  exact ⟨fun h _ hx => h _ (ht hx hv) hx, fun h _ _ hx => h hx⟩

theorem eval_insertF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    {a b c : ℕ} (ha : a < 30) (hb : b < 30) (hc : c < 30)
    (hva : v a ∈ D) (hvb : v b ∈ D) (hvc : v c ∈ D) :
    (insertF a b c).eval D E v ↔ v c = insert (v a) (v b) := by
  simp only [insertF, Form.eval, eval_iff, eval_or, Function.update_self,
    Function.update_of_ne (show a ≠ 30 by omega),
    Function.update_of_ne (show b ≠ 30 by omega), Function.update_of_ne (show c ≠ 30 by omega)]
  constructor
  · intro h
    ext x
    rw [ZFSet.mem_insert_iff]
    refine ⟨fun hx => (h x (ht hx hvc)).mp hx, fun hx => (h x ?_).mpr hx⟩
    exact hx.elim (fun he => he ▸ hva) (fun hm => ht hm hvb)
  · intro h x _
    rw [h, ZFSet.mem_insert_iff]

theorem eval_singleF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    {a c : ℕ} (ha : a < 30) (hc : c < 30) (hva : v a ∈ D) (hvc : v c ∈ D) :
    (singleF a c).eval D E v ↔ v c = {v a} := by
  simp only [singleF, Form.eval, eval_iff, Function.update_self,
    Function.update_of_ne (show a ≠ 30 by omega), Function.update_of_ne (show c ≠ 30 by omega)]
  constructor
  · intro h
    ext x
    rw [ZFSet.mem_singleton]
    exact ⟨fun hx => (h x (ht hx hvc)).mp hx, fun hx => (h x (hx ▸ hva)).mpr hx⟩
  · intro h x _
    rw [h, ZFSet.mem_singleton]

theorem eval_doubleF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    {a b c : ℕ} (ha : a < 30) (hb : b < 30) (hc : c < 30)
    (hva : v a ∈ D) (hvb : v b ∈ D) (hvc : v c ∈ D) :
    (doubleF a b c).eval D E v ↔ v c = {v a, v b} := by
  simp only [doubleF, Form.eval, eval_iff, eval_or, Function.update_self,
    Function.update_of_ne (show a ≠ 30 by omega),
    Function.update_of_ne (show b ≠ 30 by omega), Function.update_of_ne (show c ≠ 30 by omega)]
  constructor
  · intro h
    ext x
    rw [ZFSet.mem_pair]
    exact ⟨fun hx => (h x (ht hx hvc)).mp hx,
      fun hx => (h x (hx.elim (fun he => he ▸ hva) (fun he => he ▸ hvb))).mpr hx⟩
  · intro h x _
    rw [h, ZFSet.mem_pair]

def pairF (a b c : ℕ) : Form :=
  exIn 28 c (exIn 29 c (.and (singleF a 28) (.and (doubleF a b 29) (doubleF 28 29 c))))

theorem eval_pairF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    {a b c : ℕ} (ha : a < 28) (hb : b < 28) (hc : c < 28)
    (hva : v a ∈ D) (hvb : v b ∈ D) (hvc : v c ∈ D) :
    (pairF a b c).eval D E v ↔ v c = ZFSet.pair (v a) (v b) := by
  simp (disch := omega) only [pairF, eval_exIn, Form.eval, Function.update_self, Function.update_of_ne]
  have hup (i : ℕ) (hi : i < 28) (x y : Z.{u}) :
      Function.update (Function.update v 28 x) 29 y i = v i := by
    simp (disch := omega) only [Function.update_of_ne]
  constructor
  · rintro ⟨x, hxd, _, y, hyd, _, hx, hy, hxy⟩
    rw [eval_singleF ht (by omega) (by omega)
      (by rwa [hup a ha]) (by simpa using hxd)] at hx
    rw [eval_doubleF ht (by omega) (by omega) (by omega)
      (by rwa [hup a ha]) (by rwa [hup b hb]) (by simpa using hyd)] at hy
    rw [eval_doubleF ht (by omega) (by omega) (by omega)
      (by simpa using hxd) (by simpa using hyd) (by rwa [hup c hc])] at hxy
    have hx' : x = {v a} := by simpa [hup, ha] using hx
    have hy' : y = {v a, v b} := by simpa [hup, ha, hb] using hy
    simpa [hup, hc, hx', hy', ZFSet.pair] using hxy
  · intro h
    have hx : ({v a} : Z.{u}) ∈ v c := by rw [h, ZFSet.pair]; simp
    have hy : ({v a, v b} : Z.{u}) ∈ v c := by rw [h, ZFSet.pair]; simp
    have hxd := ht hx hvc
    have hyd := ht hy hvc
    refine ⟨_, hxd, hx, _, hyd, hy, ?_, ?_, ?_⟩
    · apply (eval_singleF ht (by omega) (by omega)
        (by rwa [hup a ha]) (by simpa using hxd)).mpr
      simp [hup, ha]
    · apply (eval_doubleF ht (by omega) (by omega) (by omega)
        (by rwa [hup a ha]) (by rwa [hup b hb]) (by simpa using hyd)).mpr
      simp [hup, ha, hb]
    · apply (eval_doubleF ht (by omega) (by omega) (by omega)
        (by simpa using hxd) (by simpa using hyd) (by rwa [hup c hc])).mpr
      simpa [hup, hc, ZFSet.pair] using h

theorem pair_components {D : Set Z.{u}} (ht : TransitiveSet D) {a b : Z.{u}}
    (hp : ZFSet.pair a b ∈ D) : a ∈ D ∧ b ∈ D := by
  have hab : ({a, b} : Z.{u}) ∈ D := ht (by simp [ZFSet.pair]) hp
  exact ⟨ht (by simp) hab, ht (by simp) hab⟩

def pairMemF (a b g : ℕ) : Form := exIn 27 g (pairF a b 27)

theorem eval_pairMemF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    {a b g : ℕ} (ha : a < 27) (hb : b < 27) (hg : g < 27)
    (hva : v a ∈ D) (hvb : v b ∈ D) (hvg : v g ∈ D) :
    (pairMemF a b g).eval D E v ↔ ZFSet.pair (v a) (v b) ∈ v g := by
  rw [pairMemF, eval_exIn (by omega)]
  have h (p : Z.{u}) (hp : p ∈ D) :
      (pairF a b 27).eval D E (Function.update v 27 p) ↔ p = ZFSet.pair (v a) (v b) := by
    rw [eval_pairF ht (by omega) (by omega) (by omega)
      (by simpa (disch := omega) only [Function.update_of_ne] using hva)
      (by simpa (disch := omega) only [Function.update_of_ne] using hvb)
      (by simpa using hp)]
    simp (disch := omega) only [Function.update_self, Function.update_of_ne]
  exact ⟨by rintro ⟨p, hp, hg', hp'⟩; exact (h p hp).mp hp' ▸ hg',
    fun hp => ⟨_, ht hp hvg, hp, (h _ (ht hp hvg)).mpr rfl⟩⟩

def entry (g n s y : Z.{u}) : Prop := ZFSet.pair (ZFSet.pair n s) y ∈ g

def entryF (g n s y : ℕ) : Form := exIn 26 g (Form.ex 25
  (.and (pairF n s 25) (pairF 25 y 26)))

theorem entry_components {D : Set Z.{u}} (ht : TransitiveSet D) {g n s y : Z.{u}}
    (hg : g ∈ D) (he : entry g n s y) : n ∈ D ∧ s ∈ D ∧ y ∈ D := by
  obtain ⟨hp, hy⟩ := pair_components ht (ht he hg)
  exact ⟨(pair_components ht hp).1, (pair_components ht hp).2, hy⟩

theorem eval_entryF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    {g n s y : ℕ} (hg : g < 25) (hn : n < 25) (hs : s < 25) (hy : y < 25)
    (hvg : v g ∈ D) (hvn : v n ∈ D) (hvs : v s ∈ D) (hvy : v y ∈ D) :
    (entryF g n s y).eval D E v ↔ entry (v g) (v n) (v s) (v y) := by
  simp (disch := omega) only [entryF, eval_exIn, Form.eval]
  have hup (i : ℕ) (hi : i < 25) (p q : Z.{u}) :
      Function.update (Function.update v 26 p) 25 q i = v i := by
    simp (disch := omega) only [Function.update_of_ne]
  have h₁ (p q : Z.{u}) (hq : q ∈ D) :
      (pairF n s 25).eval D E (Function.update (Function.update v 26 p) 25 q) ↔
        q = ZFSet.pair (v n) (v s) := by
    rw [eval_pairF ht (by omega) (by omega) (by omega) (by rwa [hup n hn])
      (by rwa [hup s hs]) (by simpa using hq)]
    simp [hup, hn, hs]
  have h₂ (p q : Z.{u}) (hp : p ∈ D) (hq : q ∈ D) :
      (pairF 25 y 26).eval D E (Function.update (Function.update v 26 p) 25 q) ↔
        p = ZFSet.pair q (v y) := by
    rw [eval_pairF ht (by omega) (by omega) (by omega) (by simpa using hq)
      (by rwa [hup y hy]) (by simpa using hp)]
    simp [hup, hy]
  constructor
  · rintro ⟨p, hp, hpg, q, hq, hq', hp'⟩
    rwa [(h₂ p q hp hq).mp hp', (h₁ p q hq).mp hq'] at hpg
  · intro he
    have hp := ht he hvg
    have hq := (pair_components ht hp).1
    exact ⟨_, hp, he, _, hq, (h₁ _ _ hq).mpr rfl, (h₂ _ _ hp hq).mpr rfl⟩

def inductiveF (w : ℕ) : Form :=
  .and (exIn 20 w (emptyF 20)) (allIn 20 w (exIn 21 w (insertF 20 20 21)))

def omegaF (w : ℕ) : Form :=
  .and (inductiveF w) (.all 19 (.imp (inductiveF 19) (subsetF w 19)))

def InductiveSet (w : Z.{u}) : Prop :=
  (∅ : Z.{u}) ∈ w ∧ ∀ n ∈ w, insert n n ∈ w

theorem eval_inductiveF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    {w : ℕ} (hw : w < 20) (hvw : v w ∈ D) :
    (inductiveF w).eval D E v ↔ InductiveSet (v w) := by
  simp (disch := omega) only [inductiveF, Form.eval, eval_exIn, eval_allIn, Function.update_of_ne]
  have h₁ (z : Z.{u}) (hz : z ∈ D) : (emptyF 20).eval D E (Function.update v 20 z) ↔ z = ∅ := by
    rw [eval_emptyF (c := 20) (v := Function.update v 20 z) ht (by decide) (by simpa using hz)] <;> simp [Function.update_apply]
  have h₂ (n z : Z.{u}) (hn : n ∈ D) (hz : z ∈ D) :
      (insertF 20 20 21).eval D E (Function.update (Function.update v 20 n) 21 z)
        ↔ z = insert n n := by
    rw [eval_insertF (a := 20) (b := 20) (c := 21)
      (v := Function.update (Function.update v 20 n) 21 z) ht
      (by decide) (by decide) (by decide) (by simpa using hn) (by simpa using hn) (by simpa using hz)] <;> simp [Function.update_apply]
  unfold InductiveSet
  constructor
  · rintro ⟨⟨z, hz, hzw, hze⟩, h⟩
    refine ⟨(h₁ z hz).mp hze ▸ hzw, fun n hn => ?_⟩
    obtain ⟨s, hs, hsw, he⟩ := h n (ht hn hvw) hn
    exact (h₂ n s (ht hn hvw) hs).mp he ▸ hsw
  · rintro ⟨hz, hn⟩
    exact ⟨⟨_, ht hz hvw, hz, (h₁ _ (ht hz hvw)).mpr rfl⟩, fun n hd hm =>
      ⟨_, ht (hn n hm) hvw, hn n hm, (h₂ _ _ hd (ht (hn n hm) hvw)).mpr rfl⟩⟩

theorem omega_inductive : InductiveSet omegaSet.{u} := by
  refine ⟨ZFSet.mem_range.mpr ⟨0, rfl⟩, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := ZFSet.mem_range.mp hn
  exact ZFSet.mem_range.mpr ⟨k + 1, rfl⟩

theorem omega_subset {w : Z.{u}} (hw : InductiveSet w) : omegaSet.{u} ⊆ w := by
  suffices h : ∀ n : ℕ, numeral n ∈ w by
    intro a ha
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp ha
    exact h n
  intro n
  induction n with
  | zero => exact hw.1
  | succ n ih => exact hw.2 _ ih

theorem eval_omegaF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    (hω : omegaSet.{u} ∈ D) {w : ℕ} (hw : w < 19) (hvw : v w ∈ D) :
    (omegaF w).eval D E v ↔ v w = omegaSet.{u} := by
  simp only [omegaF, Form.eval, eval_inductiveF ht (by omega : w < 20) hvw]
  have he (y : Z.{u}) (hy : y ∈ D) :
      ((inductiveF 19).eval D E (Function.update v 19 y) →
        (subsetF w 19).eval D E (Function.update v 19 y)) ↔
          (InductiveSet y → v w ⊆ y) := by
    rw [eval_inductiveF ht (by decide) (by simpa using hy),
      eval_subsetF ht (by omega) (by decide) (by
        simpa only [Function.update_of_ne (show w ≠ 19 by omega)] using hvw)]
    simp only [Function.update_of_ne (show w ≠ 19 by omega), Function.update_self]
  constructor
  · rintro ⟨ha, hb⟩
    exact le_antisymm ((he _ hω).mp (hb _ hω) omega_inductive) (omega_subset ha)
  · intro h
    refine ⟨h ▸ omega_inductive, fun y hy => (he y hy).mpr ?_⟩
    rw [h]
    exact omega_subset

theorem model_empty {κ : Cardinal.{u}} {E N : Set Z.{u}} (hκ : ℵ₀ < κ)
    (hN : Elem (H κ) E N) : (∅ : Z.{u}) ∈ N := by
  obtain ⟨b, hb⟩ := hN.2.1
  have h (a : Z.{u}) (ha : a ∈ H κ) :
      (emptyF 0).eval (H κ) E (Function.update (fun _ => b) 0 a) ↔ a = ∅ := by
    rw [eval_emptyF (c := 0) (v := Function.update (fun _ => b) 0 a) (H_trans κ) (by decide)
      (by simpa using ha)] <;> simp [Function.update_apply]
  have hz := H_empty hκ
  obtain ⟨a, ha, hr⟩ := hN.2.2 (emptyF 0) 0 (fun _ => b) (fun _ => hb)
    ⟨∅, hz, (h _ hz).mpr rfl⟩
  exact (h a (hN.1 ha)).mp hr ▸ ha

theorem model_insert {κ : Cardinal.{u}} {E N : Set Z.{u}} (hκ : ℵ₀ < κ)
    (hN : Elem (H κ) E N) {a b : Z.{u}} (ha : a ∈ N) (hb : b ∈ N) :
    insert a b ∈ N := by
  let v : ℕ → Z.{u} := Function.update (fun _ => a) 1 b
  have hv (i : ℕ) : v i ∈ N := by
    by_cases h : i = 1
    · simp [v, h, hb]
    · simp [v, Function.update_of_ne h, ha]
  have h (x : Z.{u}) (hx : x ∈ H κ) :
      (insertF 0 1 2).eval (H κ) E (Function.update v 2 x) ↔ x = insert a b := by
    rw [eval_insertF (a := 0) (b := 1) (c := 2) (v := Function.update v 2 x) (H_trans κ)
      (by decide) (by decide) (by decide) (by simpa [v] using hN.1 ha)
      (by simpa [v] using hN.1 hb) (by simpa using hx)] <;> simp [Function.update_apply, v]
  have hi := H_insert hκ (hN.1 ha) (hN.1 hb)
  obtain ⟨x, hx, hr⟩ := hN.2.2 (insertF 0 1 2) 2 v hv
    ⟨_, hi, (h _ hi).mpr rfl⟩
  exact (h x (hN.1 hx)).mp hr ▸ hx

theorem model_omega {κ : Cardinal.{u}} {E N : Set Z.{u}} (hκ : ℵ₀ < κ)
    (hN : Elem (H κ) E N) : omegaSet.{u} ∈ N := by
  obtain ⟨b, hb⟩ := hN.2.1
  have hω := omega_H hκ
  have h (a : Z.{u}) (ha : a ∈ H κ) :
      (omegaF 0).eval (H κ) E (Function.update (fun _ => b) 0 a) ↔ a = omegaSet.{u} := by
    rw [eval_omegaF (w := 0) (v := Function.update (fun _ => b) 0 a) (H_trans κ) hω
      (by decide) (by simpa using ha)] <;> simp [Function.update_apply]
  obtain ⟨a, ha, hr⟩ := hN.2.2 (omegaF 0) 0 (fun _ => b) (fun _ => hb)
    ⟨_, hω, (h _ hω).mpr rfl⟩
  exact (h a (hN.1 ha)).mp hr ▸ ha

theorem model_numeral {κ : Cardinal.{u}} {E N : Set Z.{u}} (hκ : ℵ₀ < κ)
    (hN : Elem (H κ) E N) (n : ℕ) : numeral.{u} n ∈ N := by
  induction n with
  | zero => exact model_empty hκ hN
  | succ n ih => exact model_insert hκ hN ih ih

theorem model_finite {κ : Cardinal.{u}} {E N : Set Z.{u}} (hκ : ℵ₀ < κ)
    (hN : Elem (H κ) E N) {s : Z.{u}} (hs : (s : Set Z.{u}).Finite)
    (hsN : (s : Set Z.{u}) ⊆ N) : s ∈ N := by
  classical
  have h (t : Finset Z.{u}) (ht : ∀ x ∈ t, x ∈ N) :
      ∃ a ∈ N, ∀ x : Z.{u}, x ∈ a ↔ x ∈ t := by
    induction t using Finset.induction_on with
    | empty => exact ⟨∅, model_empty hκ hN, by simp⟩
    | @insert x t hxt ih =>
        obtain ⟨a, ha, ha'⟩ := ih (fun y hy => ht y (Finset.mem_insert_of_mem hy))
        exact ⟨insert x a, model_insert hκ hN (ht x (Finset.mem_insert_self _ _)) ha,
          by intro y; simp [ZFSet.mem_insert_iff, ha']⟩
  obtain ⟨a, ha, he⟩ := h hs.toFinset (fun x hx => hsN (hs.mem_toFinset.mp hx))
  have : a = s := ZFSet.ext fun x => (he x).trans hs.mem_toFinset
  exact this ▸ ha

def finiteF (s w : ℕ) : Form := exIn 15 w (.ex 16
  (.and (allIn 17 s (exIn 18 15 (pairMemF 18 17 16)))
    (allIn 18 15 (allIn 17 s (allIn 19 s
      (.imp (.and (pairMemF 18 17 16) (pairMemF 18 19 16)) (.eq 17 19)))))))

def FiniteCode (s n g : Z.{u}) : Prop :=
  (∀ y ∈ s, ∃ i ∈ n, ZFSet.pair i y ∈ g) ∧
  ∀ i ∈ n, ∀ y ∈ s, ∀ z ∈ s, ZFSet.pair i y ∈ g → ZFSet.pair i z ∈ g → y = z

theorem eval_finiteCode {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    {s : ℕ} (hs : s < 15) (hvs : v s ∈ D) (hn : v 15 ∈ D) (hg : v 16 ∈ D) :
    (Form.and (allIn 17 s (exIn 18 15 (pairMemF 18 17 16)))
      (allIn 18 15 (allIn 17 s (allIn 19 s
        (.imp (.and (pairMemF 18 17 16) (pairMemF 18 19 16)) (.eq 17 19)))))).eval D E v ↔
      FiniteCode (v s) (v 15) (v 16) := by
  simp (disch := omega) only [Form.eval, eval_allIn, eval_exIn, Function.update_of_ne,
    Function.update_self]
  have h₁ (y i : Z.{u}) (hyd : y ∈ D) (hid : i ∈ D) :
      (pairMemF 18 17 16).eval D E (Function.update (Function.update v 17 y) 18 i) ↔
        ZFSet.pair i y ∈ v 16 := by
    rw [eval_pairMemF (a := 18) (b := 17) (g := 16) (v := Function.update (Function.update v 17 y) 18 i) ht
      (by decide) (by decide) (by decide) (by simpa using hid)
      (by simpa using hyd) (by simpa using hg)] <;> simp [Function.update_apply]
  have h₂ (i y z : Z.{u}) (hid : i ∈ D) (hyd : y ∈ D) (hzd : z ∈ D) :
      ((pairMemF 18 17 16).eval D E
        (Function.update (Function.update (Function.update v 18 i) 17 y) 19 z) ∧
        (pairMemF 18 19 16).eval D E
        (Function.update (Function.update (Function.update v 18 i) 17 y) 19 z)) ↔
        ZFSet.pair i y ∈ v 16 ∧ ZFSet.pair i z ∈ v 16 := by
    apply and_congr
    · rw [eval_pairMemF (a := 18) (b := 17) (g := 16)
        (v := Function.update (Function.update (Function.update v 18 i) 17 y) 19 z) ht
        (by decide) (by decide) (by decide) (by simpa using hid)
        (by simpa using hyd) (by simpa using hg)] <;> simp [Function.update_apply]
    · rw [eval_pairMemF (a := 18) (b := 19) (g := 16)
        (v := Function.update (Function.update (Function.update v 18 i) 17 y) 19 z) ht
        (by decide) (by decide) (by decide) (by simpa using hid)
        (by simpa using hzd) (by simpa using hg)] <;> simp [Function.update_apply]
  constructor
  · rintro ⟨h₁', h₂'⟩
    refine ⟨fun y hy => ?_, fun i hi y hy z hz hy' hz' => ?_⟩
    · obtain ⟨i, hid, hi, he⟩ := h₁' y (ht hy hvs) hy
      exact ⟨i, hi, (h₁ y i (ht hy hvs) hid).mp he⟩
    · exact h₂' i (ht hi hn) hi y (ht hy hvs) hy z (ht hz hvs) hz
        ((h₂ i y z (ht hi hn) (ht hy hvs) (ht hz hvs)).mpr ⟨hy', hz'⟩)
  · rintro ⟨h₁', h₂'⟩
    refine ⟨fun y hyd hy => ?_, fun i hid hi y hyd hy z hzd hz he => ?_⟩
    · obtain ⟨i, hi, he⟩ := h₁' y hy
      exact ⟨i, ht hi hn, hi, (h₁ y i hyd (ht hi hn)).mpr he⟩
    · obtain ⟨hy', hz'⟩ := (h₂ i y z hid hyd hzd).mp he
      exact h₂' i hi y hy z hz hy' hz'

theorem finite_of_code {s : Z.{u}} {n : ℕ} {g : Z.{u}}
    (h : FiniteCode s (numeral n) g) : (s : Set Z.{u}).Finite := by
  classical
  have hx (y : (s : Set Z.{u})) : ∃ j : Fin n, ZFSet.pair (numeral j.val) y.val ∈ g := by
    obtain ⟨i, hi, hy⟩ := h.1 y.val y.property
    obtain ⟨j, hj, rfl⟩ := mem_numeral.mp hi
    exact ⟨⟨j, hj⟩, hy⟩
  choose f hf using hx
  exact Finite.of_injective f (fun a b hab => Subtype.ext
    (h.2 _ (mem_numeral.mpr ⟨_, (f a).isLt, rfl⟩) _ a.property _ b.property
      (hf a) (hab.symm ▸ hf b)))

theorem code_of_finite {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {s : Z.{u}}
    (hs : s ∈ H κ) (hfin : (s : Set Z.{u}).Finite) :
    ∃ n : ℕ, ∃ g ∈ H κ, FiniteCode s (numeral n) g := by
  classical
  letI : Fintype (s : Set Z.{u}) := hfin.fintype
  let n := Fintype.card (s : Set Z.{u})
  let e : Fin n ≃ (s : Set Z.{u}) := (Fintype.equivFin _).symm
  let g : Z.{u} := ZFSet.range fun i : Fin n => ZFSet.pair (numeral i.val) (e i).val
  let ι := ULift.{u + 1} (Fin n)
  have hk : ℵ₀ < lift.{u + 1} κ := by simpa using hκ
  have hi : Cardinal.mk ι < lift.{u + 1} κ := Cardinal.mk_le_aleph0.trans_lt hk
  have hX : Covered (lift.{u + 1} κ)
      (Set.range (numeral : ℕ → Z.{u}) ∪ (s : Set Z.{u})) :=
    covered_union hk.le (numerals_covered hκ)
      (covered_depth (H_covered hs) (fun x hx => ⟨s, Set.mem_singleton _, hx⟩))
  refine ⟨n, g, covered_subset_mem hκ
    (covered_pairs hk.le hi hX (fun i => numeral i.down.val) (fun i => (e i.down).val)
      (fun i => Or.inl ⟨i.down.val, rfl⟩) (fun i => Or.inr (e i.down).property)) ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi'⟩ := ZFSet.mem_range.mp ha
    exact ⟨ULift.up i, hi'⟩
  · constructor
    · intro y hy
      obtain ⟨i, hi'⟩ := e.surjective ⟨y, hy⟩
      exact ⟨numeral i.val, mem_numeral.mpr ⟨_, i.isLt, rfl⟩,
        ZFSet.mem_range.mpr ⟨i, by rw [hi']⟩⟩
    · intro i _ y _ z _ hy hz
      obtain ⟨j, hj⟩ := ZFSet.mem_range.mp hy
      obtain ⟨k, hk'⟩ := ZFSet.mem_range.mp hz
      have hj' := ZFSet.pair_inj.mp hj
      have hk'' := ZFSet.pair_inj.mp hk'
      have hjk : j = k := Fin.ext (numeral_injective (hj'.1.trans hk''.1.symm))
      exact hj'.2.symm.trans (hjk ▸ hk''.2)

theorem eval_finiteF {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {E : Set Z.{u}} {v : ℕ → Z.{u}} {s w : ℕ} (hs : s < 15) (hw : w < 15)
    (hvs : v s ∈ H κ) (hvw : v w = omegaSet.{u}) :
    (finiteF s w).eval (H κ) E v ↔ (v s : Set Z.{u}).Finite := by
  simp (disch := omega) only [finiteF, eval_exIn, Form.eval]
  have he (n g : Z.{u}) (hn : n ∈ H κ) (hg : g ∈ H κ) := eval_finiteCode
    (E := E) (v := Function.update (Function.update v 15 n) 16 g) (H_trans κ) hs
    (by simpa (disch := omega) only [Function.update_of_ne] using hvs)
    (by simpa using hn) (by simpa using hg)
  simp (disch := omega) only [Function.update_of_ne, Function.update_self] at he
  constructor
  · rintro ⟨n, hn, hnω, g, hg, hc⟩
    rw [hvw] at hnω
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hnω
    exact finite_of_code ((he _ _ hn hg).mp hc)
  · intro hfin
    obtain ⟨i, g, hg, hc⟩ := code_of_finite hκ hvs hfin
    have hi : numeral i ∈ omegaSet.{u} := ZFSet.mem_range.mpr ⟨i, rfl⟩
    have hd := H_trans κ hi (omega_H hκ)
    exact ⟨_, hd, hvw.symm ▸ hi, g, hg, (he _ _ hd hg).mpr hc⟩

def maximumF : Form := .and (.family 0) (.all 1 (.imp (.family 1) (subsetF 1 0)))

theorem eval_maximumF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D) :
    maximumF.eval D E v ↔ v 0 ∈ E ∧ ∀ A ∈ D, A ∈ E → A ⊆ v 0 := by
  simp only [maximumF, Form.eval, Function.update_self]
  have hr (A : Z.{u}) (hA : A ∈ D) :
      (subsetF 1 0).eval D E (Function.update v 1 A) ↔ A ⊆ v 0 := by
    rw [eval_subsetF (a := 1) (b := 0) (v := Function.update v 1 A) ht (by decide) (by decide)
      (by simpa using hA)] <;> simp [Function.update_apply]
  exact and_congr_right fun _ => ⟨fun h A hA he => (hr A hA).mp (h A hA he),
    fun h A hA he => (hr A hA).mpr (h A hA he)⟩

theorem model_family_max {κ : Cardinal.{u}} {μ ε : Z.{u}} {N : Set Z.{u}}
    (hε : IsFamily μ ε infiniteOnly) (hS : countableSubsets μ infiniteOnly ∈ H κ)
    (hN : Elem (H κ) (ε : Set Z.{u}) N) : countableSubsets μ infiniteOnly ∈ N := by
  obtain ⟨b, hb⟩ := hN.2.1
  have hr (a : Z.{u}) :
      maximumF.eval (H κ) (ε : Set Z.{u}) (Function.update (fun _ => b) 0 a) ↔
        a ∈ ε ∧ ∀ A ∈ H κ, A ∈ ε → A ⊆ a := by
    simpa using eval_maximumF (v := Function.update (fun _ => b) 0 a)
      (E := (ε : Set Z.{u})) (H_trans κ)
  obtain ⟨a, ha, he⟩ := hN.2.2 maximumF 0 (fun _ => b) (fun _ => hb)
    ⟨_, hS, (hr _).mpr ⟨hε.1, fun A _ hA => hε.2 A hA⟩⟩
  obtain ⟨haε, hmax⟩ := (hr _).mp he
  exact le_antisymm (hε.2 a haε) (hmax _ hS hε.1) ▸ ha

theorem model_registered_trace {κ : Cardinal.{u}} {μ ε : Z.{u}} {N : Set Z.{u}}
    (hε : IsFamily μ ε infiniteOnly) (hS : countableSubsets μ infiniteOnly ∈ H κ)
    (hN : Suitable μ ε κ N) : μ.sep (· ∈ N) ∈ countableSubsets μ infiniteOnly :=
  hN.2.2 _ (model_family_max hε hS hN.2.1) hε.1

def unionF : Form := .all 20 (iffF (.mem 20 1) (exIn 21 0 (.mem 20 21)))

theorem eval_unionF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    (h₀ : v 0 ∈ D) (h₁ : v 1 ∈ D) :
    unionF.eval D E v ↔ v 1 = ZFSet.sUnion (v 0) := by
  simp only [unionF, Form.eval, eval_iff, eval_exIn (by decide : (0 : ℕ) ≠ 21),
    Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 20),
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 20),
    Function.update_of_ne (by decide : (20 : ℕ) ≠ 21)]
  constructor
  · intro h
    ext x
    rw [ZFSet.mem_sUnion]
    refine ⟨fun hx => ?_, fun ⟨y, hy, hxy⟩ => ?_⟩
    · obtain ⟨y, _, hy, hxy⟩ := (h x (ht hx h₁)).mp hx
      exact ⟨y, hy, hxy⟩
    · exact (h x (ht hxy (ht hy h₀))).mpr ⟨y, ht hy h₀, hy, hxy⟩
  · intro h x _
    rw [h, ZFSet.mem_sUnion]
    exact ⟨fun ⟨y, hy, hxy⟩ => ⟨y, ht hy h₀, hy, hxy⟩,
      fun ⟨y, _, hy, hxy⟩ => ⟨y, hy, hxy⟩⟩

theorem model_mu {κ : Cardinal.{u}} {μ ε : Z.{u}} {N : Set Z.{u}}
    (hκ : ℵ₀ < κ) (hε : IsFamily μ ε infiniteOnly) (hS : countableSubsets μ infiniteOnly ∈ H κ)
    (hC : (countableSubsets μ infiniteOnly : Set Z.{u}).Nonempty)
    (hN : Elem (H κ) (ε : Set Z.{u}) N) : μ ∈ N := by
  have hsN := model_family_max hε hS hN
  have hμ := mem_mu_of_S hκ hS hC
  have he (a : Z.{u}) (ha : a ∈ H κ) :
      unionF.eval (H κ) (ε : Set Z.{u})
        (Function.update (fun _ => countableSubsets μ infiniteOnly) 1 a) ↔ a = μ := by
    simpa [union_countableSubsets hC] using eval_unionF
      (v := Function.update (fun _ => countableSubsets μ infiniteOnly) 1 a)
      (E := (ε : Set Z.{u})) (H_trans κ) (by simpa using hS) (by simpa using ha)
  obtain ⟨a, ha, hr⟩ := hN.2.2 unionF 1 (fun _ => countableSubsets μ infiniteOnly) (fun _ => hsN)
    ⟨_, hμ, (he _ hμ).mpr rfl⟩
  exact (he _ (hN.1 ha)).mp hr ▸ ha

def Valid (g : Z.{u}) : Prop :=
  ∀ n s y z : Z.{u}, entry g n s y → entry g n s z → y = z

def Good (μ ε g x : Z.{u}) : Prop :=
  ∀ n ∈ omegaSet.{u}, ∀ s : Z.{u}, (s : Set Z.{u}).Finite → s ⊆ x →
    ∀ y : Z.{u}, entry g n s y → (y ∈ μ → y ∈ x) ∧ (y ∈ ε → x ∈ y)

def validF : Form :=
  .all 5 (.all 6 (.all 7 (.all 8
    (.imp (entryF 0 5 6 7) (.imp (entryF 0 5 6 8) (.eq 7 8))))))

theorem eval_validF {D E : Set Z.{u}} {v : ℕ → Z.{u}} (ht : TransitiveSet D)
    (hg : v 0 ∈ D) : validF.eval D E v ↔ Valid (v 0) := by
  simp only [validF, Form.eval, Function.update_self]
  have he (n s y z : Z.{u}) (hn : n ∈ D) (hs : s ∈ D) (hy : y ∈ D) (hz : z ∈ D) :
      let w := Function.update (Function.update (Function.update (Function.update v 5 n) 6 s) 7 y) 8 z
      ((entryF 0 5 6 7).eval D E w ↔ entry (v 0) n s y) ∧
        ((entryF 0 5 6 8).eval D E w ↔ entry (v 0) n s z) := by
    intro w
    constructor
    · rw [eval_entryF (g := 0) (n := 5) (s := 6) (y := 7) (v := w) ht
        (by decide) (by decide) (by decide) (by decide) (by simpa [w] using hg)
        (by simpa [w] using hn) (by simpa [w] using hs) (by simpa [w] using hy)] <;> simp [Function.update_apply, w]
    · rw [eval_entryF (g := 0) (n := 5) (s := 6) (y := 8) (v := w) ht
        (by decide) (by decide) (by decide) (by decide) (by simpa [w] using hg)
        (by simpa [w] using hn) (by simpa [w] using hs) (by simpa [w] using hz)] <;> simp [Function.update_apply, w]
  constructor
  · intro h n s y z hy hz
    obtain ⟨hn, hs, hyd⟩ := entry_components ht hg hy
    have hzd := (entry_components ht hg hz).2.2
    obtain ⟨h₁, h₂⟩ := he n s y z hn hs hyd hzd
    simpa using h n hn s hs y hyd z hzd (h₁.mpr hy) (h₂.mpr hz)
  · intro h n hn s hs y hy z hz hy' hz'
    obtain ⟨h₁, h₂⟩ := he n s y z hn hs hy hz
    simpa using h n s y z (h₁.mp hy') (h₂.mp hz')

def goodF : Form := allIn 5 1 (.all 6 (.imp (finiteF 6 1) (.imp (subsetF 6 4)
  (.all 7 (.imp (entryF 0 5 6 7)
    (.and (.imp (.mem 7 2) (.mem 7 4)) (.imp (.family 7) (.mem 4 7))))))))

theorem eval_goodF {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {ε : Z.{u}} {v : ℕ → Z.{u}}
    (hg : v 0 ∈ H κ) (hw : v 1 = omegaSet.{u}) :
    goodF.eval (H κ) (ε : Set Z.{u}) v ↔ Good (v 2) ε (v 0) (v 4) := by
  simp only [goodF, eval_allIn (by decide : (1 : ℕ) ≠ 5), Form.eval]
  have hfin (n s : Z.{u}) (hs : s ∈ H κ) :
      (finiteF 6 1).eval (H κ) (ε : Set Z.{u})
        (Function.update (Function.update v 5 n) 6 s) ↔ (s : Set Z.{u}).Finite := by
    rw [eval_finiteF (s := 6) (w := 1) hκ (E := (ε : Set Z.{u}))
      (v := Function.update (Function.update v 5 n) 6 s) (by decide) (by decide)
      (by simpa using hs) (by simpa using hw)] <;> simp [Function.update_apply]
  have hsub (n s : Z.{u}) (hs : s ∈ H κ) :
      (subsetF 6 4).eval (H κ) (ε : Set Z.{u})
        (Function.update (Function.update v 5 n) 6 s) ↔ s ⊆ v 4 := by
    rw [eval_subsetF (a := 6) (b := 4) (E := (ε : Set Z.{u}))
      (v := Function.update (Function.update v 5 n) 6 s) (H_trans κ)
      (by decide) (by decide) (by simpa using hs)] <;> simp [Function.update_apply]
  have hent (n s y : Z.{u}) (hn : n ∈ H κ) (hs : s ∈ H κ) (hy : y ∈ H κ) :
      (entryF 0 5 6 7).eval (H κ) (ε : Set Z.{u})
        (Function.update (Function.update (Function.update v 5 n) 6 s) 7 y) ↔
          entry (v 0) n s y := by
    rw [eval_entryF (g := 0) (n := 5) (s := 6) (y := 7) (E := (ε : Set Z.{u}))
      (v := Function.update (Function.update (Function.update v 5 n) 6 s) 7 y)
      (H_trans κ) (by decide) (by decide) (by decide) (by decide) (by simpa using hg)
      (by simpa using hn) (by simpa using hs) (by simpa using hy)] <;> simp [Function.update_apply]
  constructor
  · intro h n hn s hfs hss y hy
    obtain ⟨hnd, hsd, hyd⟩ := entry_components (H_trans κ) hg hy
    simpa using h n hnd (hw.symm ▸ hn) s hsd ((hfin n s hsd).mpr hfs)
      ((hsub n s hsd).mpr hss) y hyd ((hent n s y hnd hsd hyd).mpr hy)
  · intro h n hnd hn s hsd hfs hss y hyd he
    simpa using h n (hw ▸ hn) s ((hfin n s hsd).mp hfs)
      ((hsub n s hsd).mp hss) y ((hent n s y hnd hsd hyd).mp he)

def badF : Form := .and validF (allIn 4 3 (negF goodF))

theorem eval_badF {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) {μ ε : Z.{u}} {v : ℕ → Z.{u}}
    (hg : v 0 ∈ H κ) (hw : v 1 = omegaSet.{u}) (hμ : v 2 = μ)
    (hS : v 3 = countableSubsets μ infiniteOnly) (hSd : countableSubsets μ infiniteOnly ∈ H κ) :
    badF.eval (H κ) (ε : Set Z.{u}) v ↔
      Valid (v 0) ∧ ∀ x ∈ countableSubsets μ infiniteOnly, ¬ Good μ ε (v 0) x := by
  simp only [badF, Form.eval, eval_validF (H_trans κ) hg, eval_allIn (by decide : (3 : ℕ) ≠ 4), eval_neg]
  have he (x : Z.{u}) :
      goodF.eval (H κ) (ε : Set Z.{u}) (Function.update v 4 x) ↔ Good μ ε (v 0) x := by
    simpa [hμ] using eval_goodF hκ (ε := ε) (v := Function.update v 4 x)
      (by simpa using hg) (by simpa using hw)
  rw [hS]
  exact and_congr_right fun _ => ⟨fun h x hx hgood =>
    h x (H_trans κ hx hSd) hx ((he x).mpr hgood),
    fun h x _ hx hx' => h x hx ((he x).mp hx')⟩

theorem model_output {κ : Cardinal.{u}} {E N : Set Z.{u}} (hN : Elem (H κ) E N)
    {g n s y : Z.{u}} (hg : g ∈ N) (hn : n ∈ N) (hs : s ∈ N)
    (hvalid : Valid g) (he : entry g n s y) : y ∈ N := by
  let v : ℕ → Z.{u} := Function.update (Function.update (fun _ => g) 1 n) 2 s
  have hv (i : ℕ) : v i ∈ N := by
    by_cases h₂ : i = 2
    · simp [v, h₂, hs]
    by_cases h₁ : i = 1
    · simp [v, h₁, hn]
    simp [v, Function.update_of_ne h₁, Function.update_of_ne h₂, hg]
  have hr (z : Z.{u}) (hz : z ∈ H κ) :
      (entryF 0 1 2 3).eval (H κ) E (Function.update v 3 z) ↔ entry g n s z := by
    rw [eval_entryF (g := 0) (n := 1) (s := 2) (y := 3) (E := E) (v := Function.update v 3 z) (H_trans κ)
      (by decide) (by decide) (by decide) (by decide) (by simpa [v] using hN.1 hg)
      (by simpa [v] using hN.1 hn) (by simpa [v] using hN.1 hs) (by simpa using hz)] <;> simp [Function.update_apply, v]
  have hyd := (entry_components (H_trans κ) (hN.1 hg) he).2.2
  obtain ⟨z, hz, hz'⟩ := hN.2.2 (entryF 0 1 2 3) 3 v hv ⟨y, hyd, (hr y hyd).mpr he⟩
  exact hvalid n s z y ((hr z (hN.1 hz)).mp hz') he ▸ hz

theorem model_trace_good {κ : Cardinal.{u}} {μ ε : Z.{u}} {N : Set Z.{u}}
    (hκ : ℵ₀ < κ) (hN : Suitable μ ε κ N) {g : Z.{u}} (hg : g ∈ N)
    (hvalid : Valid g) : Good μ ε g (μ.sep (· ∈ N)) := by
  intro n hn s hs hsub y he
  obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hn
  have hsn := model_finite hκ hN.2.1 hs (fun x hx => (ZFSet.mem_sep.mp (hsub hx)).2)
  have hyn := model_output hN.2.1 hg (model_numeral hκ hN.2.1 i) hsn hvalid he
  exact ⟨fun hy => ZFSet.mem_sep.mpr ⟨hy, hyn⟩, hN.2.2 y hyn⟩

/-- If a graph were to exclude every trace, elementarity would produce such a
graph inside the suitable model. Its own trace would then satisfy that graph. -/
theorem exists_good_of_suitable {κ : Cardinal.{u}} {μ ε : Z.{u}} {N : Set Z.{u}}
    (hκ : ℵ₀ < κ) (hε : IsFamily μ ε infiniteOnly) (hS : countableSubsets μ infiniteOnly ∈ H κ)
    (hN : Suitable μ ε κ N) {g : Z.{u}} (hg : g ∈ H κ) (hvalid : Valid g) :
    ∃ x ∈ countableSubsets μ infiniteOnly, Good μ ε g x := by
  classical
  by_contra hbad
  have hω := model_omega hκ hN.2.1
  have htrace := model_registered_trace hε hS hN
  have hμ := model_mu hκ hε hS ⟨_, htrace⟩ hN.2.1
  have hsN := model_family_max hε hS hN.2.1
  let v : ℕ → Z.{u} :=
    Function.update (Function.update (fun _ => omegaSet.{u}) 2 μ) 3 (countableSubsets μ infiniteOnly)
  have hv (i : ℕ) : v i ∈ N := by
    by_cases h₃ : i = 3
    · simp [v, h₃, hsN]
    by_cases h₂ : i = 2
    · simp [v, h₂, hμ]
    simp [v, Function.update_of_ne h₃, Function.update_of_ne h₂, hω]
  have he (f : Z.{u}) (hf : f ∈ H κ) :
      badF.eval (H κ) (ε : Set Z.{u}) (Function.update v 0 f) ↔
        Valid f ∧ ∀ x ∈ countableSubsets μ infiniteOnly, ¬ Good μ ε f x := by
    simpa [v] using eval_badF hκ (ε := ε) (v := Function.update v 0 f)
      (by simpa using hf) (by simp [v]) (by simp [v]) (by simp [v]) hS
  have hg' := (he g hg).mpr ⟨hvalid, fun x hx hgood => hbad ⟨x, hx, hgood⟩⟩
  obtain ⟨f, hf, hfr⟩ := hN.2.1.2.2 badF 0 v hv ⟨g, hg, hg'⟩
  obtain ⟨hfvalid, hfbad⟩ := (he f (hN.2.1.1 hf)).mp hfr
  exact hfbad _ htrace (model_trace_good hκ hN hf hfvalid)

noncomputable def support {μ : Z.{u}} (t : Finset (μ : Set Z.{u})) : Z.{u} :=
  ZFSet.range fun a : ↥t => a.val.val

theorem mem_support {μ x : Z.{u}} {t : Finset (μ : Set Z.{u})} :
    x ∈ support t ↔ ∃ a ∈ t, (a : Z.{u}) = x := by
  rw [support, ZFSet.mem_range]
  exact ⟨fun ⟨⟨a, ha⟩, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

theorem support_injective (μ : Z.{u}) :
    Function.Injective (support (μ := μ)) := by
  intro a b h
  ext x
  have he (t : Finset (μ : Set Z.{u})) : x.val ∈ support t ↔ x ∈ t := by
    rw [mem_support]
    exact ⟨fun ⟨y, hy, hxy⟩ => Subtype.ext hxy ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  rw [← he a, ← he b, h]

theorem support_mono {μ : Z.{u}} {a b : Finset (μ : Set Z.{u})}
    (h : a ⊆ b) : support a ⊆ support b := by
  intro x hx
  obtain ⟨y, hy, he⟩ := mem_support.mp hx
  exact mem_support.mpr ⟨y, h hy, he⟩

theorem support_subset {μ : Z.{u}} (t : Finset (μ : Set Z.{u})) : support t ⊆ μ := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := mem_support.mp hx
  exact y.property

/-- Keep only values relevant to the trace on the base set and to suitability.
There are at most as many entries as natural numbers times finite subsets of the
base set. Every retained value belongs to the base set or is a subset of its
family of countable subsets. -/
theorem exists_valid_code {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {μ ε : Z.{u}} (hε : IsFamily μ ε infiniteOnly) (hS : countableSubsets μ infiniteOnly ∈ H κ)
    (hC : (countableSubsets μ infiniteOnly : Set Z.{u}).Nonempty)
    (f : ℕ → Finset (μ : Set Z.{u}) → Z.{u}) :
    ∃ g ∈ H κ, Valid g ∧ ∀ (n : ℕ) (t : Finset (μ : Set Z.{u})),
      f n t ∈ μ ∨ f n t ∈ ε → entry g (numeral n) (support t) (f n t) := by
  classical
  have hk : ℵ₀ < lift.{u + 1} κ := by simpa using hκ
  have hμ := mem_mu_of_S hκ hS hC
  have hμc : Covered (lift.{u + 1} κ) (μ : Set Z.{u}) :=
    covered_depth (H_covered hμ) (fun a ha => ⟨_, Set.mem_singleton _, ha⟩)
  have hSc : Covered (lift.{u + 1} κ) (countableSubsets μ infiniteOnly : Set Z.{u}) :=
    covered_depth (H_covered hS) (fun a ha => ⟨_, Set.mem_singleton _, ha⟩)
  have hμsize : Cardinal.mk (μ : Set Z.{u}) < lift.{u + 1} κ := by
    obtain ⟨T, _, hsub, hsize⟩ := hμc
    exact (mk_le_mk_of_subset hsub).trans_lt hsize
  let ι := ULift.{u + 1} ℕ × Finset (μ : Set Z.{u})
  letI : Small.{u} (μ : Set Z.{u}) := ZFSet.small_coe μ
  let e : (μ : Set Z.{u}) ≃ (Shrink (μ : Set Z.{u}) : Type u) := equivShrink _
  letI : Small.{u} (Finset (μ : Set Z.{u})) :=
    small_of_injective (Finset.map_injective e.toEmbedding)
  haveI : Small.{u} ι := by
    dsimp [ι]
    infer_instance
  have hi : Cardinal.mk ι < lift.{u + 1} κ := by
    dsimp only [ι]
    rw [mk_prod, mk_uLift, mk_nat, lift_aleph0]
    apply mul_lt_of_lt hk.le
    · simpa using hk
    · simpa only [Cardinal.lift_id] using large_index_finset hk hμsize
  obtain ⟨T, ht, hsub, htc⟩ := covered_union hk.le (numerals_covered hκ)
    (covered_union hk.le hμc hSc)
  have hT : Covered (lift.{u + 1} κ) T := ⟨T, ht, fun _ hx => hx, htc⟩
  let key (i : ι) := ZFSet.pair (numeral i.1.down) (support i.2)
  let out (i : ι) := if f i.1.down i.2 ∈ μ ∨ f i.1.down i.2 ∈ ε then f i.1.down i.2 else ∅
  have ht' := covered_range hk.le hi hT (fun i => support i.2) (by
    intro i x hx
    exact hsub (Or.inr (Or.inl (support_subset i.2 hx))))
  have hkey : Covered (lift.{u + 1} κ) (Set.range key) := covered_pairs hk.le hi ht'
    (fun i => numeral i.1.down) (fun i => support i.2)
    (fun i => Or.inl (hsub (Or.inl ⟨_, rfl⟩))) (fun i => Or.inr ⟨i, rfl⟩)
  have hout : Covered (lift.{u + 1} κ) (Set.range out) := by
    apply covered_mono (covered_range hk.le hi hT out ?_) Set.subset_union_right
    intro i x hx
    change x ∈ out i at hx
    unfold out at hx
    split at hx
    next h =>
      rcases h with h | h
      · exact ht hx (hsub (Or.inr (Or.inl h)))
      · exact hsub (Or.inr (Or.inr (hε.2 _ h hx)))
    next => exact (ZFSet.notMem_empty _ hx).elim
  let g : Z.{u} := ZFSet.range fun i : ι => ZFSet.pair (key i) (out i)
  have hgc := covered_pairs hk.le hi (covered_union hk.le hkey hout) key out
    (fun i => Or.inl ⟨i, rfl⟩) (fun i => Or.inr ⟨i, rfl⟩)
  refine ⟨g, covered_subset_mem hκ hgc (fun _ hx => ZFSet.mem_range.mp hx), ?_, ?_⟩
  · intro n s y z hy hz
    obtain ⟨i, hi'⟩ := ZFSet.mem_range.mp hy
    obtain ⟨j, hj'⟩ := ZFSet.mem_range.mp hz
    have hkeyeq := (ZFSet.pair_inj.mp hi').1.trans (ZFSet.pair_inj.mp hj').1.symm
    have hpair := ZFSet.pair_inj.mp hkeyeq
    have hij : i = j := Prod.ext
      (ULift.ext _ _ (numeral_injective hpair.1)) (support_injective μ hpair.2)
    exact (ZFSet.pair_inj.mp hi').2.symm.trans (hij ▸ (ZFSet.pair_inj.mp hj').2)
  · intro n t ht'
    exact ZFSet.mem_range.mpr ⟨(ULift.up n, t), by simp [key, out, ht']⟩

theorem elem_union_finsets {α : Type*} {D E : Set Z.{u}} {M : Finset α → Set Z.{u}}
    (hM : ∀ t, Elem D E (M t))
    (hmono : ∀ ⦃s t : Finset α⦄, s ⊆ t → M s ⊆ M t) :
    Elem D E (⋃ t, M t) := by
  classical
  obtain ⟨b, hb⟩ := (hM ∅).2.1
  refine ⟨Set.iUnion_subset fun t => (hM t).1, ⟨b, Set.mem_iUnion.mpr ⟨∅, hb⟩⟩, ?_⟩
  intro p i v hv he
  have hx (j : Fin (Form.bound p)) : ∃ t, v j ∈ M t := Set.mem_iUnion.mp (hv j)
  choose t ht using hx
  let s := Finset.univ.biUnion t
  have hs (j : Fin (Form.bound p)) : v j ∈ M s :=
    hmono (Finset.subset_biUnion_of_mem t (Finset.mem_univ j)) (ht j)
  let v' := extend b (fun j : Fin (Form.bound p) => v j)
  have hv' (j : ℕ) : v' j ∈ M s := by
    by_cases h : j < Form.bound p
    · simpa [v', extend, h] using hs ⟨j, h⟩
    · simpa [v', extend, h] using hmono (Finset.empty_subset s) hb
  have hp (a : Z.{u}) : p.eval D E (Function.update v' i a) ↔
      p.eval D E (Function.update v i a) := by
    apply eval_congr
    intro j hj
    by_cases hij : j = i
    · simp [hij]
    · simp [Function.update_of_ne hij, v', extend, hj]
  obtain ⟨a, ha, hr⟩ := he
  obtain ⟨y, hy, hyr⟩ := (hM s).2.2 p i v' hv' ⟨a, ha, (hp a).mpr hr⟩
  exact ⟨y, Set.mem_iUnion.mpr ⟨s, hy⟩, (hp y).mp hyr⟩

/-- A trace satisfying the graph constraints yields a suitable target model.
Take the directed union of hulls seeded by finite pieces of that trace and the
prescribed countable set of parameters. -/
theorem transfer {κ θ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hθ : ℵ₀ < θ)
    {μ ε : Z.{u}} (hε : IsFamily μ ε infiniteOnly)
    (hS : countableSubsets μ infiniteOnly ∈ H κ) (hT : countableSubsets μ infiniteOnly ∈ H θ)
    {N a : Set Z.{u}} (hN : Suitable μ ε κ N) (ha : a.Countable) (had : a ⊆ H θ) :
    ∃ L, Suitable μ ε θ L ∧ a ⊆ L := by
  classical
  have hC : (countableSubsets μ infiniteOnly : Set Z.{u}).Nonempty :=
    ⟨_, model_registered_trace hε hS hN⟩
  let b : Z.{u} := ∅
  let E : Set Z.{u} := ε
  let M (t : Finset (μ : Set Z.{u})) :=
    hull (H θ) E b (a ∪ (support t : Set Z.{u}))
  have hD (t : Finset (μ : Set Z.{u})) : a ∪ (support t : Set Z.{u}) ⊆ H θ := by
    apply Set.union_subset had
    intro y hy
    exact H_trans θ (support_subset t hy) (mem_mu_of_S hθ hT hC)
  have hM (t : Finset (μ : Set Z.{u})) : Elem (H θ) E (M t) :=
    hull_elem (H_empty hθ) (hD t)
  have hct (t : Finset (μ : Set Z.{u})) : (M t).Countable := by
    apply hull_countable (ha.union ?_)
    rw [support, ZFSet.coe_range]
    exact Set.countable_range _
  have hmono {s t : Finset (μ : Set Z.{u})} (h : s ⊆ t) : M s ⊆ M t :=
    hull_mono (Set.union_subset_union le_rfl (ZFSet.coe_subset_coe.mpr (support_mono h)))
  have henum (t : Finset (μ : Set Z.{u})) : ∃ f : ℕ → M t, Function.Surjective f := by
    haveI : Nonempty (M t) := (hM t).2.1.to_subtype
    haveI : Countable (M t) := hct t
    exact exists_surjective_nat _
  choose e he using henum
  let f (n : ℕ) (t : Finset (μ : Set Z.{u})) := (e t n).val
  obtain ⟨g, hg, hvalid, hentry⟩ := exists_valid_code hκ hε hS hC f
  obtain ⟨x, hx, hxgood⟩ := exists_good_of_suitable hκ hε hS hN hg hvalid
  obtain ⟨hxsub, hxc, _⟩ := mem_countableSubsets.mp hx
  letI : Countable (x : Set Z.{u}) := hxc
  let emb : (x : Set Z.{u}) ↪ (μ : Set Z.{u}) := ⟨fun y => ⟨y.val, hxsub y.property⟩,
    fun _ _ heq => Subtype.ext (congrArg (fun y : (μ : Set Z.{u}) => y.val) heq)⟩
  let L := ⋃ t : Finset (x : Set Z.{u}), M (t.map emb)
  have hL : Elem (H θ) E L := elem_union_finsets (fun t => hM (t.map emb))
    (fun {_ _} h => hmono (Finset.map_subset_map.mpr h))
  have hLct : L.Countable := Set.countable_iUnion fun t => hct (t.map emb)
  have ht (t : Finset (x : Set Z.{u})) : support (t.map emb) ⊆ x := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_support.mp hy
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hz
    exact w.property
  have hout (y : Z.{u}) (hy : y ∈ L) (hy' : y ∈ μ ∨ y ∈ ε) :
      (y ∈ μ → y ∈ x) ∧ (y ∈ ε → x ∈ y) := by
    obtain ⟨t, hyt⟩ := Set.mem_iUnion.mp hy
    obtain ⟨n, hn⟩ := he (t.map emb) ⟨y, hyt⟩
    have hfy : f n (t.map emb) = y := congrArg Subtype.val hn
    have he' : entry g (numeral n) (support (t.map emb)) y :=
      hfy ▸ hentry n (t.map emb) (hfy.symm ▸ hy')
    refine hxgood (numeral n) (ZFSet.mem_range.mpr ⟨n, rfl⟩) _ ?_ (ht t) y he'
    rw [support, ZFSet.coe_range]
    exact Set.finite_range _
  have hxL : (x : Set Z.{u}) ⊆ L := by
    intro y hy
    let t : Finset (x : Set Z.{u}) := {⟨y, hy⟩}
    refine Set.mem_iUnion.mpr ⟨t, subset_hull (Set.mem_insert_of_mem _ (Or.inr ?_))⟩
    exact mem_support.mpr ⟨emb ⟨y, hy⟩, Finset.mem_map.mpr ⟨⟨y, hy⟩, by simp [t], rfl⟩, rfl⟩
  have htrace : μ.sep (· ∈ L) = x := by
    ext y
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨hyμ, hyL⟩ => (hout y hyL (Or.inl hyμ)).1 hyμ,
      fun hy => ⟨hxsub hy, hxL hy⟩⟩
  refine ⟨L, ⟨hLct, hL, ?_⟩, ?_⟩
  · intro y hy hyε
    rw [htrace]
    exact (hout y hy (Or.inr hyε)).2 hyε
  · intro y hy
    exact Set.mem_iUnion.mpr ⟨∅, subset_hull (Set.mem_insert_of_mem _ (Or.inl hy))⟩

theorem nontrivial_of_single {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    {μ ε : Z.{u}} (hε : IsFamily μ ε infiniteOnly)
    (hS : countableSubsets μ infiniteOnly ∈ H κ) {N : Set Z.{u}} (hN : Suitable μ ε κ N) :
    Nontrivial μ ε := by
  obtain ⟨ρ, hρ⟩ := H_eventually ε
  refine ⟨ρ, fun θ hθ _ hθ' => ?_⟩
  have hεθ := H_mono hθ hρ
  obtain ⟨L, hL, hsub⟩ := transfer hκ hθ' hε hS (H_trans θ hε.1 hεθ) hN
    (Set.countable_singleton ε) (Set.singleton_subset_iff.mpr hεθ)
  exact ⟨L, hL, hsub (Set.mem_singleton _)⟩

theorem source_of_nontrivial {μ ε : Z.{u}} (hε : IsFamily μ ε infiniteOnly)
    (h : Nontrivial μ ε) :
    ∃ κ : Cardinal.{u}, ℵ₀ < κ ∧ countableSubsets μ infiniteOnly ∈ H κ ∧ ∃ N, Suitable μ ε κ N := by
  obtain ⟨ρ, hρ⟩ := h
  let κ := Order.succ (max ρ ℵ₀)
  have hle : ℵ₀ ≤ max ρ ℵ₀ := le_max_right _ _
  have hlt : ℵ₀ < κ := hle.trans_lt (Order.lt_succ _)
  obtain ⟨N, hN, hNε⟩ := hρ κ ((le_max_left _ _).trans (Order.le_succ _))
    (Cardinal.isRegular_succ hle) hlt
  exact ⟨κ, hlt, H_trans κ hε.1 (hN.2.1.1 hNε), N, hN⟩

theorem unbounded {θ : Cardinal.{u}} (hθ : ℵ₀ < θ)
    {μ ε : Z.{u}} (hε : IsFamily μ ε infiniteOnly) (hT : ε ∈ H θ)
    (h : Nontrivial μ ε) {a : Set Z.{u}} (ha : a.Countable) (had : a ⊆ H θ) :
    ∃ L, Suitable μ ε θ L ∧ ε ∈ L ∧ a ⊆ L := by
  obtain ⟨κ, hκ, hS, N, hN⟩ := source_of_nontrivial hε h
  obtain ⟨L, hL, hsub⟩ := transfer hκ hθ hε hS (H_trans θ hε.1 hT) hN
    (ha.insert ε) (Set.insert_subset hT had)
  exact ⟨L, hL, hsub (Set.mem_insert _ _), fun _ hx => hsub (Set.mem_insert_of_mem _ hx)⟩

end OMA.P_mo_492156

open OMA.P_mo_492156

theorem OMA.solution : type_of% @OMA.S_mo_492156.main := by
  intro μ ε infiniteOnly hε
  refine ⟨fun κ _ hκ hT h a ha had => unbounded hκ hε hT h ha had, ?_, ?_⟩
  · intro κ _ hκ hT
    constructor
    · intro h
      obtain ⟨L, hL, hLε, _⟩ := unbounded hκ hε hT h Set.countable_empty (Set.empty_subset _)
      exact ⟨L, hL, hLε⟩
    · rintro ⟨N, hN, _⟩
      exact nontrivial_of_single hκ hε (H_trans κ hε.1 hT) hN
  · intro θ _ hθ hT
    constructor
    · intro h
      obtain ⟨κ, hκ, hS, N, hN⟩ := source_of_nontrivial hε h
      obtain ⟨L, hL, _⟩ := transfer hκ hθ hε hS hT hN Set.countable_empty (Set.empty_subset _)
      exact ⟨L, hL⟩
    · rintro ⟨N, hN⟩
      exact nontrivial_of_single hθ hε hT hN
