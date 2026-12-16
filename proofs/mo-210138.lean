import OMAStatements.S_mo_210138

open OMA.S_mo_210138
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace OMA.P_mo_210138

variable {m n : ℕ}

private abbrev east (a : Fin m) : Slot m n := .inl a
private abbrev north (b : Fin n) : Slot m n := .inr (.inl b)
private abbrev cell (a : Fin m) (b : Fin n) : Slot m n := .inr (.inr (a, b))

/-- Replaces two incoming increments and a fresh weight at a single corner. -/
private def flipCell (a : Fin m) (b : Fin n) (s : Weights m n) : Weights m n
  | .inl x => if x = a then s (cell a b) + (s (east a) - s (north b)) else s (east x)
  | .inr (.inl y) =>
      if y = b then s (cell a b) + (s (north b) - s (east a)) else s (north y)
  | .inr (.inr (x, y)) =>
      if x = a ∧ y = b then min (s (east a)) (s (north b)) else s (cell x y)

@[simp] private lemma flip_east (a x : Fin m) (b : Fin n) (s : Weights m n) :
    flipCell a b s (east x) =
      if x = a then s (cell a b) + (s (east a) - s (north b)) else s (east x) := rfl

@[simp] private lemma flip_north (a : Fin m) (b y : Fin n) (s : Weights m n) :
    flipCell a b s (north y) =
      if y = b then s (cell a b) + (s (north b) - s (east a)) else s (north y) := rfl

@[simp] private lemma flip_bulk (a x : Fin m) (b y : Fin n) (s : Weights m n) :
    flipCell a b s (cell x y) =
      if x = a ∧ y = b then min (s (east a)) (s (north b)) else s (cell x y) := rfl

private lemma flip_involutive (a : Fin m) (b : Fin n) :
    Function.Involutive (flipCell a b) := by
  intro s
  have hmin : min (s (cell a b) + (s (east a) - s (north b)))
      (s (cell a b) + (s (north b) - s (east a))) = s (cell a b) := by omega
  funext t
  rcases t with x | y
  · by_cases h : x = a
    · subst x
      simp only [flip_east, flip_north, flip_bulk, if_pos, and_self, east, north]
      omega
    · simp [flip_east, h]
  · rcases y with y | ⟨x, y⟩
    · by_cases h : y = b
      · subst y
        simp only [flip_east, flip_north, flip_bulk, if_pos, and_self, east, north]
        omega
      · simp [flip_north, h]
    · by_cases h : x = a ∧ y = b
      · obtain ⟨rfl, rfl⟩ := h
        simpa only [flip_east, flip_north, flip_bulk, if_pos, and_self] using hmin
      · simp [flip_bulk, h]

private def exponent {m n : ℕ} : Slot m n → ℕ
  | .inr (.inr _) => 2
  | _ => 1

private noncomputable def probability {m n : ℕ} : Slot m n → unitInterval
  | .inr (.inr _) => bulkProb
  | _ => boundaryProb

private lemma siteLaw_eq (x : Slot m n) : siteLaw x = geometricMeasure (probability x) := by
  rcases x with a | b
  · rfl
  · cases b <;> rfl

private instance (x : Slot m n) : IsProbabilityMeasure (siteLaw x) := by
  rw [siteLaw_eq]
  infer_instance

private lemma site_mass (x : Slot m n) (k : ℕ) :
    siteLaw x {k} = (ENNReal.ofReal (1 / 2)) ^ (exponent x * k) *
      ENNReal.ofReal (probability x) := by
  have hne : probability x ≠ 0 := by
    intro h
    have h' := congrArg (fun p : unitInterval => (p : ℝ)) h
    rcases x with a | b
    · norm_num [probability, boundaryProb] at h'
    · cases b <;> norm_num [probability, boundaryProb, bulkProb] at h'
  have hq : 1 - (probability x : ℝ) = (1 / 2 : ℝ) ^ exponent x := by
    rcases x with a | b
    · norm_num [probability, exponent, boundaryProb]
    · cases b <;> norm_num [probability, exponent, boundaryProb, bulkProb]
  rw [siteLaw_eq, geometricMeasure_singleton hne, hq, ← pow_mul,
    ENNReal.ofReal_mul' (probability x).2.1, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma rectangle_mass (s : Weights m n) :
    rectangleLaw m n {s} =
      (ENNReal.ofReal (1 / 2)) ^ (∑ x : Slot m n, exponent x * s x) *
      ∏ x : Slot m n, ENNReal.ofReal (probability x) := by
  unfold rectangleLaw
  rw [Measure.pi_singleton]
  simp_rw [site_mass]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma flip_exponent (a : Fin m) (b : Fin n) (s : Weights m n) :
    (∑ x : Slot m n, exponent x * flipCell a b s x) =
      ∑ x : Slot m n, exponent x * s x := by
  let picked : Finset (Slot m n) := {east a, north b, cell a b}
  have split (f : Slot m n → ℕ) :
      ∑ x, f x = (∑ x ∈ Finset.univ \ picked, f x) +
        (f (east a) + f (north b) + f (cell a b)) := by
    have h := Finset.sum_sdiff (f := f) (Finset.subset_univ picked)
    simpa [picked, add_assoc, add_left_comm, add_comm] using h.symm
  rw [split, split]
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    have h : x ∉ picked := (Finset.mem_sdiff.mp hx).2
    rcases x with x | y
    · have hn : x ≠ a := by simpa [picked] using h
      simp [flip_east, hn]
    · rcases y with y | ⟨x, y⟩
      · have hn : y ≠ b := by simpa [picked] using h
        simp [flip_north, hn]
      · have hn : ¬ (x = a ∧ y = b) := by simpa [picked] using h
        simp [flip_bulk, hn]
  · simp only [exponent, one_mul, flip_east, flip_north, flip_bulk, if_pos, and_self]
    omega

private lemma flip_preserves (a : Fin m) (b : Fin n) :
    MeasurePreserving (flipCell a b) (rectangleLaw m n) (rectangleLaw m n) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun s => ?_⟩
  have preimage : flipCell a b ⁻¹' {s} = {flipCell a b s} := by
    ext y
    change flipCell a b y = s ↔ y = flipCell a b s
    constructor
    · intro h
      rw [← h, flip_involutive]
    · rintro rfl
      exact flip_involutive a b s
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton s), preimage,
    rectangle_mass, rectangle_mass, flip_exponent]

private def scanRow (b : Fin n) (s : Weights m n) : ℕ → Weights m n
  | 0 => s
  | k + 1 =>
      if h : k < m then flipCell ⟨k, h⟩ b (scanRow b s k) else scanRow b s k

private def scan (width start : ℕ) (s : Weights m n) : ℕ → Weights m n
  | 0 => s
  | l + 1 =>
      if hb : start + l < n then scanRow ⟨start + l, hb⟩ (scan width start s l) width
      else scan width start s l

private lemma scanRow_preserves (b : Fin n) (k : ℕ) :
    MeasurePreserving (fun s : Weights m n => scanRow b s k) (rectangleLaw m n)
      (rectangleLaw m n) := by
  induction k with
  | zero => exact MeasurePreserving.id _
  | succ k ih =>
    by_cases h : k < m
    · simpa only [scanRow, dif_pos h, Function.comp_def] using (flip_preserves ⟨k, h⟩ b).comp ih
    · simpa only [scanRow, dif_neg h] using ih

private lemma scan_preserves (width start l : ℕ) :
    MeasurePreserving (fun s : Weights m n => scan width start s l) (rectangleLaw m n)
      (rectangleLaw m n) := by
  induction l with
  | zero => exact MeasurePreserving.id _
  | succ l ih =>
    by_cases h : start + l < n
    · simpa only [scan, dif_pos h, Function.comp_def] using
        (scanRow_preserves (m := m) ⟨start + l, h⟩ width).comp ih
    · simpa only [scan, dif_neg h] using ih

private def hInc (w : Weights m n) (a b : ℕ) :=
  lastPassage w (a + 1) b - lastPassage w a b

private def vInc (w : Weights m n) (a b : ℕ) :=
  lastPassage w a (b + 1) - lastPassage w a b

private lemma pass_east_le (w : Weights m n) (a b : ℕ) :
    lastPassage w a b ≤ lastPassage w (a + 1) b := by
  cases b <;> simp only [lastPassage, passage] <;> omega

private lemma pass_north_le (w : Weights m n) (a b : ℕ) :
    lastPassage w a b ≤ lastPassage w a (b + 1) := by
  cases a <;> simp only [lastPassage, passage] <;> omega

private lemma corner_increments (w : Weights m n) (a b : ℕ) :
    hInc w a (b + 1) = interior w a b + (hInc w a b - vInc w a b) ∧
    vInc w (a + 1) b = interior w a b + (vInc w a b - hInc w a b) := by
  have h1 := pass_east_le w a b
  have h2 := pass_north_le w a b
  have h3 : lastPassage w (a + 1) (b + 1) =
      max (lastPassage w a (b + 1)) (lastPassage w (a + 1) b) + interior w a b := by
    simp only [lastPassage, passage]
  unfold hInc vInc
  constructor <;> omega

private structure RowResult (w s : Weights m n) (b : Fin n) (k : ℕ)
    (r : Weights m n) : Prop where
  eastDone : ∀ x : Fin m, (x : ℕ) < k → r (east x) = hInc w x ((b : ℕ) + 1)
  eastOld : ∀ x : Fin m, k ≤ (x : ℕ) → r (east x) = s (east x)
  northDone : r (north b) = vInc w k b
  northOld : ∀ y : Fin n, y ≠ b → r (north y) = s (north y)
  bulkOld : ∀ (x : Fin m) (y : Fin n), k ≤ (x : ℕ) ∨ y ≠ b →
    r (cell x y) = s (cell x y)

private lemma scanRow_correct (w s : Weights m n) (b : Fin n) (width : ℕ)
    (hw : width ≤ m)
    (hH : ∀ x : Fin m, (x : ℕ) < width → s (east x) = hInc w x b)
    (hV : s (north b) = vInc w 0 b)
    (hW : ∀ x : Fin m, s (cell x b) = w (cell x b)) :
    ∀ k ≤ width, RowResult w s b k (scanRow b s k) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨?_, fun _ _ => rfl, hV, fun _ _ => rfl, fun _ _ _ => rfl⟩
    intro x hx
    omega
  | succ k ih =>
    have ha : k < m := by omega
    let a : Fin m := ⟨k, ha⟩
    have hav : (a : ℕ) = k := rfl
    let r := scanRow b s k
    have hr : RowResult w s b k r := ih (by omega)
    have hx : r (east a) = hInc w k b :=
      (hr.eastOld a (by omega)).trans (hH a (by omega))
    have hy : r (north b) = vInc w k b := hr.northDone
    have hz : r (cell a b) = interior w k b := by
      rw [hr.bulkOld a b (Or.inl (by omega)), hW]
      simp [OMA.S_mo_210138.interior, ha, b.isLt, a]
    have hstep := corner_increments w k b
    have heq : scanRow b s (k + 1) = flipCell a b r := by simp [scanRow, ha, a, r]
    rw [heq]
    constructor
    · intro x hxk
      by_cases he : x = a
      · subst x
        simpa [hx, hy, hz, hav] using hstep.1.symm
      · have hne : (x : ℕ) ≠ k := fun heq => he (Fin.ext (heq.trans hav.symm))
        simp [he, hr.eastDone x (by omega)]
    · intro x hxk
      have he : x ≠ a := fun e => by
        rw [e] at hxk
        omega
      simp [he, hr.eastOld x (by omega)]
    · simpa [hx, hy, hz] using hstep.2.symm
    · intro y hyb
      simp [hyb, hr.northOld y hyb]
    · intro x y h
      have hne : ¬ (x = a ∧ y = b) := by
        rintro ⟨rfl, rfl⟩
        rcases h with h | h
        · omega
        · exact h rfl
      rw [flip_bulk, if_neg hne]
      exact hr.bulkOld x y (h.imp (by omega) id)

private structure Ready (w s : Weights m n) (width row : ℕ) : Prop where
  eastAt : ∀ x : Fin m, (x : ℕ) < width → s (east x) = hInc w x row
  northFresh : ∀ y : Fin n, row ≤ (y : ℕ) → s (north y) = w (north y)
  bulkFresh : ∀ (x : Fin m) (y : Fin n), row ≤ (y : ℕ) → s (cell x y) = w (cell x y)

private lemma ready_initial (w : Weights m n) (width : ℕ) : Ready w w width 0 := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ _ => rfl⟩
  intro x _
  simp [hInc, lastPassage, passage, axisH, x.isLt]

private lemma initial_north (w : Weights m n) (y : Fin n) :
    w (north y) = vInc w 0 y := by
  simp [vInc, lastPassage, passage, axisV, y.isLt]

private structure ScanResult (w s : Weights m n) (width start l : ℕ)
    (r : Weights m n) : Prop where
  ready : Ready w r width (start + l)
  eastOld : ∀ x : Fin m, width ≤ (x : ℕ) → r (east x) = s (east x)
  northDone : ∀ y : Fin n, start ≤ (y : ℕ) → (y : ℕ) < start + l →
    r (north y) = vInc w width y

private lemma scan_correct (w s : Weights m n) (width start : ℕ)
    (hw : width ≤ m) (hs : Ready w s width start) :
    ∀ l, start + l ≤ n → ScanResult w s width start l (scan width start s l) := by
  intro l hl
  induction l with
  | zero =>
    refine ⟨by simpa [scan] using hs, fun _ _ => rfl, ?_⟩
    intro y hy1 hy2
    omega
  | succ l ih =>
    have hb : start + l < n := by omega
    let b : Fin n := ⟨start + l, hb⟩
    have hbv : (b : ℕ) = start + l := rfl
    let r := scan width start s l
    have hr : ScanResult w s width start l r := ih (by omega)
    have hrV : r (north b) = vInc w 0 b :=
      (hr.ready.northFresh b (by omega)).trans (initial_north w b)
    have hrW (x : Fin m) : r (cell x b) = w (cell x b) :=
      hr.ready.bulkFresh x b (by omega)
    have row := scanRow_correct w r b width hw (by simpa [hbv] using hr.ready.eastAt) hrV hrW
      width le_rfl
    have heq : scan width start s (l + 1) = scanRow b r width := by simp [scan, hb, b, r]
    rw [heq]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      simpa [hbv, Nat.add_assoc] using row.eastDone x hx
    · intro y hy
      have hne : y ≠ b := fun e => by rw [e] at hy; omega
      exact (row.northOld y hne).trans (hr.ready.northFresh y (by omega))
    · intro x y hy
      have hne : y ≠ b := fun e => by rw [e] at hy; omega
      exact (row.bulkOld x y (.inr hne)).trans (hr.ready.bulkFresh x y (by omega))
    · intro x hx
      exact (row.eastOld x hx).trans (hr.eastOld x hx)
    · intro y hy1 hy2
      by_cases hne : y = b
      · subst y
        exact row.northDone
      · have hv : (y : ℕ) ≠ start + l := fun h => hne (Fin.ext (h.trans hbv.symm))
        exact (row.northOld y hne).trans (hr.northDone y hy1 (by omega))

private def selected (i j d : ℕ) : Fin d ⊕ Fin d ↪ Slot (i + d) (j + d) where
  toFun
    | .inl a => east ⟨i + a.val, by have := a.isLt; omega⟩
    | .inr b => north ⟨j + b.val, by have := b.isLt; omega⟩
  inj' := by
    intro a b hab
    rcases a with a | a <;> rcases b with b | b
    · change east (m := i + d) (n := j + d) ⟨i + a.val, _⟩ =
        east ⟨i + b.val, _⟩ at hab
      simp only [Sum.inl.injEq, Fin.mk.injEq, Nat.add_left_cancel_iff] at hab
      exact congrArg Sum.inl (Fin.ext hab)
    · cases hab
    · cases hab
    · change north (m := i + d) (n := j + d) ⟨j + a.val, _⟩ =
        north ⟨j + b.val, _⟩ at hab
      simp only [Sum.inr.injEq, Sum.inl.injEq, Fin.mk.injEq, Nat.add_left_cancel_iff] at hab
      exact congrArg Sum.inr (Fin.ext hab)

private lemma map_selected {α ι : Type} [Fintype α] [Fintype ι] (e : α ↪ ι)
    (μ : ι → Measure ℕ) [∀ x, IsProbabilityMeasure (μ x)] :
    (Measure.pi μ).map (fun (s : ι → ℕ) a => s (e a)) =
      Measure.pi (fun a => μ (e a)) := by
  classical
  apply Measure.ext_of_singleton
  intro z
  let v := Function.extend e z (fun _ => 0)
  have hv (a : α) : v (e a) = z a := e.injective.extend_apply _ _ _
  have hpre : (fun (s : ι → ℕ) a => s (e a)) ⁻¹' {z} =
      (↑(Finset.univ.map e) : Set ι).pi (fun x => {v x}) := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.mem_coe,
      Finset.mem_map, Finset.mem_univ, true_and, forall_exists_index]
    constructor
    · intro hs _ a ha
      subst ha
      rw [hv]
      exact congrFun hs a
    · intro hs
      funext a
      simpa [hv] using hs (e a) a rfl
  rw [Measure.map_apply (measurable_of_countable _) (MeasurableSet.singleton z), hpre,
    Measure.pi_pi_finset, Finset.prod_map, Measure.pi_singleton]
  exact Finset.prod_congr rfl (fun a _ => by simp [hv])

private lemma telescopes (f : ℕ → ℤ) (start d : ℕ) :
    (∑ a : Fin d, (f (start + a.val + 1) - f (start + a.val))) =
      f (start + d) - f start := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [Nat.add_assoc]
    omega

private def sweep (i j d : ℕ) (w : Weights (i + d) (j + d)) : Weights (i + d) (j + d) :=
  scan i j (scan (i + d) 0 w j) d

private lemma sweep_difference (i j d : ℕ) (w : Weights (i + d) (j + d)) :
    (lastPassage w (i + d) j : ℤ) - (lastPassage w i (j + d) : ℤ) =
      signedSum d (fun a => sweep i j d w (selected i j d a)) := by
  let r := scan (i + d) 0 w j
  have h1 : ScanResult w w (i + d) 0 j r :=
    scan_correct w w _ _ le_rfl (ready_initial w _) _ (by omega)
  have hReady : Ready w r i j := by
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · simpa using h1.ready.eastAt x (by omega)
    · simpa using h1.ready.northFresh
    · simpa using h1.ready.bulkFresh
  have h2 : ScanResult w r i j d (sweep i j d w) :=
    scan_correct w r i j (by omega) hReady d le_rfl
  have hh (a : Fin d) :
      (sweep i j d w (selected i j d (.inl a)) : ℤ) =
        (lastPassage w (i + a.val + 1) j : ℤ) - (lastPassage w (i + a.val) j : ℤ) := by
    have ha : i + a.val < i + d := by have := a.isLt; omega
    let x : Fin (i + d) := ⟨i + a.val, ha⟩
    have hx : i ≤ (x : ℕ) := by dsimp [x]; omega
    change (sweep i j d w (east x) : ℤ) = _
    rw [h2.eastOld x hx, h1.ready.eastAt x ha]
    simpa [hInc, x] using Int.ofNat_sub (pass_east_le w (i + a.val) j)
  have hv (b : Fin d) :
      (sweep i j d w (selected i j d (.inr b)) : ℤ) =
        (lastPassage w i (j + b.val + 1) : ℤ) - (lastPassage w i (j + b.val) : ℤ) := by
    have hb : j + b.val < j + d := by have := b.isLt; omega
    let y : Fin (j + d) := ⟨j + b.val, hb⟩
    have hy : j ≤ (y : ℕ) := by dsimp [y]; omega
    change (sweep i j d w (north y) : ℤ) = _
    rw [h2.northDone y hy hb]
    simpa [vInc, y] using Int.ofNat_sub (pass_north_le w i (j + b.val))
  unfold signedSum
  simp_rw [hh, hv]
  rw [telescopes (fun a => (lastPassage w a j : ℤ)),
    telescopes (fun b => (lastPassage w i b : ℤ))]
  omega

lemma stationary (i j d : ℕ) :
    (rectangleLaw (i + d) (j + d)).map
      (fun w => (lastPassage w (i + d) j : ℤ) - (lastPassage w i (j + d) : ℤ)) =
      differenceLaw d := by
  let e := selected i j d
  let projection (s : Weights (i + d) (j + d)) (a : Fin d ⊕ Fin d) := s (e a)
  have hp : (rectangleLaw (i + d) (j + d)).map projection =
      Measure.pi (fun _ : Fin d ⊕ Fin d => geometricMeasure boundaryProb) := by
    unfold rectangleLaw
    rw [show projection = (fun (s : Weights (i+d) (j+d)) a => s (e a)) from rfl,
      map_selected e siteLaw]
    congr 1
    funext a
    cases a <;> rfl
  have hs : MeasurePreserving (sweep i j d)
      (rectangleLaw (i + d) (j + d)) (rectangleLaw (i + d) (j + d)) :=
    (scan_preserves i j d).comp (scan_preserves (i + d) 0 j)
  have hf : (fun w => (lastPassage w (i + d) j : ℤ) - (lastPassage w i (j + d) : ℤ)) =
      signedSum d ∘ projection ∘ sweep i j d := funext (sweep_difference i j d)
  rw [hf, ← Measure.map_map (measurable_of_countable (signedSum d))
    (measurable_of_countable (projection ∘ sweep i j d)),
    ← Measure.map_map (measurable_of_countable projection) (measurable_of_countable (sweep i j d)),
    hs.map_eq, hp, differenceLaw]

end OMA.P_mo_210138

theorem OMA.solution : type_of% @OMA.S_mo_210138.main :=
  OMA.P_mo_210138.stationary
