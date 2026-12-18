import OMAStatements.S_mo_356070

open OMA.S_mo_356070
open scoped Matrix Kronecker

namespace OMA.P_mo_356070

/-! Correctness of the weighted cusp-order search at a general level. -/

/-- The arithmetic eta-quotient test expressed in the two endpoint rows
and the nonnegativity of the cusp orders. -/
def orderTest {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (twiceWeight : ℕ) (zeroCusp infinityCusp : Fin n) (r : Fin n → ℤ) : Prop :=
  (∑ i, r i) = twiceWeight ∧
    24 ∣ (A *ᵥ r) zeroCusp ∧ 24 ∣ (A *ᵥ r) infinityCusp ∧
    ∀ i, 0 ≤ (A *ᵥ r) i

/-- Correctness of the order-based enumeration given the inverse and the
weighted column identity. These two identities are checked by finite matrix arithmetic. -/
def GeneralCorrectness : Prop :=
  ∀ (n : ℕ) (A inverse : Matrix (Fin n) (Fin n) ℤ) (scale index twiceWeight : ℕ)
    (weights : Fin n → ℕ) (zeroCusp infinityCusp : Fin n),
    0 < scale → 0 < index → (∀ i, 0 < weights i) →
    A * inverse = (scale : ℤ) • 1 → inverse * A = (scale : ℤ) • 1 →
    (∀ j, ∑ i, (weights i : ℤ) * A i j = (index : ℤ)) →
    ∀ r, r ∈ enumerate inverse scale index twiceWeight weights zeroCusp infinityCusp ↔
      orderTest A twiceWeight zeroCusp infinityCusp r

lemma mem_cuspGrid (n : ℕ) (u : Fin n → ℕ) (budget : ℕ) (y : Fin n → ℕ)
    (hu : ∀ i, 0 < u i) :
    y ∈ cuspGrid n u budget ↔ (∑ i, u i * y i) = budget := by
  induction n generalizing budget with
  | zero =>
    have he : y = Fin.elim0 := funext fun i => Fin.elim0 i
    subst y
    simp [cuspGrid, Finset.univ_eq_empty, eq_comm]
  | succ n ih =>
    simp only [cuspGrid, List.mem_flatMap, List.mem_map, List.mem_range, Fin.sum_univ_succ]
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩
      have ha' : u 0 * a ≤ budget := by
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le (hu 0)).mp (Nat.lt_succ_iff.mp ha)
      have hv' := (ih (fun i => u i.succ) (budget - u 0 * a) v (fun i => hu i.succ)).mp hv
      simp only [Fin.cons_zero, Fin.cons_succ, hv', Nat.add_sub_of_le ha']
    · intro hsum
      have ha : u 0 * y 0 ≤ budget := by omega
      refine ⟨y 0, Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le (hu 0)).mpr
        (by simpa only [Nat.mul_comm] using ha)), fun i => y i.succ, ?_, ?_⟩
      · apply (ih (fun i => u i.succ) _ _ (fun i => hu i.succ)).mpr
        omega
      · funext i
        exact Fin.cases rfl (fun _ => rfl) i

lemma weighted_orders {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (index : ℕ)
    (u : Fin n → ℕ) (h : ∀ j, ∑ i, (u i : ℤ) * A i j = (index : ℤ))
    (r : Fin n → ℤ) :
    ∑ i, (u i : ℤ) * (A *ᵥ r) i = (index : ℤ) * ∑ j, r j := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, h]

lemma cast_order_sum {n : ℕ} (u y : Fin n → ℕ) :
    (∑ i, (u i : ℤ) * (y i : ℤ)) = ((∑ i, u i * y i : ℕ) : ℤ) := by
  exact_mod_cast rfl

lemma general_correctness : GeneralCorrectness := by
  intro n A inverse scale index twiceWeight u zeroCusp infinityCusp hs hi hu hab hba hweights r
  have hs' : (scale : ℤ) ≠ 0 := by omega
  have hi' : (index : ℤ) ≠ 0 := by omega
  have scale_left (y : Fin n → ℤ) :
      A *ᵥ (inverse *ᵥ y) = (scale : ℤ) • y := by
    rw [Matrix.mulVec_mulVec, hab, Matrix.smul_mulVec, Matrix.one_mulVec]
  have scale_right (v : Fin n → ℤ) :
      inverse *ᵥ (A *ᵥ v) = (scale : ℤ) • v := by
    rw [Matrix.mulVec_mulVec, hba, Matrix.smul_mulVec, Matrix.one_mulVec]
  have decode_correct (y : Fin n → ℕ)
      (hy : ∀ i, (scale : ℤ) ∣ (inverse *ᵥ (fun j => (y j : ℤ))) i) :
      A *ᵥ recover inverse scale y = (fun i => (y i : ℤ)) := by
    let yZ : Fin n → ℤ := fun i => y i
    have hsY : inverse *ᵥ yZ = (scale : ℤ) • recover inverse scale y := by
      funext i
      exact (Int.mul_ediv_cancel_of_dvd (hy i)).symm
    have h := scale_left yZ
    rw [hsY, Matrix.mulVec_smul] at h
    funext i
    have hh := congrFun h i
    change (scale : ℤ) * (A *ᵥ recover inverse scale y) i = (scale : ℤ) * y i at hh
    exact mul_left_cancel₀ hs' hh
  unfold enumerate
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨y, hy, hp⟩
    split at hp
    next hc =>
      have he : recover inverse scale y = r := Option.some.inj hp
      subst r
      have hdec := decode_correct y hc.2.2
      have hsum := weighted_orders A index u hweights (recover inverse scale y)
      rw [hdec, cast_order_sum, (mem_cuspGrid n u _ y hu).mp hy, Nat.cast_mul] at hsum
      refine ⟨(mul_left_cancel₀ hi' hsum).symm, ?_, ?_, ?_⟩
      · rw [hdec]
        change (24 : ℤ) ∣ (y zeroCusp : ℤ)
        exact_mod_cast hc.1
      · rw [hdec]
        change (24 : ℤ) ∣ (y infinityCusp : ℤ)
        exact_mod_cast hc.2.1
      · rw [hdec]
        exact fun i => Int.natCast_nonneg _
    next => simp at hp
  · rintro ⟨hw, hzero, hinf, hn⟩
    let y : Fin n → ℕ := fun i => ((A *ᵥ r) i).toNat
    have hy : (fun i => (y i : ℤ)) = A *ᵥ r := funext fun i => Int.toNat_of_nonneg (hn i)
    refine ⟨y, ?_, ?_⟩
    · apply (mem_cuspGrid n u _ y hu).mpr
      have hsum := weighted_orders A index u hweights r
      rw [← hy, cast_order_sum, hw] at hsum
      exact_mod_cast hsum
    · have hsY (i : Fin n) :
          (inverse *ᵥ (fun j => (y j : ℤ))) i = (scale : ℤ) * r i := by
        rw [hy, scale_right]
        rfl
      have h₁ : (24 : ℤ) ∣ (y zeroCusp : ℤ) := by
        rw [congrFun hy zeroCusp]
        exact hzero
      have h₂ : (24 : ℤ) ∣ (y infinityCusp : ℤ) := by
        rw [congrFun hy infinityCusp]
        exact hinf
      have hp : 24 ∣ y zeroCusp ∧ 24 ∣ y infinityCusp ∧
          ∀ i, (scale : ℤ) ∣ (inverse *ᵥ (fun j => (y j : ℤ))) i :=
        ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, fun i => ⟨r i, hsY i⟩⟩
      rw [if_pos hp]
      congr 1
      funext i
      unfold recover
      rw [hsY]
      exact Int.mul_ediv_cancel_left _ hs'

lemma endpoint_entries (N d : ℕ) (hN : 0 < N) (hd : d ∣ N) :
    orderEntry N 1 d = N / d ∧ orderEntry N N d = d := by
  have hgg : Nat.gcd (N * N) N = N :=
    Nat.gcd_eq_right_iff_dvd.mpr (dvd_mul_right _ _)
  have hgd : Nat.gcd N d = d := Nat.gcd_eq_right_iff_dvd.mpr hd
  constructor
  · simp [orderEntry]
  · simp [orderEntry, hgg, hgd, Nat.div_self hN, pow_two,
      Nat.mul_div_cancel_left d (Nat.pos_of_dvd_of_pos hd hN)]

lemma eta_enumeration : EtaEnumeration := by
  intro N n d zeroCusp infinityCusp inverse scale index twiceWeight weights
    hN _ hDiv hz hInf _ hScale hIndex hWeights A hAB hBA hVal r
  have hd (i : Fin n) : d i ∣ N :=
    Nat.dvd_of_mem_divisors ((hDiv (d i)).mpr ⟨i, rfl⟩)
  have h₀ (i : Fin n) : A zeroCusp i = (N / d i : ℕ) := by
    show (orderEntry N (d zeroCusp) (d i) : ℤ) = _
    rw [hz, (endpoint_entries N (d i) hN (hd i)).1]
  have h₁ (i : Fin n) : A infinityCusp i = d i := by
    show (orderEntry N (d infinityCusp) (d i) : ℤ) = _
    rw [hInf, (endpoint_entries N (d i) hN (hd i)).2]
  rw [general_correctness n A inverse scale index twiceWeight weights zeroCusp infinityCusp
    hScale hIndex hWeights hAB hBA hVal]
  simp only [orderTest, admissible, Matrix.mulVec, dotProduct, h₀, h₁]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨a,c,b,e⟩, fun ⟨a,b,c,e⟩ => ⟨a,c,b,e⟩⟩

/-! Computation for weight three halves and level dividing sixty. -/

abbrev Index := Fin 3 × Fin 4
abbrev Vector := Index → ℤ
abbrev Quad (α : Type) := α × α × α × α
abbrev Orders := Quad ℕ × Quad ℕ × Quad ℕ

def quadSum (q : Quad ℕ) : ℕ := q.1 + q.2.1 + q.2.2.1 + q.2.2.2

def mapQuad (f : α → β) (q : Quad α) : Quad β :=
  (f q.1, f q.2.1, f q.2.2.1, f q.2.2.2)

def addQuad (x y : Quad ℤ) : Quad ℤ :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, x.2.2.2 + y.2.2.2)

def subQuad (x y : Quad ℤ) : Quad ℤ :=
  (x.1 - y.1, x.2.1 - y.2.1, x.2.2.1 - y.2.2.1, x.2.2.2 - y.2.2.2)

def readQuad (x : Quad α) : Fin 4 → α := ![x.1, x.2.1, x.2.2.1, x.2.2.2]

def modQuad (n : ℤ) (x : Quad ℤ) : Quad ℤ := mapQuad (· % n) x

def pairs (xs : List α) (ys : α → List β) : List (α × β) :=
  xs.flatMap fun a => (ys a).map fun b => (a, b)

lemma mem_pairs {xs : List α} {ys : α → List β} {a : α} {b : β} :
    (a, b) ∈ pairs xs ys ↔ a ∈ xs ∧ b ∈ ys a := by
  simp [pairs, List.mem_flatMap]

lemma nodup_pairs {xs : List α} {ys : α → List β} (hx : xs.Nodup)
    (hy : ∀ a ∈ xs, (ys a).Nodup) : (pairs xs ys).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun a ha => (hy a ha).map (fun _ _ h => congrArg Prod.snd h), ?_⟩
  apply hx.imp
  intro a b hab q ha hb
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, _, h⟩ := List.mem_map.mp hb
  exact hab (congrArg Prod.fst h).symm

def triples (b : ℕ) : List (ℕ × ℕ × ℕ) :=
  pairs (List.range (b + 1)) fun d =>
    pairs (List.range (b - d + 1)) fun c =>
      List.range (b - d - c + 1)

lemma mem_triples (b d c k : ℕ) :
    (d, c, k) ∈ triples b ↔ d + c + k ≤ b := by
  simp only [triples, mem_pairs, List.mem_range]
  omega

lemma nodup_triples (b : ℕ) : (triples b).Nodup := by
  apply nodup_pairs List.nodup_range
  intro d _
  exact nodup_pairs List.nodup_range fun _ _ => List.nodup_range

def quads (b : ℕ) : List (Quad ℕ) :=
  pairs (List.range (b + 1)) fun a => triples (b - a)

lemma mem_quads (b : ℕ) (q : Quad ℕ) : q ∈ quads b ↔ quadSum q ≤ b := by
  obtain ⟨a, d, c, k⟩ := q
  simp only [quads, mem_pairs, List.mem_range, mem_triples, quadSum]
  omega

lemma nodup_quads (b : ℕ) : (quads b).Nodup :=
  nodup_pairs List.nodup_range fun a _ => nodup_triples (b - a)

def oddForward : Matrix (Fin 4) (Fin 4) ℤ :=
  !![15, 5, 3, 1; 5, 15, 1, 3; 3, 1, 15, 5; 1, 3, 5, 15]

def oddBackward : Matrix (Fin 4) (Fin 4) ℤ :=
  !![15, -5, -3, 1; -5, 15, 1, -3; -3, 1, 15, -5; 1, -3, -5, 15]

def twoForward : Matrix (Fin 3) (Fin 3) ℤ :=
  !![4, 2, 1; 1, 2, 1; 1, 2, 4]

def twoBackward : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -2, 0; -1, 5, -1; 0, -2, 2]

def A : Matrix Index Index ℤ := fun t d => orderEntry 60 (divisor60 t) (divisor60 d)

def B : Matrix Index Index ℤ := fun t d => twoBackward t.1 d.1 * oddBackward t.2 d.2

lemma A_factor :
    ∀ t d : Index, A t d = twoForward t.1 d.1 * oddForward t.2 d.2 := by
  simp only [Prod.forall]
  decide +kernel

lemma A_kronecker : A = twoForward ⊗ₖ oddForward := by
  ext t d
  exact A_factor t d

lemma B_kronecker : B = twoBackward ⊗ₖ oddBackward := rfl

lemma AB : A * B = (1152 : ℤ) • (1 : Matrix Index Index ℤ) := by
  have ht : twoForward * twoBackward = (6 : ℤ) • 1 := by decide
  have ho : oddForward * oddBackward = (192 : ℤ) • 1 := by decide
  rw [A_kronecker, B_kronecker, ← Matrix.mul_kronecker_mul, ht, ho, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
  rfl

lemma BA : B * A = (1152 : ℤ) • (1 : Matrix Index Index ℤ) := by
  have ht : twoBackward * twoForward = (6 : ℤ) • 1 := by decide
  have ho : oddBackward * oddForward = (192 : ℤ) • 1 := by decide
  rw [A_kronecker, B_kronecker, ← Matrix.mul_kronecker_mul, ht, ho, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul]
  rfl

lemma colsum : ∀ d : Index, ∑ t : Index, A t d = 144 := by decide

lemma end_rows : ∀ d : Index,
    A (0, 0) d = (60 / divisor60 d : ℕ) ∧ A (2, 3) d = divisor60 d := by decide

lemma sum_orders (r : Vector) : ∑ t, (A *ᵥ r) t = 144 * ∑ i, r i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [← Finset.sum_mul, colsum]

lemma transformBlocks (U V W : Fin 4 → ℤ) (r : Vector)
    (hU : ∀ i, U i = ∑ j, oddForward i j * r (0, j))
    (hV : ∀ i, V i = ∑ j, oddForward i j * r (1, j))
    (hW : ∀ i, W i = ∑ j, oddForward i j * r (2, j)) (i : Fin 4) :
    (A *ᵥ r) (0, i) = 4 * U i + 2 * V i + W i ∧
    (A *ᵥ r) (1, i) = U i + 2 * V i + W i ∧
    (A *ᵥ r) (2, i) = U i + 2 * V i + 4 * W i := by
  simp only [Matrix.mulVec, dotProduct, A_factor, Fintype.sum_prod_type, Fin.sum_univ_three,
    twoForward, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.of_apply, Matrix.tail_cons, hU, hV, hW]
  simp only [Finset.mul_sum, mul_assoc, one_mul, eq_self, and_self]

def P (q : Quad ℤ) : Quad ℤ :=
  let (a, b, c, d) := q
  (15 * a - 5 * b - 3 * c + d, -5 * a + 15 * b + c - 3 * d,
    -3 * a + b + 15 * c - 5 * d, a - 3 * b - 5 * c + 15 * d)

def castQuad (q : Quad ℕ) : Quad ℤ := mapQuad Int.ofNat q

def shift (s : Bool) : Quad ℤ := if s then (18, 6, 18, 6) else (6, 18, 6, 18)

def middleTarget (s : Bool) (m : Quad ℕ) : Quad ℤ :=
  addQuad (P (castQuad m)) (if s then (8, 0, 8, 0) else (0, 8, 0, 8))

def encode (s : Bool) (o : Orders) : Vector :=
  let x := mapQuad (fun n : ℕ => 24 * (n : ℤ)) o.1
  let m := addQuad (mapQuad (fun n : ℕ => 24 * (n : ℤ)) o.2.1) (shift s)
  let z := mapQuad (fun n : ℕ => 24 * (n : ℤ)) o.2.2
  fun i => ![readQuad x, readQuad m, readQuad z] i.1 i.2

def decode (y : Vector) : Vector := fun i => (B *ᵥ y) i / 1152

def intOrders (y : Vector) : Prop := ∀ i, 1152 ∣ (B *ᵥ y) i

lemma B_scaled (r : Vector) : B *ᵥ (A *ᵥ r) = (1152 : ℤ) • r := by
  rw [Matrix.mulVec_mulVec, BA, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma A_scaled (y : Vector) : A *ᵥ (B *ᵥ y) = (1152 : ℤ) • y := by
  rw [Matrix.mulVec_mulVec, AB, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma decode_encodeA (r : Vector) : decode (A *ᵥ r) = r := by
  funext i
  have hi := congrFun (B_scaled r) i
  change (B *ᵥ (A *ᵥ r)) i = 1152 * r i at hi
  unfold decode
  omega

lemma encodeA_decode (y : Vector) (h : intOrders y) : A *ᵥ decode y = y := by
  have he : B *ᵥ y = (1152 : ℤ) • decode y := by
    funext i
    have hi := Int.emod_eq_zero_of_dvd (h i)
    change (B *ᵥ y) i = 1152 * ((B *ᵥ y) i / 1152)
    omega
  have hy := A_scaled y
  rw [he, Matrix.mulVec_smul] at hy
  funext i
  have hi := congrFun hy i
  change 1152 * (A *ᵥ decode y) i = 1152 * y i at hi
  omega

lemma encode_components (s : Bool) (o : Orders) (i : Fin 4) :
    encode s o (0, i) = 24 * readQuad (castQuad o.1) i ∧
    encode s o (1, i) = 24 * readQuad (castQuad o.2.1) i + readQuad (shift s) i ∧
    encode s o (2, i) = 24 * readQuad (castQuad o.2.2) i := by
  fin_cases i <;> exact ⟨rfl, rfl, rfl⟩

lemma encode_nonneg (s : Bool) (o : Orders) (i : Index) : 0 ≤ encode s o i := by
  rcases i with ⟨i, j⟩
  obtain ⟨h₀, h₁, h₂⟩ := encode_components s o j
  fin_cases i
  · change 0 ≤ encode s o (0, j)
    rw [h₀]
    exact mul_nonneg (by decide) (by fin_cases j <;> exact Int.natCast_nonneg _)
  · change 0 ≤ encode s o (1, j)
    rw [h₁]
    exact add_nonneg (mul_nonneg (by decide) (by fin_cases j <;> exact Int.natCast_nonneg _))
      (by cases s <;> fin_cases j <;> decide)
  · change 0 ≤ encode s o (2, j)
    rw [h₂]
    exact mul_nonneg (by decide) (by fin_cases j <;> exact Int.natCast_nonneg _)

lemma encode_sum (s : Bool) (o : Orders) :
    ∑ i, encode s o i =
      24 * ((quadSum o.1 : ℤ) + quadSum o.2.1 + quadSum o.2.2) + 48 := by
  cases s <;>
    simp [Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four, encode, readQuad, shift,
      addQuad, mapQuad, quadSum, Nat.cast_add] <;> ring

lemma encode_congr (s : Bool) (o : Orders) :
    (24 : ℤ) ∣ encode s o (0, 0) ∧ (24 : ℤ) ∣ encode s o (2, 3) := by
  simp only [encode_components, readQuad, castQuad, mapQuad, Matrix.cons_val_zero,
    Matrix.cons_val_three, dvd_mul_right, and_self]

lemma encode_injective : Function.Injective (fun s : Bool × Orders => encode s.1 s.2) := by
  rintro ⟨s, ⟨⟨a,b,c,d⟩, ⟨e,f,g,h⟩, ⟨j,k,l,m⟩⟩⟩
    ⟨t, ⟨⟨a',b',c',d'⟩, ⟨e',f',g',h'⟩, ⟨j',k',l',m'⟩⟩⟩ he
  have h0 := congrFun he (0, 0)
  have h1 := congrFun he (0, 1)
  have h2 := congrFun he (0, 2)
  have h3 := congrFun he (0, 3)
  have h4 := congrFun he (1, 0)
  have h5 := congrFun he (1, 1)
  have h6 := congrFun he (1, 2)
  have h7 := congrFun he (1, 3)
  have h8 := congrFun he (2, 0)
  have h9 := congrFun he (2, 1)
  have h10 := congrFun he (2, 2)
  have h11 := congrFun he (2, 3)
  cases s <;> cases t <;>
    simp only [encode, readQuad, shift, addQuad, mapQuad, Prod.mk.injEq, Bool.false_eq_true,
      Bool.true_eq_false, false_and, true_and, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      if_true, if_false] at * <;>
    omega

set_option maxRecDepth 4096 in
lemma B_encode (s : Bool) (o : Orders) (i : Fin 4) :
    let x := readQuad (P (castQuad o.1)) i
    let m := readQuad (middleTarget s o.2.1) i
    let z := readQuad (P (castQuad o.2.2)) i
    (B *ᵥ encode s o) (0, i) = 48 * (x - m) ∧
    (B *ᵥ encode s o) (1, i) = 24 * (5 * m - x - z) ∧
    (B *ᵥ encode s o) (2, i) = 48 * (z - m) := by
  rcases o with ⟨⟨a,b,c,d⟩, ⟨e,f,g,h⟩, ⟨j,k,l,m⟩⟩
  cases s <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_three,
      Fin.sum_univ_four, B, twoBackward, oddBackward, encode, middleTarget, readQuad,
      shift, P, castQuad, addQuad, mapQuad] <;>
    (repeat' apply And.intro) <;> first | trivial | ring

def sumBound (o : Orders) : Prop := quadSum o.1 + quadSum o.2.1 + quadSum o.2.2 = 16

def validOrders (s : Bool) (o : Orders) : Prop :=
  let x := P (castQuad o.1)
  let m := middleTarget s o.2.1
  let z := P (castQuad o.2.2)
  modQuad 8 m = (0, 0, 0, 0) ∧
  modQuad 24 x = modQuad 24 m ∧
  modQuad 24 z = modQuad 24 m ∧
  modQuad 48 z = modQuad 48 (subQuad (mapQuad (5 * ·) m) x)

lemma scalar_integrality (x m z : ℤ) :
    m % 8 = 0 ∧ x % 24 = m % 24 ∧ z % 24 = m % 24 ∧
        z % 48 = (5 * m - x) % 48 ↔
      1152 ∣ 48 * (x - m) ∧ 1152 ∣ 24 * (5 * m - x - z) ∧
        1152 ∣ 48 * (z - m) := by
  simp only [Int.dvd_iff_emod_eq_zero]
  constructor
  · rintro ⟨_, h₁, h₂, h₃⟩
    exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨h₁, h₂, h₃⟩
    have hx : x % 24 = m % 24 := by omega
    have hz : z % 24 = m % 24 := by omega
    have hp : z % 48 = (5 * m - x) % 48 := by omega
    have ht : (5 * m - x - z) % 24 = 0 := by omega
    have hm : (3 * m) % 24 = 0 := by omega
    exact ⟨by omega, hx, hz, hp⟩

lemma readQuad_inj {α : Type} {x y : Quad α} :
    readQuad x = readQuad y ↔ x = y := by
  constructor
  · intro h
    exact Prod.ext (congrFun h 0)
      (Prod.ext (congrFun h 1) (Prod.ext (congrFun h 2) (congrFun h 3)))
  · rintro rfl
    rfl

lemma readQuad_map (f : α → β) (q : Quad α) (i : Fin 4) :
    readQuad (mapQuad f q) i = f (readQuad q i) := by fin_cases i <;> rfl

lemma readQuad_sub (q p : Quad ℤ) (i : Fin 4) :
    readQuad (subQuad q p) i = readQuad q i - readQuad p i := by fin_cases i <;> rfl

lemma valid_intOrders (s : Bool) (o : Orders) :
    validOrders s o ↔ intOrders (encode s o) := by
  unfold validOrders intOrders
  dsimp only
  simp only [← readQuad_inj, funext_iff, modQuad, readQuad_map, readQuad_sub]
  have hz (i : Fin 4) : readQuad (0, 0, 0, 0) i = (0 : ℤ) := by fin_cases i <;> rfl
  simp only [hz]
  constructor
  · rintro ⟨hm, hx, hz, hp⟩ ⟨i, j⟩
    obtain ⟨ha, hb, hc⟩ := B_encode s o j
    obtain ⟨h0, h1, h2⟩ := (scalar_integrality _ _ _).mp ⟨hm j, hx j, hz j, hp j⟩
    fin_cases i
    · exact ha ▸ h0
    · exact hb ▸ h1
    · exact hc ▸ h2
  · intro h
    have hall (j : Fin 4) := by
      obtain ⟨ha, hb, hc⟩ := B_encode s o j
      exact (scalar_integrality _ _ _).mpr
        ⟨ha ▸ h (0, j), hb ▸ h (1, j), hc ▸ h (2, j)⟩
    exact ⟨fun i => (hall i).1, fun i => (hall i).2.1,
      fun i => (hall i).2.2.1, fun i => (hall i).2.2.2⟩

def refThree (i : Fin 4) : Index := ![(0, 0), (2, 3), (0, 0), (2, 3)] i
def factorThree (i : Fin 4) : ℤ := ![1, -1, -1, 1] i
def factorEight (i : Fin 4) : ℤ := ![1, 3, 5, 7] i

lemma row_three : ∀ t d : Index,
    (3 : ℤ) ∣ A t d - factorThree t.2 * A (refThree t.2) d := by decide

lemma row_eight : ∀ t d : Index,
    (8 : ℤ) ∣ A t d - factorEight t.2 * A (t.1, 0) d := by decide

lemma order_mod (r : Vector) (u v : Index) (k n : ℤ)
    (h : ∀ d, n ∣ A u d - k * A v d) :
    n ∣ (A *ᵥ r) u - k * (A *ᵥ r) v := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← mul_assoc,
    ← sub_mul]
  exact Finset.dvd_sum fun d _ => dvd_mul_of_dvd_left (h d) _

lemma odd_rows : ∀ j, (2 : ℤ) ∣ oddForward 0 j - 1 := by decide

lemma first_odd (r : Vector) (hw : ∑ i, r i = 3) :
    ∃ u v w : ℤ,
      (A *ᵥ r) (0, 0) = 4 * u + 2 * v + w ∧
      (A *ᵥ r) (1, 0) = u + 2 * v + w ∧
      (A *ᵥ r) (2, 0) = u + 2 * v + 4 * w ∧
      (u + v + w) % 2 = 1 := by
  let F (k : Fin 3) (i : Fin 4) := ∑ j, oddForward i j * r (k, j)
  have hF (k : Fin 3) : (2 : ℤ) ∣ F k 0 - ∑ j, r (k, j) := by
    dsimp [F]
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    convert dvd_mul_of_dvd_left (odd_rows j) (r (k, j)) using 1
    ring
  have hsum : (∑ j : Fin 4, r (0, j)) + (∑ j : Fin 4, r (1, j)) +
      (∑ j : Fin 4, r (2, j)) = 3 := by
    simpa only [Fintype.sum_prod_type, Fin.sum_univ_three, add_assoc] using hw
  have hp (k : Fin 3) := Int.emod_eq_zero_of_dvd (hF k)
  obtain ⟨h0,h1,h2⟩ := transformBlocks (F 0) (F 1) (F 2) r
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) 0
  refine ⟨F 0 0, F 1 0, F 2 0, h0, h1, h2, ?_⟩
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  omega

lemma mod3_lift (a b k : ℤ) (hb : b % 24 = 0) (hk : k = 1 ∨ k = -1)
    (hr : (a - k * b) % 3 = 0) : a % 3 = 0 := by
  rcases hk with rfl | rfl <;> omega

lemma endpoint_lift (i : Fin 4) (a b : ℤ) (hb : b % 8 = 0) (ha : a % 3 = 0)
    (hr : (a - factorEight i * b) % 8 = 0) : a % 24 = 0 := by
  fin_cases i <;> norm_num [factorEight, Matrix.tail_cons, Matrix.head_cons] at hr <;> omega

lemma middle_lift (s : Bool) (i : Fin 4) (a b : ℤ)
    (hb : b % 24 = if s then 18 else 6) (ha : a % 3 = 0)
    (hr : (a - factorEight i * b) % 8 = 0) : a % 24 = readQuad (shift s) i := by
  cases s <;> fin_cases i <;>
    norm_num [factorEight, shift, readQuad, Matrix.tail_cons, Matrix.head_cons] at hr hb ⊢ <;> omega

lemma order_residues (r : Vector) (hw : ∑ i, r i = 3)
    (h0 : (24 : ℤ) ∣ (A *ᵥ r) (0, 0)) (hInf : (24 : ℤ) ∣ (A *ᵥ r) (2, 3)) :
    ∃ s : Bool, ∀ i : Fin 4,
      (A *ᵥ r) (0, i) % 24 = 0 ∧
      (A *ᵥ r) (1, i) % 24 = readQuad (shift s) i ∧
      (A *ᵥ r) (2, i) % 24 = 0 := by
  let y := A *ᵥ r
  change (24 : ℤ) ∣ y (0, 0) at h0
  change (24 : ℤ) ∣ y (2, 3) at hInf
  have z0 := Int.emod_eq_zero_of_dvd h0
  have zInf := Int.emod_eq_zero_of_dvd hInf
  have h3 (t : Index) : y t % 3 = 0 := by
    have h := Int.emod_eq_zero_of_dvd
      (order_mod r t (refThree t.2) (factorThree t.2) 3 (row_three t))
    change (y t - factorThree t.2 * y (refThree t.2)) % 3 = 0 at h
    rcases t with ⟨j, i⟩
    fin_cases i
    · exact mod3_lift _ _ _ z0 (Or.inl rfl) h
    · exact mod3_lift _ _ _ zInf (Or.inr rfl) h
    · exact mod3_lift _ _ _ z0 (Or.inr rfl) h
    · exact mod3_lift _ _ _ zInf (Or.inl rfl) h
  have h8 (t : Index) : (y t - factorEight t.2 * y (t.1, 0)) % 8 = 0 :=
    Int.emod_eq_zero_of_dvd (order_mod r t (t.1, 0) (factorEight t.2) 8 (row_eight t))
  have h80 : y (0, 0) % 8 = 0 := by omega
  have h82 : y (2, 0) % 8 = 0 := by
    have hh : (y (2, 3) - 7 * y (2, 0)) % 8 = 0 := h8 (2, 3)
    omega
  have hm : y (1, 0) % 4 = 2 := by
    obtain ⟨u,v,w, hu,hv,hw',hodd⟩ := first_odd r hw
    change y (0, 0) = _ at hu
    change y (1, 0) = _ at hv
    change y (2, 0) = _ at hw'
    have huw : (u - w) % 8 = 0 := by omega
    have hvodd : v % 2 = 1 := by omega
    have hu2 : u % 4 = 2 := by omega
    omega
  have hout (i : Fin 4) :
      y (0, i) % 24 = 0 ∧ y (2, i) % 24 = 0 :=
    ⟨endpoint_lift i _ _ h80 (h3 (0,i)) (h8 (0,i)),
      endpoint_lift i _ _ h82 (h3 (2,i)) (h8 (2,i))⟩
  have hm3 := h3 (1, 0)
  have hm24 : y (1, 0) % 24 = 6 ∨ y (1, 0) % 24 = 18 := by omega
  rcases hm24 with off | off
  · exact ⟨false, fun i => ⟨(hout i).1, middle_lift false i _ _ off (h3 (1,i)) (h8 (1,i)),
      (hout i).2⟩⟩
  · exact ⟨true, fun i => ⟨(hout i).1, middle_lift true i _ _ off (h3 (1,i)) (h8 (1,i)),
      (hout i).2⟩⟩

lemma admissible_equiv (r : Vector) :
    admissible 60 3 divisor60 r ↔
      (∑ i, r i = 3) ∧ (24 : ℤ) ∣ (A *ᵥ r) (0, 0) ∧
      (24 : ℤ) ∣ (A *ᵥ r) (2, 3) ∧ ∀ i, 0 ≤ (A *ᵥ r) i := by
  have er₀ (d : Index) := (end_rows d).1
  have erInf (d : Index) := (end_rows d).2
  have ha : (A *ᵥ r) (0, 0) = ∑ i, (60 / divisor60 i : ℕ) * r i := by
    simp only [Matrix.mulVec, dotProduct, er₀]
  have hb : (A *ᵥ r) (2, 3) = ∑ i, (divisor60 i : ℤ) * r i := by
    simp only [Matrix.mulVec, dotProduct, erInf]
  unfold admissible
  rw [ha, hb]
  exact ⟨fun ⟨w, h₁, h₂, h₃⟩ => ⟨w, h₂, h₁, h₃⟩,
    fun ⟨w, h₂, h₁, h₃⟩ => ⟨w, h₁, h₂, h₃⟩⟩

lemma valid_of_admissible (r : Vector) (hr : admissible 60 3 divisor60 r) :
    ∃ s o, sumBound o ∧ validOrders s o ∧ A *ᵥ r = encode s o := by
  obtain ⟨hw,h0,hInf,hn⟩ := (admissible_equiv r).mp hr
  obtain ⟨s,hs⟩ := order_residues r hw h0 hInf
  let y := A *ᵥ r
  let N (k : Fin 3) (j : Fin 4) := (y (k,j) / 24).toNat
  let Q (k : Fin 3) : Quad ℕ := (N k 0, N k 1, N k 2, N k 3)
  let o : Orders := (Q 0, Q 1, Q 2)
  have hQ (k : Fin 3) (j : Fin 4) : readQuad (castQuad (Q k)) j = y (k,j) / 24 := by
    have h (i : Fin 4) : (N k i : ℤ) = y (k,i) / 24 :=
      Int.toNat_of_nonneg (Int.ediv_nonneg (hn (k,i)) (by decide))
    fin_cases j <;> first | exact h 0 | exact h 1 | exact h 2 | exact h 3
  have he : y = encode s o := by
    funext i
    rcases i with ⟨k,j⟩
    obtain ⟨h₁,h₂,h₃⟩ := encode_components s o j
    obtain ⟨z₁,z₂,z₃⟩ := hs j
    change y (0,j) % 24 = 0 at z₁
    change y (1,j) % 24 = readQuad (shift s) j at z₂
    change y (2,j) % 24 = 0 at z₃
    fin_cases k
    · change y (0,j) = encode s o (0,j)
      rw [h₁, show o.1 = Q 0 from rfl, hQ]
      omega
    · change y (1,j) = encode s o (1,j)
      rw [h₂, show o.2.1 = Q 1 from rfl, hQ]
      omega
    · change y (2,j) = encode s o (2,j)
      rw [h₃, show o.2.2 = Q 2 from rfl, hQ]
      omega
  refine ⟨s, o, ?_, (valid_intOrders s o).mpr ?_, he⟩
  · have hsum := sum_orders r
    rw [hw, show A *ᵥ r = y from rfl, he, encode_sum] at hsum
    unfold sumBound
    omega
  · rw [← he]
    intro i
    have hi := congrFun (B_scaled r) i
    change (B *ᵥ (A *ᵥ r)) i = 1152 * r i at hi
    exact ⟨r i, hi⟩

lemma admissible_of_valid (s : Bool) (o : Orders)
    (hs : sumBound o) (hi : validOrders s o) :
    admissible 60 3 divisor60 (decode (encode s o)) := by
  have he := encodeA_decode _ ((valid_intOrders s o).mp hi)
  apply (admissible_equiv _).mpr
  rw [he]
  refine ⟨?_, (encode_congr s o).1, (encode_congr s o).2, encode_nonneg s o⟩
  have hw := sum_orders (decode (encode s o))
  rw [he, encode_sum] at hw
  unfold sumBound at hs
  omega

def modulus (wide : Bool) : ℤ := if wide then 48 else 24

def stride (wide : Bool) : ℤ := if wide then 6 else 3

def rowSum (p : Quad ℤ) : ℤ := p.2.2.1 + 3 * p.2.2.2

def secondOffset (wide : Bool) (p : Quad ℤ) (d : ℕ) : ℤ :=
  (5 * (d : ℤ) - rowSum p / 8) % stride wide

def matchedQuad (wide : Bool) (p : Quad ℤ) (d c k : ℕ) : Quad ℕ :=
  let b := secondOffset wide p d + stride wide * (k : ℤ)
  let a := (p.2.2.2 + 3 * b + 5 * (c : ℤ) - 15 * (d : ℤ)) % modulus wide
  (a.toNat, b.toNat, c, d)

def parameters (wide : Bool) (budget : ℕ) : List (ℕ × ℕ × ℕ) :=
  pairs (List.range (budget + 1)) fun d =>
    pairs (List.range (budget - d + 1)) fun c =>
      List.range ((budget - d - c) / (stride wide).toNat + 1)

lemma nodup_parameters (wide : Bool) (budget : ℕ) : (parameters wide budget).Nodup :=
  nodup_pairs List.nodup_range fun _ _ =>
    nodup_pairs List.nodup_range fun _ _ => List.nodup_range

def matchBlock (wide : Bool) (p : Quad ℤ) (budget : ℕ) : List (Quad ℕ) :=
  let target := modQuad (modulus wide) p
  ((parameters wide budget).map fun (d,c,k) => matchedQuad wide p d c k).filter fun q =>
    (quadSum q <= budget) && (modQuad (modulus wide) (P (castQuad q)) == target)

lemma matchedQuad_b (wide : Bool) (p : Quad ℤ) (d c k : ℕ) :
    ((matchedQuad wide p d c k).2.1 : ℤ) = secondOffset wide p d + stride wide * k := by
  change ((secondOffset wide p d + stride wide * (k : ℤ)).toNat : ℤ) = _
  apply Int.toNat_of_nonneg
  have hs : 0 < stride wide := by cases wide <;> decide
  have hh := Int.emod_nonneg (5 * (d : ℤ) - rowSum p / 8) (ne_of_gt hs)
  unfold secondOffset
  exact add_nonneg hh (mul_nonneg hs.le (Int.natCast_nonneg k))

lemma matchedQuad_inj (wide : Bool) (p : Quad ℤ) :
    Function.Injective (fun (v : ℕ × ℕ × ℕ) => matchedQuad wide p v.1 v.2.1 v.2.2) := by
  rintro ⟨d,c,k⟩ ⟨d',c',k'⟩ h
  have hd : d = d' := congrArg (fun x : Quad ℕ => x.2.2.2) h
  have hc : c = c' := congrArg (fun x : Quad ℕ => x.2.2.1) h
  subst d' c'
  have hb := congrArg (fun x : Quad ℕ => (x.2.1 : ℤ)) h
  simp only [matchedQuad_b] at hb
  have hs : 0 < stride wide := by cases wide <;> decide
  have hk : (k : ℤ) = k' := mul_left_cancel₀ (ne_of_gt hs) (add_left_cancel hb)
  have hk' : k = k' := by omega
  subst k'
  rfl

lemma nodup_matchBlock (wide : Bool) (p : Quad ℤ) (budget : ℕ) :
    (matchBlock wide p budget).Nodup :=
  ((nodup_parameters wide budget).map (matchedQuad_inj wide p)).filter _

set_option maxHeartbeats 1000000 in
lemma candidate_complete (wide : Bool) (p : Quad ℤ) (budget : ℕ) (q : Quad ℕ)
    (hbudget : budget ≤ 16) (hb : quadSum q ≤ budget)
    (hp : modQuad (modulus wide) (P (castQuad q)) = modQuad (modulus wide) p) :
    ∃ k, (q.2.2.2, q.2.2.1, k) ∈ parameters wide budget ∧
      matchedQuad wide p q.2.2.2 q.2.2.1 k = q := by
  rcases q with ⟨a,b,c,d⟩
  have hlast := congrArg (fun x : Quad ℤ => x.2.2.2) hp
  have hthird := congrArg (fun x : Quad ℤ => x.2.2.1) hp
  change ((a : ℤ) - 3 * (b : ℤ) - 5 * (c : ℤ) + 15 * (d : ℤ)) % modulus wide =
    p.2.2.2 % modulus wide at hlast
  change (-3 * (a : ℤ) + (b : ℤ) + 15 * (c : ℤ) - 5 * (d : ℤ)) % modulus wide =
    p.2.2.1 % modulus wide at hthird
  change a + b + c + d ≤ budget at hb
  have inv :
      (b : ℤ) % stride wide = secondOffset wide p d ∧
        (a : ℤ) = (p.2.2.2 + 3 * (b : ℤ) + 5 * (c : ℤ) - 15 * (d : ℤ)) % modulus wide := by
    cases wide <;>
      simp only [modulus, stride, secondOffset, rowSum, Bool.false_eq_true, if_false, if_true]
        at hlast hthird ⊢ <;>
      constructor
    · have hh : ((8 * (b : ℤ) - 40 * (d : ℤ)) + (p.2.2.1 + 3 * p.2.2.2)) % 24 = 0 := by omega
      omega
    · omega
    · have hh : ((8 * (b : ℤ) - 40 * (d : ℤ)) + (p.2.2.1 + 3 * p.2.2.2)) % 48 = 0 := by omega
      omega
    · omega
  let k := if wide then b / 6 else b / 3
  have hk : k ≤ b := by cases wide <;> simp [k, Nat.div_le_self]
  have bEq : secondOffset wide p d + stride wide * (k : ℤ) = b := by
    rw [← inv.1]
    cases wide <;>
      simp only [k, stride, Bool.false_eq_true, if_false, if_true] <;>
      omega
  have hbParam : (d,c,k) ∈ parameters wide budget := by
    simp only [parameters, mem_pairs, List.mem_range]
    have ho : 0 ≤ secondOffset wide p d := Int.emod_nonneg _ (by cases wide <;> decide)
    constructor
    · omega
    · constructor
      · omega
      · cases wide
        · change b / 3 < (budget - d - c) / 3 + 1
          omega
        · change b / 6 < (budget - d - c) / 6 + 1
          omega
  refine ⟨k, hbParam, ?_⟩
  simp only [matchedQuad, bEq, ← inv.2, Int.toNat_natCast]

lemma mem_matchBlock (wide : Bool) (p : Quad ℤ) (budget : ℕ)
    (hbudget : budget ≤ 16) (q : Quad ℕ) :
    q ∈ matchBlock wide p budget ↔
      quadSum q ≤ budget ∧ modQuad (modulus wide) (P (castQuad q)) = modQuad (modulus wide) p := by
  simp only [matchBlock, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · exact And.right
  · intro h
    obtain ⟨k, hk, hq⟩ := candidate_complete wide p budget q hbudget h.1 h.2
    exact ⟨List.mem_map.mpr ⟨(q.2.2.2,q.2.2.1,k), hk, hq⟩, h⟩

def rightBlocks (p : Quad ℤ) (remaining : ℕ) (x : Quad ℕ) : List (Quad ℕ) :=
  let target := subQuad (mapQuad (5 * ·) p) (P (castQuad x))
  let budget := remaining - quadSum x
  (matchBlock true target budget).filter fun z =>
    (quadSum z == budget) && (modQuad 24 (P (castQuad z)) == modQuad 24 p)

def outerBlocks (s : Bool) (m : Quad ℕ) : List (Quad ℕ × Quad ℕ) :=
  let p := middleTarget s m
  let remaining := 16 - quadSum m
  if modQuad 8 p == (0, 0, 0, 0) then
    pairs (matchBlock false p remaining) (rightBlocks p remaining)
  else []

lemma nodup_outer (s : Bool) (m : Quad ℕ) : (outerBlocks s m).Nodup := by
  dsimp only [outerBlocks]
  split
  · apply nodup_pairs (nodup_matchBlock _ _ _)
    intro _ _
    exact (nodup_matchBlock _ _ _).filter _
  · exact List.nodup_nil

lemma mem_outer (s : Bool) (x m z : Quad ℕ) (hm : quadSum m ≤ 16) :
    (x, z) ∈ outerBlocks s m ↔ sumBound (x,m,z) ∧ validOrders s (x,m,z) := by
  unfold outerBlocks rightBlocks sumBound validOrders
  dsimp only
  set p := middleTarget s m
  set a := quadSum x
  set b := quadSum m
  set c := quadSum z
  simp only [beq_iff_eq]
  by_cases he : modQuad 8 p = (0, 0, 0, 0)
  · rw [if_pos he, mem_pairs, List.mem_filter,
      mem_matchBlock false _ _ (by omega), mem_matchBlock true _ _ (by omega)]
    simp only [modulus, if_true, if_false, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq, he, true_and]
    constructor
    · rintro ⟨⟨hx, ha⟩, ⟨⟨hz, hb⟩, hc, hd⟩⟩
      exact ⟨by omega, ha, hd, hb⟩
    · rintro ⟨hs, ha, hd, hb⟩
      exact ⟨⟨by omega, ha⟩, ⟨⟨by omega, hb⟩, by omega, hd⟩⟩
  · simp [he]

def scan (s : Bool) : List Orders :=
  (pairs (quads 16) (outerBlocks s)).map fun (m,x,z) => (x,m,z)

lemma nodup_scan (s : Bool) : (scan s).Nodup := by
  apply (nodup_pairs (nodup_quads 16) fun m _ => nodup_outer s m).map
  rintro ⟨m,x,z⟩ ⟨m',x',z'⟩ h
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2⟩

lemma mem_scan (s : Bool) (o : Orders) :
    o ∈ scan s ↔ sumBound o ∧ validOrders s o := by
  obtain ⟨x,m,z⟩ := o
  simp only [scan, List.mem_map]
  constructor
  · rintro ⟨⟨m',x',z'⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨hx, hm, hz⟩ := he
    subst x' m' z'
    have hm := (mem_pairs.mp h).1
    exact (mem_outer s x m z ((mem_quads _ _).mp hm)).mp (mem_pairs.mp h).2
  · intro hv
    have hm : quadSum m ≤ 16 := by
      have h := hv.1
      change quadSum x + quadSum m + quadSum z = 16 at h
      omega
    exact ⟨(m,x,z), mem_pairs.mpr ⟨(mem_quads _ _).mpr hm, (mem_outer s x m z hm).mpr hv⟩, rfl⟩

def scanAt (s : Bool) (a : ℕ) : List Orders :=
  (triples (16 - a)).flatMap fun tail =>
    (outerBlocks s (a,tail)).map fun (x,z) => (x,(a,tail),z)

lemma scan_partition (s : Bool) : scan s = (List.range 17).flatMap (scanAt s) := by
  simp only [scan, quads, pairs, List.map_flatMap, List.flatMap_assoc,
    List.flatMap_map, List.map_map, Function.comp_def]
  rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_0 : (scanAt false 0).length = 214 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_1 : (scanAt false 1).length = 161 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_2 : (scanAt false 2).length = 114 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_3 : (scanAt false 3).length = 55 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_4 : (scanAt false 4).length = 24 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_5 : (scanAt false 5).length = 15 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_6 : (scanAt false 6).length = 6 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_7 : (scanAt false 7).length = 11 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_8 : (scanAt false 8).length = 7 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_9 : (scanAt false 9).length = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_10 : (scanAt false 10).length = 1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_11 : (scanAt false 11).length = 3 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_12 : (scanAt false 12).length = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_13 : (scanAt false 13).length = 1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_14 : (scanAt false 14).length = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_15 : (scanAt false 15).length = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_false_16 : (scanAt false 16).length = 0 := by decide +kernel

lemma count_scan_false : (scan false).length = 612 := by
  rw [scan_partition, List.length_flatMap]
  have h : List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by decide
  rw [h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    count_false_0, count_false_1, count_false_2, count_false_3, count_false_4, count_false_5,
    count_false_6, count_false_7, count_false_8, count_false_9, count_false_10, count_false_11,
    count_false_12, count_false_13, count_false_14, count_false_15, count_false_16]
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_0 : (scanAt true 0).length = 265 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_1 : (scanAt true 1).length = 132 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_2 : (scanAt true 2).length = 52 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_3 : (scanAt true 3).length = 78 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_4 : (scanAt true 4).length = 39 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_5 : (scanAt true 5).length = 17 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_6 : (scanAt true 6).length = 12 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_7 : (scanAt true 7).length = 5 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_8 : (scanAt true 8).length = 5 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_9 : (scanAt true 9).length = 5 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_10 : (scanAt true 10).length = 1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_11 : (scanAt true 11).length = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_12 : (scanAt true 12).length = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_13 : (scanAt true 13).length = 1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_14 : (scanAt true 14).length = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_15 : (scanAt true 15).length = 0 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
lemma count_true_16 : (scanAt true 16).length = 0 := by decide +kernel

lemma count_scan_true : (scan true).length = 612 := by
  rw [scan_partition, List.length_flatMap]
  have h : List.range 17 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] := by decide
  rw [h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    count_true_0, count_true_1, count_true_2, count_true_3, count_true_4, count_true_5,
    count_true_6, count_true_7, count_true_8, count_true_9, count_true_10, count_true_11,
    count_true_12, count_true_13, count_true_14, count_true_15, count_true_16]
  decide

def catalog : List (Bool × Orders) := pairs [false, true] scan

def results : List Vector := catalog.map fun a => decode (encode a.1 a.2)

lemma decoded_catalog_inj (a b : Bool × Orders) (ha : a ∈ catalog) (hb : b ∈ catalog)
    (he : decode (encode a.1 a.2) = decode (encode b.1 b.2)) : a = b := by
  obtain ⟨s,o⟩ := a
  obtain ⟨t,p⟩ := b
  have h₁ := (valid_intOrders s o).mp ((mem_scan s o).mp (mem_pairs.mp ha).2).2
  have h₂ := (valid_intOrders t p).mp ((mem_scan t p).mp (mem_pairs.mp hb).2).2
  have h := congrArg (A.mulVec) he
  rw [encodeA_decode _ h₁, encodeA_decode _ h₂] at h
  exact encode_injective h

lemma verifiedEnumeration :
    ∃ l : List Vector, l.Nodup ∧ l.length = 1224 ∧
      ∀ r, r ∈ l ↔ admissible 60 3 divisor60 r := by
  have hc : catalog.Nodup :=
    nodup_pairs (by decide) (fun s _ => nodup_scan s)
  refine ⟨results, ?_, ?_, ?_⟩
  · exact List.Nodup.map_on (fun a ha b hb => decoded_catalog_inj a b ha hb) hc
  · simp [results, catalog, pairs, count_scan_false, count_scan_true]
  · intro r
    simp only [results, List.mem_map]
    constructor
    · rintro ⟨⟨s,o⟩, hs, rfl⟩
      obtain ⟨h₁,h₂⟩ := (mem_scan s o).mp (mem_pairs.mp hs).2
      exact admissible_of_valid s o h₁ h₂
    · intro h
      obtain ⟨s,o,h₁,h₂,he⟩ := valid_of_admissible r h
      refine ⟨(s,o), mem_pairs.mpr ⟨by cases s <;> simp, (mem_scan s o).mpr ⟨h₁,h₂⟩⟩, ?_⟩
      rw [← he, decode_encodeA]

end OMA.P_mo_356070

theorem OMA.solution : type_of% @OMA.S_mo_356070.main :=
  ⟨OMA.P_mo_356070.eta_enumeration, OMA.P_mo_356070.verifiedEnumeration⟩
