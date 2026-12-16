import OMAStatements.S_mo_298471
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open OMA.S_mo_298471

namespace OMA.P_mo_298471

/-! ### OrderedField to Mathlib Field bridge & basic order lemmas -/

def toField {K : Type} (F : OrderedField K) : Field K :=
  letI : Add K := ⟨F.add⟩
  letI : Mul K := ⟨F.mul⟩
  letI : Neg K := ⟨F.neg⟩
  letI : Inv K := ⟨F.inv⟩
  letI : Zero K := ⟨F.zero⟩
  letI : One K := ⟨F.one⟩
  Field.ofMinimalAxioms K
    F.add_assoc F.zero_add F.add_left_neg F.mul_assoc F.mul_comm F.one_mul
    F.mul_inv_cancel F.inv_zero F.left_distrib
    ⟨F.zero, F.one, fun h => F.lt_irrefl F.zero (h ▸ F.zero_lt_one)⟩

lemma field_eq_ops {K : Type} (F : OrderedField K) :
    let _ : Field K := toField F
    (F.zero = 0) ∧ (F.one = 1) ∧ (F.add = (· + ·)) ∧
    (F.neg = (- ·)) ∧ (F.mul = (· * ·)) ∧ (F.inv = (·⁻¹)) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma rat_orderedField : Nonempty (OrderedField ℚ) := by
  refine ⟨{
    zero := 0
    one := 1
    add := (· + ·)
    neg := (- ·)
    mul := (· * ·)
    inv := (·⁻¹)
    lt := (· < ·)
    add_assoc := add_assoc
    add_comm := add_comm
    zero_add := zero_add
    add_left_neg := neg_add_cancel
    mul_assoc := mul_assoc
    mul_comm := mul_comm
    one_mul := one_mul
    left_distrib := left_distrib
    zero_lt_one := zero_lt_one
    mul_inv_cancel := fun _ ha => mul_inv_cancel₀ ha
    inv_zero := inv_zero
    lt_irrefl := lt_irrefl
    lt_trans := fun _ _ _ => lt_trans
    lt_total := lt_trichotomy
    add_lt_add_left := fun _ _ c h => add_lt_add_right h c
    mul_pos := fun _ _ ha hb => mul_pos ha hb
  }⟩

lemma ofNat_add {K : Type} (F : OrderedField K) (m n : Nat) :
    ofNat F (m + n) = F.add (ofNat F m) (ofNat F n) := by
  let _ : Field K := toField F
  change ofNat F (m + n) = ofNat F m + ofNat F n
  induction n with
  | zero =>
    change ofNat F m = ofNat F m + 0
    ring
  | succ n ih =>
    rw [← Nat.add_assoc, ofNat, ofNat]
    change ofNat F (m + n) + 1 = ofNat F m + (ofNat F n + 1)
    rw [ih]
    ring

lemma ofNat_mul {K : Type} (F : OrderedField K) (m n : Nat) :
    ofNat F (m * n) = F.mul (ofNat F m) (ofNat F n) := by
  let _ : Field K := toField F
  change ofNat F (m * n) = ofNat F m * ofNat F n
  induction n with
  | zero =>
    change (0 : K) = ofNat F m * 0
    ring
  | succ n ih =>
    rw [Nat.mul_succ, ofNat_add, ofNat]
    change ofNat F (m * n) + ofNat F m = ofNat F m * (ofNat F n + 1)
    rw [ih]
    ring

lemma ofNat_pos {K : Type} (F : OrderedField K) {n : Nat} (hn : 0 < n) :
    F.lt F.zero (ofNat F n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [ofNat, ofNat, F.zero_add]
      exact F.zero_lt_one
    | succ m =>
      have hprev := ih (Nat.zero_lt_succ m)
      have h1 : F.lt (F.add (ofNat F (m + 1)) F.zero) (F.add (ofNat F (m + 1)) F.one) :=
        F.add_lt_add_left F.zero F.one (ofNat F (m + 1)) F.zero_lt_one
      have hadd0 : F.add (ofNat F (m + 1)) F.zero = ofNat F (m + 1) := by
        rw [F.add_comm, F.zero_add]
      rw [hadd0] at h1
      exact F.lt_trans F.zero (ofNat F (m + 1)) (ofNat F (m + 2)) hprev h1

lemma ofNat_ne_zero {K : Type} (F : OrderedField K) {n : Nat} (hn : 0 < n) :
    ofNat F n ≠ F.zero := by
  intro h
  have hp := ofNat_pos F hn
  rw [h] at hp
  exact F.lt_irrefl F.zero hp

lemma one_ne_zero {K : Type} (F : OrderedField K) : F.one ≠ F.zero := by
  intro h
  have hp := F.zero_lt_one
  rw [h] at hp
  exact F.lt_irrefl F.zero hp

lemma zero_lt_add_pos_nonneg {K : Type} (F : OrderedField K) {a b : K}
    (ha : F.lt F.zero a) (hb : F.lt F.zero b ∨ b = F.zero) :
    F.lt F.zero (F.add a b) := by
  rcases hb with hb | rfl
  · have h1 := F.add_lt_add_left F.zero b a hb
    have h2 : F.add a F.zero = a := by rw [F.add_comm, F.zero_add]
    rw [h2] at h1
    exact F.lt_trans F.zero a (F.add a b) ha h1
  · have h2 : F.add a F.zero = a := by rw [F.add_comm, F.zero_add]
    rw [h2]
    exact ha

lemma zero_le_add_nonneg {K : Type} (F : OrderedField K) {a b : K}
    (ha : F.lt F.zero a ∨ a = F.zero) (hb : F.lt F.zero b ∨ b = F.zero) :
    F.lt F.zero (F.add a b) ∨ F.add a b = F.zero := by
  rcases ha with ha | rfl
  · exact Or.inl (zero_lt_add_pos_nonneg F ha hb)
  · rw [F.zero_add]
    exact hb

lemma zero_lt_mul_self {K : Type} (F : OrderedField K) {a : K} (ha : a ≠ F.zero) :
    F.lt F.zero (F.mul a a) := by
  rcases F.lt_total F.zero a with hpos | rfl | hneg
  · exact F.mul_pos a a hpos hpos
  · exact absurd rfl ha
  · have h1 := F.add_lt_add_left a F.zero (F.neg a) hneg
    rw [F.add_left_neg] at h1
    have h2 : F.add (F.neg a) F.zero = F.neg a := by rw [F.add_comm, F.zero_add]
    rw [h2] at h1
    have hp := F.mul_pos (F.neg a) (F.neg a) h1 h1
    have heq : F.mul (F.neg a) (F.neg a) = F.mul a a := by
      let _ : Field K := toField F
      change (-a) * (-a) = a * a
      ring
    rw [heq] at hp
    exact hp

lemma zero_le_mul_self {K : Type} (F : OrderedField K) (a : K) :
    F.lt F.zero (F.mul a a) ∨ F.mul a a = F.zero := by
  by_cases ha : a = F.zero
  · right
    subst ha
    let _ : Field K := toField F
    change (0 : K) * 0 = 0
    ring
  · exact Or.inl (zero_lt_mul_self F ha)

lemma ofFinSum_nonneg {K : Type} (F : OrderedField K) :
    ∀ {n : Nat} (f : Fin n → K), (∀ i, F.lt F.zero (f i) ∨ f i = F.zero) →
      F.lt F.zero (ofFinSum F f) ∨ ofFinSum F f = F.zero
  | 0, _, _ => Or.inr rfl
  | _ + 1, f, hf =>
    zero_le_add_nonneg F (hf ⟨0, Nat.zero_lt_succ _⟩)
      (ofFinSum_nonneg F (fun i => f i.succ) (fun i => hf i.succ))

lemma ofFinSum_pos_of_exists {K : Type} (F : OrderedField K) :
    ∀ {n : Nat} (f : Fin n → K),
      (∀ i, F.lt F.zero (f i) ∨ f i = F.zero) →
      (∃ i, F.lt F.zero (f i)) →
      F.lt F.zero (ofFinSum F f)
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | _ + 1, f, hf, ⟨⟨0, _⟩, h0⟩ =>
    zero_lt_add_pos_nonneg F h0 (ofFinSum_nonneg F (fun i => f i.succ) (fun i => hf i.succ))
  | _ + 1, f, hf, ⟨⟨j + 1, hj⟩, hpos⟩ => by
    have htail : F.lt F.zero (ofFinSum F (fun i => f i.succ)) :=
      ofFinSum_pos_of_exists F (fun i => f i.succ) (fun i => hf i.succ)
        ⟨⟨j, Nat.succ_lt_succ_iff.mp hj⟩, hpos⟩
    have hhead := hf ⟨0, Nat.zero_lt_succ _⟩
    rw [ofFinSum, F.add_comm]
    exact zero_lt_add_pos_nonneg F htail hhead

/-! ### VecSpace & MetricCommAlgebra helpers -/

lemma vs_vadd_zero {K V : Type} {F : OrderedField K} (VS : VecSpace F V) (u : V) :
    VS.vadd u VS.vzero = u := by
  rw [VS.vadd_comm, VS.vzero_add]

lemma vs_vadd_right_neg {K V : Type} {F : OrderedField K} (VS : VecSpace F V) (u : V) :
    VS.vadd u (VS.vneg u) = VS.vzero := by
  rw [VS.vadd_comm, VS.vadd_left_neg]

lemma vs_vsmul_zero {K V : Type} {F : OrderedField K} (VS : VecSpace F V) (a : K) :
    VS.vsmul a VS.vzero = VS.vzero := by
  have h : VS.vsmul a VS.vzero = VS.vadd (VS.vsmul a VS.vzero) (VS.vsmul a VS.vzero) := by
    rw [← VS.vsmul_add, VS.vzero_add]
  calc VS.vsmul a VS.vzero
      = VS.vadd (VS.vneg (VS.vsmul a VS.vzero)) (VS.vadd (VS.vsmul a VS.vzero) (VS.vsmul a VS.vzero)) := by
        rw [← VS.vadd_assoc, VS.vadd_left_neg, VS.vzero_add]
    _ = VS.vadd (VS.vneg (VS.vsmul a VS.vzero)) (VS.vsmul a VS.vzero) := by rw [← h]
    _ = VS.vzero := VS.vadd_left_neg _

lemma vs_zero_vsmul {K V : Type} {F : OrderedField K} (VS : VecSpace F V) (u : V) :
    VS.vsmul F.zero u = VS.vzero := by
  have h : VS.vsmul F.zero u = VS.vadd (VS.vsmul F.zero u) (VS.vsmul F.zero u) := by
    rw [← VS.vadd_smul, F.zero_add]
  calc VS.vsmul F.zero u
      = VS.vadd (VS.vneg (VS.vsmul F.zero u)) (VS.vadd (VS.vsmul F.zero u) (VS.vsmul F.zero u)) := by
        rw [← VS.vadd_assoc, VS.vadd_left_neg, VS.vzero_add]
    _ = VS.vadd (VS.vneg (VS.vsmul F.zero u)) (VS.vsmul F.zero u) := by rw [← h]
    _ = VS.vzero := VS.vadd_left_neg _

lemma vs_vneg_vsmul {K V : Type} {F : OrderedField K} (VS : VecSpace F V) (a : K) (u : V) :
    VS.vsmul (F.neg a) u = VS.vneg (VS.vsmul a u) := by
  have h : VS.vadd (VS.vsmul (F.neg a) u) (VS.vsmul a u) = VS.vzero := by
    rw [← VS.vadd_smul, F.add_left_neg, vs_zero_vsmul]
  calc VS.vsmul (F.neg a) u
      = VS.vadd (VS.vsmul (F.neg a) u) VS.vzero := (vs_vadd_zero VS _).symm
    _ = VS.vadd (VS.vsmul (F.neg a) u) (VS.vadd (VS.vsmul a u) (VS.vneg (VS.vsmul a u))) := by
        rw [vs_vadd_right_neg]
    _ = VS.vadd (VS.vadd (VS.vsmul (F.neg a) u) (VS.vsmul a u)) (VS.vneg (VS.vsmul a u)) := by
        rw [VS.vadd_assoc]
    _ = VS.vadd VS.vzero (VS.vneg (VS.vsmul a u)) := by rw [h]
    _ = VS.vneg (VS.vsmul a u) := VS.vzero_add _

lemma vs_vsmul_vneg {K V : Type} {F : OrderedField K} (VS : VecSpace F V) (a : K) (u : V) :
    VS.vsmul a (VS.vneg u) = VS.vneg (VS.vsmul a u) := by
  have h : VS.vadd (VS.vsmul a (VS.vneg u)) (VS.vsmul a u) = VS.vzero := by
    rw [← VS.vsmul_add, VS.vadd_left_neg, vs_vsmul_zero]
  calc VS.vsmul a (VS.vneg u)
      = VS.vadd (VS.vsmul a (VS.vneg u)) VS.vzero := (vs_vadd_zero VS _).symm
    _ = VS.vadd (VS.vsmul a (VS.vneg u)) (VS.vadd (VS.vsmul a u) (VS.vneg (VS.vsmul a u))) := by
        rw [vs_vadd_right_neg]
    _ = VS.vadd (VS.vadd (VS.vsmul a (VS.vneg u)) (VS.vsmul a u)) (VS.vneg (VS.vsmul a u)) := by
        rw [VS.vadd_assoc]
    _ = VS.vadd VS.vzero (VS.vneg (VS.vsmul a u)) := by rw [h]
    _ = VS.vneg (VS.vsmul a u) := VS.vzero_add _

lemma vs_sub_cancel_right {K V : Type} {F : OrderedField K} (VS : VecSpace F V) (u v : V) :
    VS.vadd v (VS.vadd u (VS.vneg v)) = u := by
  rw [VS.vadd_comm u (VS.vneg v), ← VS.vadd_assoc, vs_vadd_right_neg, VS.vzero_add]

lemma vs_smul_eq_self {K V : Type} {F : OrderedField K} (VS : VecSpace F V)
    {a : K} {u : V} (hu : u ≠ VS.vzero) (h : VS.vsmul a u = u) : a = F.one := by
  by_contra hne
  let _ : Field K := toField F
  have hdiff : F.add a (F.neg F.one) ≠ F.zero := by
    intro hd
    apply hne
    change a = 1
    have hd' : a + (-1 : K) = 0 := hd
    calc a = (a + (-1)) + 1 := by ring
      _ = 0 + 1 := by rw [hd']
      _ = 1 := by ring
  have hz : VS.vsmul (F.add a (F.neg F.one)) u = VS.vzero := by
    rw [VS.vadd_smul, h, vs_vneg_vsmul, VS.vsmul_one, vs_vadd_right_neg]
  have hu0 : u = VS.vzero := by
    calc u = VS.vsmul F.one u := (VS.vsmul_one u).symm
      _ = VS.vsmul (F.mul (F.inv (F.add a (F.neg F.one))) (F.add a (F.neg F.one))) u := by
        congr 1
        change (1 : K) = (F.add a (F.neg F.one))⁻¹ * (F.add a (F.neg F.one))
        rw [mul_comm, show F.add a (F.neg F.one) * (F.add a (F.neg F.one))⁻¹ = 1 from
          F.mul_inv_cancel _ hdiff]
      _ = VS.vsmul (F.inv (F.add a (F.neg F.one))) (VS.vsmul (F.add a (F.neg F.one)) u) :=
        VS.vsmul_mul _ _ _
      _ = VS.vsmul (F.inv (F.add a (F.neg F.one))) VS.vzero := by rw [hz]
      _ = VS.vzero := vs_vsmul_zero VS _
  exact hu hu0

lemma ip_add_right {K V : Type} {F : OrderedField K} (A : MetricCommAlgebra F V) (u v w : V) :
    A.ip u (A.vadd v w) = F.add (A.ip u v) (A.ip u w) := by
  rw [A.ip_symm u (A.vadd v w), A.ip_add_left, A.ip_symm v u, A.ip_symm w u]

lemma ip_zero_left {K V : Type} {F : OrderedField K} (A : MetricCommAlgebra F V) (u : V) :
    A.ip A.vzero u = F.zero := by
  have h := A.ip_smul_left F.zero A.vzero u
  rw [vs_zero_vsmul A.toVecSpace] at h
  let _ : Field K := toField F
  change A.ip A.vzero u = 0 * A.ip A.vzero u at h
  change A.ip A.vzero u = 0
  rw [h]
  ring

lemma ip_neg_left {K V : Type} {F : OrderedField K} (A : MetricCommAlgebra F V) (u v : V) :
    A.ip (A.vneg u) v = F.neg (A.ip u v) := by
  have h : F.add (A.ip (A.vneg u) v) (A.ip u v) = F.zero := by
    rw [← A.ip_add_left, A.vadd_left_neg, ip_zero_left]
  let _ : Field K := toField F
  change A.ip (A.vneg u) v + A.ip u v = 0 at h
  change A.ip (A.vneg u) v = - A.ip u v
  calc A.ip (A.vneg u) v = (A.ip (A.vneg u) v + A.ip u v) + (- A.ip u v) := by ring
    _ = 0 + (- A.ip u v) := by rw [h]
    _ = - A.ip u v := by ring

/-! ### Part 1 -/

lemma part1_proof : Part1CurvatureAlgebra := by
  refine ⟨⟨ℚ, rat_orderedField⟩, fun K V F A => ?_⟩
  have h1a : ∀ u v z w : V, algCurv A u v z w = F.neg (algCurv A v u z w) := by
    intro u v z w
    let _ : Field K := toField F
    unfold algCurv
    rw [A.ip_symm (A.pmul v w) (A.pmul u z), A.ip_symm (A.pmul v z) (A.pmul u w)]
    change - A.ip (A.pmul u w) (A.pmul v z) + A.ip (A.pmul u z) (A.pmul v w) =
      - (- A.ip (A.pmul u z) (A.pmul v w) + A.ip (A.pmul u w) (A.pmul v z))
    ring
  have h1b : ∀ u v z w : V, algCurv A u v z w = F.neg (algCurv A u v w z) := by
    intro u v z w
    let _ : Field K := toField F
    unfold algCurv
    change - A.ip (A.pmul u w) (A.pmul v z) + A.ip (A.pmul u z) (A.pmul v w) =
      - (- A.ip (A.pmul u z) (A.pmul v w) + A.ip (A.pmul u w) (A.pmul v z))
    ring
  have h1c : ∀ u v z w : V, algCurv A u v z w = algCurv A z w u v := by
    intro u v z w
    unfold algCurv
    rw [A.pmul_comm z v, A.pmul_comm w u, A.ip_symm (A.pmul v z) (A.pmul u w)]
    rw [A.pmul_comm z u, A.pmul_comm w v, A.ip_symm (A.pmul u z) (A.pmul v w)]
  have h1d : ∀ u v z w : V,
      F.add (F.add (algCurv A u v z w) (algCurv A v z u w)) (algCurv A z u v w) = F.zero := by
    intro u v z w
    let _ : Field K := toField F
    unfold algCurv
    rw [A.pmul_comm v w, A.pmul_comm z u, A.ip_symm (A.pmul w v) (A.pmul u z)]
    rw [A.pmul_comm v u, A.pmul_comm z w, A.ip_symm (A.pmul u v) (A.pmul w z)]
    rw [A.pmul_comm z v, A.pmul_comm u w, A.ip_symm (A.pmul v z) (A.pmul w u)]
    rw [A.pmul_comm u v, A.pmul_comm w u]
    simp only [show F.add = (· + ·) from rfl, show F.neg = (- ·) from rfl,
      show F.zero = 0 from rfl]
    ring
  have h1e : IsMetrizable A → ∀ u v z w : V, algCurv A u v z w = A.ip (algAssoc A u z v) w := by
    intro hmet u v z w
    unfold algCurv algAssoc
    rw [A.ip_add_left, ip_neg_left]
    rw [hmet (A.pmul u z) v w]
    rw [A.pmul_comm z v, A.pmul_comm u (A.pmul v z)]
    rw [hmet (A.pmul v z) u w]
    rw [A.ip_symm (A.pmul v z) (A.pmul u w)]
    rw [F.add_comm]
  have h1f : IsMetrizable A →
      ((∀ u v z w : V, algCurv A u v z w = F.zero) ↔
       (∀ u v w : V, algAssoc A u v w = A.vzero)) := by
    intro hmet
    constructor
    · intro hflat u v w
      by_contra hne
      have hpos := A.ip_self_pos (algAssoc A u v w) hne
      have h0 := hflat u w v (algAssoc A u v w)
      rw [h1e hmet u w v (algAssoc A u v w)] at h0
      rw [h0] at hpos
      exact F.lt_irrefl F.zero hpos
    · intro hassoc u v z w
      rw [h1e hmet u v z w, hassoc u z v, ip_zero_left]
  have h1g : IsMetrizable A → ∀ u v : V, algCurv A u v v u = A.ip (algAssoc A u v v) u :=
    fun hmet u v => h1e hmet u v v u
  exact ⟨h1a, h1b, h1c, h1d, h1e, h1f, h1g⟩

/-! ### Part 2 -/

lemma part2_proof : Part2LefschetzAlgebra := by
  intro K H2 H4 F D
  have hdim_pos : 0 < D.dim := Nat.lt_of_lt_of_le (by decide) D.hdim
  have hdim_ne : ofNat F D.dim ≠ F.zero := ofNat_ne_zero F hdim_pos
  have h2_ne : ofNat F 2 ≠ F.zero := ofNat_ne_zero F (by decide)
  have hlam2_zero : D.lam2 D.VS2.vzero = F.zero := by
    have h := D.lam2_smul F.zero D.VS2.vzero
    rw [vs_zero_vsmul D.VS2] at h
    let _ : Field K := toField F
    change D.lam2 D.VS2.vzero = 0 * D.lam2 D.VS2.vzero at h
    change D.lam2 D.VS2.vzero = 0
    rw [h]
    ring
  have hlam2_neg : ∀ u, D.lam2 (D.VS2.vneg u) = F.neg (D.lam2 u) := by
    intro u
    have h : F.add (D.lam2 (D.VS2.vneg u)) (D.lam2 u) = F.zero := by
      rw [← D.lam2_add, D.VS2.vadd_left_neg, hlam2_zero]
    let _ : Field K := toField F
    change D.lam2 (D.VS2.vneg u) + D.lam2 u = 0 at h
    change D.lam2 (D.VS2.vneg u) = - D.lam2 u
    calc D.lam2 (D.VS2.vneg u) = (D.lam2 (D.VS2.vneg u) + D.lam2 u) + (- D.lam2 u) := by ring
      _ = 0 + (- D.lam2 u) := by rw [h]
      _ = - D.lam2 u := by ring
  have h2a : ∀ u : H2,
      let a := F.mul (F.inv (ofNat F D.dim)) (D.lam2 u)
      let u0 := D.VS2.vadd u (D.VS2.vneg (D.VS2.vsmul a D.omega))
      IsPrimitive D u0 ∧
      u = D.VS2.vadd (D.VS2.vsmul a D.omega) u0 ∧
      (∀ (b : K) (v0 : H2), IsPrimitive D v0 →
        u = D.VS2.vadd (D.VS2.vsmul b D.omega) v0 → b = a ∧ v0 = u0) := by
    intro u a u0
    have hprim : IsPrimitive D u0 := by
      unfold IsPrimitive
      dsimp [u0, a]
      rw [D.lam2_add, hlam2_neg, D.lam2_smul, D.sl2_deg0]
      let _ : Field K := toField F
      have hdim_ne' : (ofNat F D.dim : K) ≠ 0 := hdim_ne
      change D.lam2 u + -(((ofNat F D.dim : K)⁻¹ * D.lam2 u) * ofNat F D.dim) = 0
      field_simp [hdim_ne']
      ring
    have hdecomp : u = D.VS2.vadd (D.VS2.vsmul a D.omega) u0 :=
      (vs_sub_cancel_right D.VS2 u (D.VS2.vsmul a D.omega)).symm
    refine ⟨hprim, hdecomp, ?_⟩
    intro b v0 hv0 heq
    have hlam : D.lam2 u = F.mul b (ofNat F D.dim) := by
      rw [heq, D.lam2_add, D.lam2_smul, D.sl2_deg0, hv0]
      let _ : Field K := toField F
      change b * ofNat F D.dim + 0 = b * ofNat F D.dim
      ring
    have hb : b = a := by
      dsimp [a]
      rw [hlam]
      let _ : Field K := toField F
      have hdim_ne' : (ofNat F D.dim : K) ≠ 0 := hdim_ne
      change b = (ofNat F D.dim : K)⁻¹ * (b * ofNat F D.dim)
      field_simp [hdim_ne']
    refine ⟨hb, ?_⟩
    subst hb
    dsimp [u0]
    calc v0 = D.VS2.vadd (D.VS2.vadd (D.VS2.vsmul a D.omega) v0) (D.VS2.vneg (D.VS2.vsmul a D.omega)) := by
          rw [D.VS2.vadd_comm (D.VS2.vsmul a D.omega) v0, D.VS2.vadd_assoc, vs_vadd_right_neg,
            vs_vadd_zero]
      _ = D.VS2.vadd u (D.VS2.vneg (D.VS2.vsmul a D.omega)) := by rw [← heq]
  have h2b : kahlerMul D D.omega D.omega = D.VS2.vsmul (ofNat F (D.dim - 1)) D.omega := by
    unfold kahlerMul
    rw [D.sl2_deg2, D.sl2_deg0, ← D.VS2.vadd_smul, ← D.VS2.vsmul_mul]
    congr 1
    have hnat : D.dim + (D.dim - 2) = 2 * (D.dim - 1) := by
      have := D.hdim
      omega
    have hadd : F.add (ofNat F D.dim) (ofNat F (D.dim - 2)) =
        F.mul (ofNat F 2) (ofNat F (D.dim - 1)) := by
      rw [← ofNat_add, hnat, ofNat_mul]
    rw [hadd]
    let _ : Field K := toField F
    have h2_ne' : (ofNat F 2 : K) ≠ 0 := h2_ne
    change (ofNat F 2 : K)⁻¹ * (ofNat F 2 * ofNat F (D.dim - 1)) = ofNat F (D.dim - 1)
    field_simp [h2_ne']
  have h2c : ∀ u0 : H2, IsPrimitive D u0 →
      kahlerMul D D.omega u0 =
        D.VS2.vsmul (F.mul (F.inv (ofNat F 2)) (ofNat F (D.dim - 2))) u0 := by
    intro u0 hu0
    unfold kahlerMul
    rw [D.sl2_deg2, hu0, vs_zero_vsmul, D.VS2.vzero_add, ← D.VS2.vsmul_mul]
  have h2d : (∃ u0 : H2, IsPrimitive D u0 ∧ u0 ≠ D.VS2.vzero) →
      ∀ c : K, ¬ (∀ u : H2, kahlerMul D (D.VS2.vsmul c D.omega) u = u) := by
    rintro ⟨u0, hu0_prim, hu0_ne⟩ c hc
    have h_om : kahlerMul D (D.VS2.vsmul c D.omega) D.omega = D.omega := hc D.omega
    have h_u0 : kahlerMul D (D.VS2.vsmul c D.omega) u0 = u0 := hc u0
    have hmul_smul : ∀ x : H2, kahlerMul D (D.VS2.vsmul c D.omega) x =
        D.VS2.vsmul c (kahlerMul D D.omega x) := by
      intro x
      unfold kahlerMul
      rw [D.cup_smul_left, D.lam4_smul, ← D.VS2.vsmul_mul, F.mul_comm (F.inv (ofNat F 2)) c,
        D.VS2.vsmul_mul]
    rw [hmul_smul D.omega, h2b, ← D.VS2.vsmul_mul] at h_om
    rw [hmul_smul u0, h2c u0 hu0_prim, ← D.VS2.vsmul_mul] at h_u0
    have h_om_ne : D.omega ≠ D.VS2.vzero := by
      intro h0
      have hl := D.sl2_deg0
      rw [h0, hlam2_zero] at hl
      exact hdim_ne hl.symm
    have h1 : F.mul c (ofNat F (D.dim - 1)) = F.one := vs_smul_eq_self D.VS2 h_om_ne h_om
    have h2 : F.mul c (F.mul (F.inv (ofNat F 2)) (ofNat F (D.dim - 2))) = F.one :=
      vs_smul_eq_self D.VS2 hu0_ne h_u0
    have heq : ofNat F (D.dim - 2) = F.mul (ofNat F 2) (ofNat F (D.dim - 1)) := by
      let _ : Field K := toField F
      have h2_ne' : (ofNat F 2 : K) ≠ 0 := h2_ne
      change (ofNat F (D.dim - 2) : K) = ofNat F 2 * ofNat F (D.dim - 1)
      have h1' : c * ofNat F (D.dim - 1) = 1 := h1
      have h2' : c * ((ofNat F 2 : K)⁻¹ * ofNat F (D.dim - 2)) = 1 := h2
      have hc0 : c ≠ 0 := by
        intro hc0
        rw [hc0] at h1'
        have h01 : (0 : K) = 1 := by simpa using h1'
        exact one_ne_zero F h01.symm
      calc (ofNat F (D.dim - 2) : K)
          = (ofNat F (D.dim - 2) : K) * (c * ofNat F (D.dim - 1)) := by rw [h1']; ring
        _ = (c * ((ofNat F 2 : K)⁻¹ * ofNat F (D.dim - 2))) *
              (ofNat F 2 * ofNat F (D.dim - 1)) := by field_simp [h2_ne', hc0]
        _ = 1 * (ofNat F 2 * ofNat F (D.dim - 1)) := by rw [h2']
        _ = ofNat F 2 * ofNat F (D.dim - 1) := by ring
    have hnat : 2 * (D.dim - 1) = (D.dim - 2) + D.dim := by
      have := D.hdim
      omega
    rw [← ofNat_mul, hnat, ofNat_add] at heq
    have hdim0 : ofNat F D.dim = F.zero := by
      let _ : Field K := toField F
      change (ofNat F (D.dim - 2) : K) = ofNat F (D.dim - 2) + ofNat F D.dim at heq
      change (ofNat F D.dim : K) = 0
      calc (ofNat F D.dim : K)
          = (ofNat F (D.dim - 2) + ofNat F D.dim) - ofNat F (D.dim - 2) := by ring
        _ = ofNat F (D.dim - 2) - ofNat F (D.dim - 2) := by rw [← heq]
        _ = 0 := by ring
    exact hdim_ne hdim0
  have h2e : (∀ u v : H2, ∃ c : K, kahlerMul D u v = D.VS2.vsmul c D.omega) →
      (∃ u0 : H2, IsPrimitive D u0 ∧ u0 ≠ D.VS2.vzero) →
      ¬ (∃ e : H2, ∀ u : H2, kahlerMul D e u = u) := by
    rintro hrank ⟨u0, hu0_prim, hu0_ne⟩ ⟨e, he⟩
    rcases hrank e u0 with ⟨c, hc⟩
    have hu0_eq : u0 = D.VS2.vsmul c D.omega := (he u0).symm.trans hc
    have hlam : D.lam2 u0 = F.mul c (ofNat F D.dim) := by
      rw [hu0_eq, D.lam2_smul, D.sl2_deg0]
    rw [hu0_prim] at hlam
    have hc0 : c = F.zero := by
      let _ : Field K := toField F
      have hdim_ne' : (ofNat F D.dim : K) ≠ 0 := hdim_ne
      have hlam' : (0 : K) = c * ofNat F D.dim := hlam
      change c = 0
      calc c = (c * ofNat F D.dim) * (ofNat F D.dim)⁻¹ := by field_simp [hdim_ne']
        _ = 0 * (ofNat F D.dim)⁻¹ := by rw [← hlam']
        _ = 0 := by ring
    rw [hc0, vs_zero_vsmul] at hu0_eq
    exact hu0_ne hu0_eq
  exact ⟨h2a, h2b, h2c, h2d, h2e⟩

/-! ### Part 3 helpers -/

lemma ofFinSum_add {K : Type} (F : OrderedField K) :
    ∀ {k : Nat} (f g : Fin k → K),
      ofFinSum F (fun i => F.add (f i) (g i)) = F.add (ofFinSum F f) (ofFinSum F g)
  | 0, _, _ => by
    rw [ofFinSum, ofFinSum, ofFinSum, F.zero_add]
  | _ + 1, f, g => by
    let _ : Field K := toField F
    rw [ofFinSum, ofFinSum, ofFinSum, ofFinSum_add F (fun i => f i.succ) (fun i => g i.succ)]
    change (f ⟨0, _⟩ + g ⟨0, _⟩) + (ofFinSum F (fun i => f i.succ) + ofFinSum F (fun i => g i.succ)) =
      (f ⟨0, _⟩ + ofFinSum F (fun i => f i.succ)) + (g ⟨0, _⟩ + ofFinSum F (fun i => g i.succ))
    ring

lemma ofFinSum_smul {K : Type} (F : OrderedField K) (a : K) :
    ∀ {k : Nat} (f : Fin k → K),
      ofFinSum F (fun i => F.mul a (f i)) = F.mul a (ofFinSum F f)
  | 0, _ => by
    let _ : Field K := toField F
    change (0 : K) = a * 0
    ring
  | _ + 1, f => by
    let _ : Field K := toField F
    rw [ofFinSum, ofFinSum, ofFinSum_smul F a (fun i => f i.succ)]
    change a * f ⟨0, _⟩ + a * ofFinSum F (fun i => f i.succ) =
      a * (f ⟨0, _⟩ + ofFinSum F (fun i => f i.succ))
    ring

lemma ofFinSum_zero {K : Type} (F : OrderedField K) :
    ∀ {k : Nat}, ofFinSum F (fun _ : Fin k => F.zero) = F.zero
  | 0 => rfl
  | _ + 1 => by
    rw [ofFinSum, ofFinSum_zero F, F.zero_add]

lemma ofFinSum_congr {K : Type} (F : OrderedField K) :
    ∀ {k : Nat} {f g : Fin k → K}, (∀ i, f i = g i) → ofFinSum F f = ofFinSum F g
  | 0, _, _, _ => rfl
  | _ + 1, _, _, h => by
    rw [ofFinSum, ofFinSum, h ⟨0, Nat.zero_lt_succ _⟩,
      ofFinSum_congr F (fun i => h i.succ)]

lemma ofFinSum_single {K : Type} (F : OrderedField K) :
    ∀ {k : Nat} (idx : Fin k) (f : Fin k → K),
      ofFinSum F (fun i => if i.1 = idx.1 then f i else F.zero) = f idx
  | 0, idx, _ => idx.elim0
  | _ + 1, ⟨0, _⟩, f => by
    rw [ofFinSum]
    simp only [Fin.val_zero, ↓reduceIte]
    have htail : ofFinSum F (fun i : Fin _ => if i.succ.1 = 0 then f i.succ else F.zero) = F.zero := by
      have hcongr : (fun i : Fin _ => if i.succ.1 = 0 then f i.succ else F.zero) = fun _ => F.zero := by
        funext i
        simp [Fin.val_succ]
      rw [hcongr, ofFinSum_zero]
    rw [htail, F.add_comm, F.zero_add]
  | _ + 1, ⟨j + 1, hj⟩, f => by
    rw [ofFinSum]
    have h0 : (if (0 : Nat) = j + 1 then f ⟨0, Nat.zero_lt_succ _⟩ else F.zero) = F.zero := by
      simp
    rw [h0, F.zero_add]
    have hcongr : (fun i : Fin _ => if i.succ.1 = j + 1 then f i.succ else F.zero) =
        fun i : Fin _ => if i.1 = j then f i.succ else F.zero := by
      funext i
      simp [Fin.val_succ]
    rw [hcongr]
    exact ofFinSum_single F ⟨j, Nat.succ_lt_succ_iff.mp hj⟩ (fun i => f i.succ)

lemma finDot_comm {K : Type} (F : OrderedField K) {k : Nat} (x y : Fin k → K) :
    finDot F x y = finDot F y x :=
  ofFinSum_congr F (fun i => F.mul_comm (x i) (y i))

lemma finDot_add_left {K : Type} (F : OrderedField K) {k : Nat} (x y z : Fin k → K) :
    finDot F (fun i => F.add (x i) (y i)) z = F.add (finDot F x z) (finDot F y z) := by
  unfold finDot
  rw [← ofFinSum_add]
  apply ofFinSum_congr
  intro i
  let _ : Field K := toField F
  change (x i + y i) * z i = x i * z i + y i * z i
  ring

lemma finDot_smul_left {K : Type} (F : OrderedField K) {k : Nat} (a : K) (x y : Fin k → K) :
    finDot F (fun i => F.mul a (x i)) y = F.mul a (finDot F x y) := by
  unfold finDot
  rw [← ofFinSum_smul]
  apply ofFinSum_congr
  intro i
  exact F.mul_assoc a (x i) (y i)

lemma finDot_zero_left {K : Type} (F : OrderedField K) {k : Nat} (y : Fin k → K) :
    finDot F (fun _ => F.zero) y = F.zero := by
  unfold finDot
  have hcongr : (fun i : Fin k => F.mul F.zero (y i)) = fun _ => F.zero := by
    funext i
    let _ : Field K := toField F
    change (0 : K) * y i = 0
    ring
  rw [hcongr, ofFinSum_zero]

lemma finDot_basis_self {K : Type} (F : OrderedField K) {k : Nat} (idx : Fin k) :
    finDot F (surfacePrimBasis F idx).2 (surfacePrimBasis F idx).2 = F.one := by
  unfold finDot surfacePrimBasis
  dsimp
  have hcongr : (fun i : Fin k =>
      F.mul (if i.1 = idx.1 then F.one else F.zero) (if i.1 = idx.1 then F.one else F.zero)) =
      fun i : Fin k => if i.1 = idx.1 then F.one else F.zero := by
    funext i
    split_ifs
    · exact F.one_mul F.one
    · let _ : Field K := toField F
      change (0 : K) * 0 = 0
      ring
  rw [hcongr]
  exact ofFinSum_single F idx (fun _ => F.one)

lemma finDot_zero_basis {K : Type} (F : OrderedField K) {k : Nat} (x : Fin k → K) :
    finDot F (fun _ => F.zero) x = F.zero := finDot_zero_left F x

def surfaceVS2 {K : Type} (F : OrderedField K) (k : Nat) : VecSpace F (SurfaceH2 K k) where
  vzero := (F.zero, fun _ => F.zero)
  vadd u v := (F.add u.1 v.1, fun i => F.add (u.2 i) (v.2 i))
  vneg u := (F.neg u.1, fun i => F.neg (u.2 i))
  vsmul a u := (F.mul a u.1, fun i => F.mul a (u.2 i))
  vadd_assoc u v w := by
    apply Prod.ext
    · exact F.add_assoc u.1 v.1 w.1
    · funext i; exact F.add_assoc (u.2 i) (v.2 i) (w.2 i)
  vadd_comm u v := by
    apply Prod.ext
    · exact F.add_comm u.1 v.1
    · funext i; exact F.add_comm (u.2 i) (v.2 i)
  vzero_add u := by
    apply Prod.ext
    · exact F.zero_add u.1
    · funext i; exact F.zero_add (u.2 i)
  vadd_left_neg u := by
    apply Prod.ext
    · exact F.add_left_neg u.1
    · funext i; exact F.add_left_neg (u.2 i)
  vsmul_one u := by
    apply Prod.ext
    · exact F.one_mul u.1
    · funext i; exact F.one_mul (u.2 i)
  vsmul_mul a b u := by
    apply Prod.ext
    · exact F.mul_assoc a b u.1
    · funext i; exact F.mul_assoc a b (u.2 i)
  vsmul_add a u v := by
    apply Prod.ext
    · exact F.left_distrib a u.1 v.1
    · funext i; exact F.left_distrib a (u.2 i) (v.2 i)
  vadd_smul a b u := by
    apply Prod.ext
    · let _ : Field K := toField F
      change (a + b) * u.1 = a * u.1 + b * u.1
      ring
    · funext i
      let _ : Field K := toField F
      change (a + b) * u.2 i = a * u.2 i + b * u.2 i
      ring

def scalarVS {K : Type} (F : OrderedField K) : VecSpace F K where
  vzero := F.zero
  vadd := F.add
  vneg := F.neg
  vsmul := F.mul
  vadd_assoc := F.add_assoc
  vadd_comm := F.add_comm
  vzero_add := F.zero_add
  vadd_left_neg := F.add_left_neg
  vsmul_one := F.one_mul
  vsmul_mul := F.mul_assoc
  vsmul_add := F.left_distrib
  vadd_smul a b u := by
    let _ : Field K := toField F
    change (a + b) * u = a * u + b * u
    ring

def surfaceKahlerData {K : Type} (F : OrderedField K) (k : Nat) :
    KahlerH11Data F (SurfaceH2 K k) K where
  dim := 2
  hdim := le_rfl
  VS2 := surfaceVS2 F k
  VS4 := scalarVS F
  cup := surfaceCup F
  cup_comm u v := by
    unfold surfaceCup
    rw [F.mul_comm u.1 v.1, finDot_comm]
  cup_add_left u v w := by
    unfold surfaceCup
    dsimp [surfaceVS2, scalarVS]
    rw [finDot_add_left]
    let _ : Field K := toField F
    change (u.1 + v.1) * w.1 + -(finDot F u.2 w.2 + finDot F v.2 w.2) =
      (u.1 * w.1 + -finDot F u.2 w.2) + (v.1 * w.1 + -finDot F v.2 w.2)
    ring
  cup_smul_left a u v := by
    unfold surfaceCup
    dsimp [surfaceVS2, scalarVS]
    rw [finDot_smul_left]
    let _ : Field K := toField F
    change (a * u.1) * v.1 + -(a * finDot F u.2 v.2) =
      a * (u.1 * v.1 + -finDot F u.2 v.2)
    ring
  omega := (F.one, fun _ => F.zero)
  lam2 u := F.mul (ofNat F 2) u.1
  lam2_add u v := F.left_distrib (ofNat F 2) u.1 v.1
  lam2_smul a u := by
    dsimp [surfaceVS2]
    let _ : Field K := toField F
    change ofNat F 2 * (a * u.1) = a * (ofNat F 2 * u.1)
    ring
  lam4 x := (F.mul (ofNat F 2) x, fun _ => F.zero)
  lam4_add x y := by
    apply Prod.ext
    · exact F.left_distrib (ofNat F 2) x y
    · funext i
      exact (F.zero_add F.zero).symm
  lam4_smul a x := by
    apply Prod.ext
    · let _ : Field K := toField F
      change ofNat F 2 * (a * x) = a * (ofNat F 2 * x)
      ring
    · funext i
      let _ : Field K := toField F
      change (0 : K) = a * 0
      ring
  sl2_deg0 := by
    let _ : Field K := toField F
    change ofNat F 2 * 1 = ofNat F 2
    ring
  sl2_deg2 u := by
    unfold surfaceCup
    dsimp [surfaceVS2]
    rw [finDot_zero_left]
    apply Prod.ext
    · let _ : Field K := toField F
      change ofNat F 2 * (1 * u.1 + -0) =
        (ofNat F 2 * u.1) * 1 + ofNat F 0 * u.1
      change ofNat F 2 * (1 * u.1 + -0) =
        (ofNat F 2 * u.1) * 1 + 0 * u.1
      ring
    · funext i
      let _ : Field K := toField F
      change (0 : K) = (ofNat F 2 * u.1) * 0 + 0 * u.2 i
      ring

lemma surface_kahlerMul_eq {K : Type} (F : OrderedField K) (k : Nat) :
    kahlerMul (surfaceKahlerData F k) = surfaceMul F := by
  funext u v
  unfold kahlerMul surfaceMul surfaceKahlerData
  dsimp [surfaceVS2]
  have h2_ne : ofNat F 2 ≠ F.zero := ofNat_ne_zero F (by decide)
  apply Prod.ext
  · let _ : Field K := toField F
    have h2_ne' : (ofNat F 2 : K) ≠ 0 := h2_ne
    change (ofNat F 2 : K)⁻¹ * (ofNat F 2 * surfaceCup F u v) = surfaceCup F u v
    field_simp [h2_ne']
  · funext i
    let _ : Field K := toField F
    change (ofNat F 2 : K)⁻¹ * 0 = 0
    ring

def surfaceAlgebra {K : Type} (F : OrderedField K) (k : Nat) :
    MetricCommAlgebra F (SurfaceH2 K k) where
  toVecSpace := (surfaceKahlerData F k).VS2
  ip := surfaceIP F
  pmul := kahlerMul (surfaceKahlerData F k)
  ip_symm u v := by
    unfold surfaceIP
    rw [F.mul_comm u.1 v.1, finDot_comm]
  ip_add_left u v w := by
    unfold surfaceIP
    dsimp [surfaceKahlerData, surfaceVS2]
    rw [finDot_add_left]
    let _ : Field K := toField F
    change (u.1 + v.1) * w.1 + (finDot F u.2 w.2 + finDot F v.2 w.2) =
      (u.1 * w.1 + finDot F u.2 w.2) + (v.1 * w.1 + finDot F v.2 w.2)
    ring
  ip_smul_left a u v := by
    unfold surfaceIP
    dsimp [surfaceKahlerData, surfaceVS2]
    rw [finDot_smul_left]
    let _ : Field K := toField F
    change (a * u.1) * v.1 + a * finDot F u.2 v.2 =
      a * (u.1 * v.1 + finDot F u.2 v.2)
    ring
  ip_self_pos u hu := by
    unfold surfaceIP
    have h1 : F.lt F.zero (F.mul u.1 u.1) ∨ F.mul u.1 u.1 = F.zero := zero_le_mul_self F u.1
    have h2 : F.lt F.zero (finDot F u.2 u.2) ∨ finDot F u.2 u.2 = F.zero :=
      ofFinSum_nonneg F (fun i => F.mul (u.2 i) (u.2 i)) (fun i => zero_le_mul_self F (u.2 i))
    by_cases ha : u.1 = F.zero
    · have hx : ∃ i : Fin k, u.2 i ≠ F.zero := by
        by_contra hnone
        apply hu
        apply Prod.ext
        · exact ha
        · funext i
          by_contra hi
          exact hnone ⟨i, hi⟩
      rcases hx with ⟨i, hi⟩
      have hxpos : F.lt F.zero (finDot F u.2 u.2) :=
        ofFinSum_pos_of_exists F (fun j => F.mul (u.2 j) (u.2 j))
          (fun j => zero_le_mul_self F (u.2 j)) ⟨i, zero_lt_mul_self F hi⟩
      rw [F.add_comm]
      exact zero_lt_add_pos_nonneg F hxpos h1
    · exact zero_lt_add_pos_nonneg F (zero_lt_mul_self F ha) h2
  pmul_comm u v := by
    rw [surface_kahlerMul_eq]
    unfold surfaceMul surfaceCup
    rw [F.mul_comm u.1 v.1, finDot_comm]
  pmul_add_left u v w := by
    rw [surface_kahlerMul_eq]
    unfold surfaceMul surfaceCup
    dsimp [surfaceKahlerData, surfaceVS2]
    apply Prod.ext
    · rw [finDot_add_left]
      let _ : Field K := toField F
      change (u.1 + v.1) * w.1 + -(finDot F u.2 w.2 + finDot F v.2 w.2) =
        (u.1 * w.1 + -finDot F u.2 w.2) + (v.1 * w.1 + -finDot F v.2 w.2)
      ring
    · funext i
      exact (F.zero_add F.zero).symm
  pmul_smul_left a u v := by
    rw [surface_kahlerMul_eq]
    unfold surfaceMul surfaceCup
    dsimp [surfaceKahlerData, surfaceVS2]
    apply Prod.ext
    · rw [finDot_smul_left]
      let _ : Field K := toField F
      change (a * u.1) * v.1 + -(a * finDot F u.2 v.2) =
        a * (u.1 * v.1 + -finDot F u.2 v.2)
      ring
    · funext i
      let _ : Field K := toField F
      change (0 : K) = a * 0
      ring

/-! ### Part 3 -/

lemma part3_proof : Part3SurfaceClassification := by
  intro K F k
  let D := surfaceKahlerData F k
  let A := surfaceAlgebra F k
  refine ⟨D, A, rfl, rfl, rfl, rfl, rfl, rfl, surface_kahlerMul_eq F k, ?_, ?_, ?_⟩
  · intro hk0
    subst hk0
    have hfin0 : ∀ x : Fin 0 → K, x = fun _ => F.zero := fun x => funext (fun i => i.elim0)
    have hpmul0 : ∀ u v : SurfaceH2 K 0, A.pmul u v = (F.mul u.1 v.1, fun _ => F.zero) := by
      intro u v
      change kahlerMul (surfaceKahlerData F 0) u v = _
      rw [surface_kahlerMul_eq]
      unfold surfaceMul surfaceCup finDot
      rw [ofFinSum]
      let _ : Field K := toField F
      apply Prod.ext
      · change u.1 * v.1 + -0 = u.1 * v.1
        ring
      · rfl
    have hip0 : ∀ u v : SurfaceH2 K 0, A.ip u v = F.mul u.1 v.1 := by
      intro u v
      change surfaceIP F u v = F.mul u.1 v.1
      unfold surfaceIP finDot
      rw [ofFinSum]
      let _ : Field K := toField F
      change u.1 * v.1 + 0 = u.1 * v.1
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u v w
      unfold algAssoc
      rw [hpmul0, hpmul0, hpmul0, hpmul0]
      dsimp [A, surfaceAlgebra, surfaceKahlerData, surfaceVS2]
      apply Prod.ext
      · let _ : Field K := toField F
        change (u.1 * v.1) * w.1 + -(u.1 * (v.1 * w.1)) = 0
        ring
      · funext i; exact i.elim0
    · intro u
      rw [hpmul0]
      apply Prod.ext
      · exact F.one_mul u.1
      · funext i; exact i.elim0
    · intro u v w
      rw [hip0, hpmul0, hip0, hpmul0]
      exact F.mul_assoc u.1 v.1 w.1
    · intro u v z w
      unfold algCurv
      rw [hip0, hpmul0, hpmul0, hip0, hpmul0, hpmul0]
      let _ : Field K := toField F
      change -((u.1 * w.1) * (v.1 * z.1)) + ((u.1 * z.1) * (v.1 * w.1)) = 0
      ring
  · intro hk e0
    have hmul_eq : A.pmul = surfaceMul F := surface_kahlerMul_eq F k
    have hom_e0 : A.pmul D.omega e0 = (F.zero, fun _ => F.zero) := by
      rw [hmul_eq]
      unfold surfaceMul surfaceCup
      dsimp [D, surfaceKahlerData, e0, surfacePrimBasis]
      rw [finDot_zero_left]
      apply Prod.ext
      · let _ : Field K := toField F
        change 1 * 0 + -(0 : K) = 0
        ring
      · rfl
    have he0_e0 : A.pmul e0 e0 = (F.neg F.one, fun _ => F.zero) := by
      rw [hmul_eq]
      unfold surfaceMul surfaceCup
      have hdot_e0 : finDot F e0.2 e0.2 = F.one := finDot_basis_self F ⟨0, hk⟩
      dsimp [e0, surfacePrimBasis] at hdot_e0 ⊢
      rw [hdot_e0]
      apply Prod.ext
      · dsimp
        let _ : Field K := toField F
        simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
          show F.neg = (- ·) from rfl, show F.zero = 0 from rfl, show F.one = 1 from rfl]
        ring
      · rfl
    have hom_om : A.pmul D.omega D.omega = (F.one, fun _ => F.zero) := by
      rw [hmul_eq]
      unfold surfaceMul surfaceCup
      dsimp [D, surfaceKahlerData]
      rw [finDot_zero_left]
      apply Prod.ext
      · let _ : Field K := toField F
        change 1 * 1 + -(0 : K) = 1
        ring
      · rfl
    refine ⟨?_, ?_, ?_⟩
    · intro hassoc
      unfold algAssoc at hassoc
      rw [hom_e0, he0_e0] at hassoc
      have h1 : A.pmul (F.zero, fun _ => F.zero) e0 = (F.zero, fun _ => F.zero) := by
        rw [hmul_eq]
        unfold surfaceMul surfaceCup
        dsimp [e0, surfacePrimBasis]
        rw [finDot_zero_left]
        apply Prod.ext
        · let _ : Field K := toField F
          change 0 * 0 + -(0 : K) = 0
          ring
        · rfl
      have h2 : A.pmul D.omega (F.neg F.one, fun _ => F.zero) = (F.neg F.one, fun _ => F.zero) := by
        rw [hmul_eq]
        unfold surfaceMul surfaceCup
        dsimp [D, surfaceKahlerData]
        rw [finDot_zero_left]
        apply Prod.ext
        · let _ : Field K := toField F
          change 1 * -1 + -(0 : K) = -1
          ring
        · rfl
      rw [h1, h2] at hassoc
      have hf := congrArg Prod.fst hassoc
      dsimp [A, surfaceAlgebra, surfaceKahlerData, surfaceVS2] at hf
      let _ : Field K := toField F
      have h10 : (1 : K) = 0 := by
        calc (1 : K) = 0 + -(-1) := by ring
          _ = 0 := hf
      exact one_ne_zero F h10
    · rintro ⟨e, he⟩
      have h := he e0
      rw [hmul_eq] at h
      have h2 := congrArg (fun p : SurfaceH2 K k => p.2 ⟨0, hk⟩) h
      dsimp [surfaceMul, e0, surfacePrimBasis] at h2
      exact (one_ne_zero F).symm h2
    · unfold algCurv
      rw [hom_om, he0_e0, hom_e0, A.pmul_comm e0 D.omega, hom_e0]
      let _ : Field K := toField F
      change - surfaceIP F (F.one, fun _ => F.zero) (F.neg F.one, fun _ => F.zero) +
        surfaceIP F (F.zero, fun _ => F.zero) (F.zero, fun _ => F.zero) = F.one
      unfold surfaceIP
      rw [finDot_zero_left]
      dsimp
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
        show F.neg = (- ·) from rfl, show F.zero = 0 from rfl, show F.one = 1 from rfl]
      ring
  · intro u0 v0 hu0 hv0 hip
    have h2_ne : ofNat F 2 ≠ F.zero := ofNat_ne_zero F (by decide)
    have hu0_1 : u0.1 = F.zero := by
      have h : F.mul (ofNat F 2) u0.1 = F.zero := hu0
      let _ : Field K := toField F
      have h2_ne' : (ofNat F 2 : K) ≠ 0 := h2_ne
      change (ofNat F 2 : K) * u0.1 = 0 at h
      change u0.1 = 0
      calc u0.1 = (ofNat F 2 : K)⁻¹ * (ofNat F 2 * u0.1) := by field_simp [h2_ne']
        _ = (ofNat F 2 : K)⁻¹ * 0 := by rw [h]
        _ = 0 := by ring
    have hv0_1 : v0.1 = F.zero := by
      have h : F.mul (ofNat F 2) v0.1 = F.zero := hv0
      let _ : Field K := toField F
      have h2_ne' : (ofNat F 2 : K) ≠ 0 := h2_ne
      change (ofNat F 2 : K) * v0.1 = 0 at h
      change v0.1 = 0
      calc v0.1 = (ofNat F 2 : K)⁻¹ * (ofNat F 2 * v0.1) := by field_simp [h2_ne']
        _ = (ofNat F 2 : K)⁻¹ * 0 := by rw [h]
        _ = 0 := by ring
    have hdot : finDot F u0.2 v0.2 = F.zero := by
      have h : surfaceIP F u0 v0 = F.zero := hip
      unfold surfaceIP at h
      rw [hu0_1, hv0_1] at h
      let _ : Field K := toField F
      change (0 : K) * 0 + finDot F u0.2 v0.2 = 0 at h
      change finDot F u0.2 v0.2 = 0
      calc finDot F u0.2 v0.2 = 0 * 0 + finDot F u0.2 v0.2 := by ring
        _ = 0 := h
    have hmul_eq : A.pmul = surfaceMul F := surface_kahlerMul_eq F k
    unfold algCurv
    rw [hmul_eq]
    unfold surfaceMul surfaceCup
    let _ : Field K := toField F
    change - surfaceIP F (F.add (F.mul u0.1 u0.1) (F.neg (finDot F u0.2 u0.2)), fun _ => F.zero)
        (F.add (F.mul v0.1 v0.1) (F.neg (finDot F v0.2 v0.2)), fun _ => F.zero) +
      surfaceIP F (F.add (F.mul u0.1 v0.1) (F.neg (finDot F u0.2 v0.2)), fun _ => F.zero)
        (F.add (F.mul v0.1 u0.1) (F.neg (finDot F v0.2 u0.2)), fun _ => F.zero) =
      F.neg (F.mul (surfaceIP F u0 u0) (surfaceIP F v0 v0))
    unfold surfaceIP
    rw [finDot_zero_left, hu0_1, hv0_1, hdot, finDot_comm F v0.2 u0.2, hdot]
    dsimp
    change -((0 * 0 + -finDot F u0.2 u0.2) * (0 * 0 + -finDot F v0.2 v0.2) + 0) +
      ((0 * 0 + -0) * (0 * 0 + -0) + 0) =
      -((0 * 0 + finDot F u0.2 u0.2) * (0 * 0 + finDot F v0.2 v0.2))
    ring

/-! ### Part 4 helpers -/

def threefoldVS {K : Type} (F : OrderedField K) : VecSpace F (ThreefoldH K) where
  vzero := fun _ => F.zero
  vadd x y := fun i => F.add (x i) (y i)
  vneg x := fun i => F.neg (x i)
  vsmul a x := fun i => F.mul a (x i)
  vadd_assoc x y z := funext fun i => F.add_assoc (x i) (y i) (z i)
  vadd_comm x y := funext fun i => F.add_comm (x i) (y i)
  vzero_add x := funext fun i => F.zero_add (x i)
  vadd_left_neg x := funext fun i => F.add_left_neg (x i)
  vsmul_one x := funext fun i => F.one_mul (x i)
  vsmul_mul a b x := funext fun i => F.mul_assoc a b (x i)
  vsmul_add a x y := funext fun i => F.left_distrib a (x i) (y i)
  vadd_smul a b x := funext fun i => by
    let _ : Field K := toField F
    change (a + b) * x i = a * x i + b * x i
    ring

lemma fin3_cases {P : Fin 3 → Prop} (h0 : P ⟨0, by decide⟩)
    (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) (i : Fin 3) : P i := by
  rcases i with ⟨n, hn⟩
  match n with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | _ + 3 => omega

def threefoldLam2 {K : Type} (F : OrderedField K) (t u : ThreefoldH K) : K :=
  F.add (F.add (F.mul (F.inv (t ⟨0, by decide⟩)) (u ⟨0, by decide⟩))
               (F.mul (F.inv (t ⟨1, by decide⟩)) (u ⟨1, by decide⟩)))
        (F.mul (F.inv (t ⟨2, by decide⟩)) (u ⟨2, by decide⟩))

def threefoldLam4 {K : Type} (F : OrderedField K) (t y : ThreefoldH K) : ThreefoldH K :=
  fun i =>
    match i.1 with
    | 0 => F.add (F.mul (F.inv (t ⟨2, by decide⟩)) (y ⟨1, by decide⟩))
                 (F.mul (F.inv (t ⟨1, by decide⟩)) (y ⟨2, by decide⟩))
    | 1 => F.add (F.mul (F.inv (t ⟨0, by decide⟩)) (y ⟨2, by decide⟩))
                 (F.mul (F.inv (t ⟨2, by decide⟩)) (y ⟨0, by decide⟩))
    | _ => F.add (F.mul (F.inv (t ⟨1, by decide⟩)) (y ⟨0, by decide⟩))
                 (F.mul (F.inv (t ⟨0, by decide⟩)) (y ⟨1, by decide⟩))

def threefoldKahlerData {K : Type} (F : OrderedField K) (t : ThreefoldH K)
    (ht : ∀ i : Fin 3, F.lt F.zero (t i)) :
    KahlerH11Data F (ThreefoldH K) (ThreefoldH K) where
  dim := 3
  hdim := by decide
  VS2 := threefoldVS F
  VS4 := threefoldVS F
  cup := threefoldCup F
  cup_comm u v := by
    funext i
    rcases i with ⟨n, hn⟩
    match n with
    | 0 | 1 | 2 =>
      unfold threefoldCup
      dsimp
      let _ : Field K := toField F
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl]
      ring
    | _ + 3 => omega
  cup_add_left u v w := by
    funext i
    rcases i with ⟨n, hn⟩
    match n with
    | 0 | 1 | 2 =>
      unfold threefoldCup
      dsimp [threefoldVS]
      let _ : Field K := toField F
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl]
      ring
    | _ + 3 => omega
  cup_smul_left a u v := by
    funext i
    rcases i with ⟨n, hn⟩
    match n with
    | 0 | 1 | 2 =>
      unfold threefoldCup
      dsimp [threefoldVS]
      let _ : Field K := toField F
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl]
      ring
    | _ + 3 => omega
  omega := t
  lam2 := threefoldLam2 F t
  lam2_add u v := by
    unfold threefoldLam2
    dsimp [threefoldVS]
    let _ : Field K := toField F
    simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl]
    ring
  lam2_smul a u := by
    unfold threefoldLam2
    dsimp [threefoldVS]
    let _ : Field K := toField F
    simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl]
    ring
  lam4 := threefoldLam4 F t
  lam4_add x y := by
    funext i
    rcases i with ⟨n, hn⟩
    match n with
    | 0 | 1 | 2 =>
      unfold threefoldLam4
      dsimp [threefoldVS]
      let _ : Field K := toField F
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl]
      ring
    | _ + 3 => omega
  lam4_smul a x := by
    funext i
    rcases i with ⟨n, hn⟩
    match n with
    | 0 | 1 | 2 =>
      unfold threefoldLam4
      dsimp [threefoldVS]
      let _ : Field K := toField F
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl]
      ring
    | _ + 3 => omega
  sl2_deg0 := by
    have ht0 : t ⟨0, by decide⟩ ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht ⟨0, by decide⟩)
    have ht1 : t ⟨1, by decide⟩ ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht ⟨1, by decide⟩)
    have ht2 : t ⟨2, by decide⟩ ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht ⟨2, by decide⟩)
    unfold threefoldLam2
    let _ : Field K := toField F
    have h0' : (t ⟨0, by decide⟩ : K) ≠ 0 := ht0
    have h1' : (t ⟨1, by decide⟩ : K) ≠ 0 := ht1
    have h2' : (t ⟨2, by decide⟩ : K) ≠ 0 := ht2
    change (t ⟨0, by decide⟩)⁻¹ * t ⟨0, by decide⟩ +
      (t ⟨1, by decide⟩)⁻¹ * t ⟨1, by decide⟩ +
      (t ⟨2, by decide⟩)⁻¹ * t ⟨2, by decide⟩ = ofNat F 3
    change _ = (((0 : K) + 1) + 1) + 1
    field_simp [h0', h1', h2']
    ring
  sl2_deg2 u := by
    have ht0 : t ⟨0, by decide⟩ ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht ⟨0, by decide⟩)
    have ht1 : t ⟨1, by decide⟩ ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht ⟨1, by decide⟩)
    have ht2 : t ⟨2, by decide⟩ ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht ⟨2, by decide⟩)
    funext i
    rcases i with ⟨n, hn⟩
    match n with
    | 0 | 1 | 2 =>
      unfold threefoldLam4 threefoldCup threefoldLam2
      dsimp [threefoldVS]
      let _ : Field K := toField F
      have h0' : (t 0 : K) ≠ 0 := ht0
      have h1' : (t 1 : K) ≠ 0 := ht1
      have h2' : (t 2 : K) ≠ 0 := ht2
      have hof1 : ofNat F 1 = (1 : K) := by change (0 : K) + 1 = 1; ring
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
        show F.inv = (·⁻¹) from rfl, hof1]
      field_simp [h0', h1', h2']
      ring
    | _ + 3 => omega

def threefoldAlgebra {K : Type} (F : OrderedField K) (t : ThreefoldH K)
    (ht : ∀ i : Fin 3, F.lt F.zero (t i)) :
    MetricCommAlgebra F (ThreefoldH K) where
  toVecSpace := (threefoldKahlerData F t ht).VS2
  ip := threefoldIP F t
  pmul := kahlerMul (threefoldKahlerData F t ht)
  ip_symm u v := by
    unfold threefoldIP
    apply ofFinSum_congr
    intro i
    exact F.mul_comm _ _
  ip_add_left u v w := by
    unfold threefoldIP
    rw [← ofFinSum_add]
    apply ofFinSum_congr
    intro i
    dsimp [threefoldKahlerData, threefoldVS]
    let _ : Field K := toField F
    change ((t i)⁻¹ * (u i + v i)) * ((t i)⁻¹ * w i) =
      ((t i)⁻¹ * u i) * ((t i)⁻¹ * w i) + ((t i)⁻¹ * v i) * ((t i)⁻¹ * w i)
    ring
  ip_smul_left a u v := by
    unfold threefoldIP
    rw [← ofFinSum_smul]
    apply ofFinSum_congr
    intro i
    dsimp [threefoldKahlerData, threefoldVS]
    let _ : Field K := toField F
    change ((t i)⁻¹ * (a * u i)) * ((t i)⁻¹ * v i) =
      a * (((t i)⁻¹ * u i) * ((t i)⁻¹ * v i))
    ring
  ip_self_pos u hu := by
    unfold threefoldIP
    have hx : ∃ i : Fin 3, u i ≠ F.zero := by
      by_contra hnone
      apply hu
      funext i
      by_contra hi
      exact hnone ⟨i, hi⟩
    rcases hx with ⟨i, hi⟩
    have hti : F.inv (t i) ≠ F.zero := by
      intro hinv
      have hne : t i ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht i)
      have hmul := F.mul_inv_cancel (t i) hne
      rw [hinv] at hmul
      let _ : Field K := toField F
      have h01 : (0 : K) = 1 := by
        calc (0 : K) = t i * 0 := by ring
          _ = 1 := hmul
      exact one_ne_zero F h01.symm
    have hprod_ne : F.mul (F.inv (t i)) (u i) ≠ F.zero := by
      intro hp
      let _ : Field K := toField F
      have hp' : (t i)⁻¹ * u i = 0 := hp
      have hne : t i ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht i)
      have ht' : (t i : K) ≠ 0 := hne
      apply hi
      change u i = 0
      calc u i = t i * ((t i)⁻¹ * u i) := by field_simp [ht']
        _ = t i * 0 := by rw [hp']
        _ = 0 := by ring
    exact ofFinSum_pos_of_exists F
      (fun j => F.mul (F.mul (F.inv (t j)) (u j)) (F.mul (F.inv (t j)) (u j)))
      (fun j => zero_le_mul_self F (F.mul (F.inv (t j)) (u j)))
      ⟨i, zero_lt_mul_self F hprod_ne⟩
  pmul_comm u v := by
    unfold kahlerMul
    rw [(threefoldKahlerData F t ht).cup_comm]
  pmul_add_left u v w := by
    unfold kahlerMul
    rw [(threefoldKahlerData F t ht).cup_add_left,
      (threefoldKahlerData F t ht).lam4_add,
      (threefoldKahlerData F t ht).VS2.vsmul_add]
  pmul_smul_left a u v := by
    unfold kahlerMul
    rw [(threefoldKahlerData F t ht).cup_smul_left,
      (threefoldKahlerData F t ht).lam4_smul,
      ← (threefoldKahlerData F t ht).VS2.vsmul_mul,
      F.mul_comm (F.inv (ofNat F 2)) a,
      (threefoldKahlerData F t ht).VS2.vsmul_mul]

/-! ### Part 4 -/

lemma part4_proof : Part4ThreefoldProduct := by
  intro K F t ht
  have ht0 : t ⟨0, by decide⟩ ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht ⟨0, by decide⟩)
  have ht1 : t ⟨1, by decide⟩ ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht ⟨1, by decide⟩)
  have ht2 : t ⟨2, by decide⟩ ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ ht ⟨2, by decide⟩)
  have h2_ne : ofNat F 2 ≠ F.zero := ofNat_ne_zero F (by decide)
  let D := threefoldKahlerData F t ht
  let A := threefoldAlgebra F t ht
  let D1 := threefoldKahlerData F (threefoldUnitClass F) (fun _ => F.zero_lt_one)
  refine ⟨D, A, D1, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro b0 b1
    have hb0b1 : A.pmul b0 b1 = fun i : Fin 3 =>
        match i.1 with
        | 0 => F.mul (F.inv (ofNat F 2)) (t ⟨0, by decide⟩)
        | 1 => F.mul (F.inv (ofNat F 2)) (t ⟨1, by decide⟩)
        | _ => F.zero := by
      funext i
      rcases i with ⟨n, hn⟩
      match n with
      | 0 | 1 | 2 =>
        change kahlerMul D b0 b1 _ = _
        unfold kahlerMul
        dsimp [D, threefoldKahlerData, threefoldVS, threefoldLam4, threefoldCup, b0, b1]
        let _ : Field K := toField F
        have h0' : (t 0 : K) ≠ 0 := ht0
        have h1' : (t 1 : K) ≠ 0 := ht1
        have h2' : (t 2 : K) ≠ 0 := ht2
        have hof2 : ofNat F 2 = (2 : K) := by change (0 : K) + 1 + 1 = 2; ring
        have h2_ne' : (2 : K) ≠ 0 := by rw [← hof2]; exact h2_ne
        simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
          show F.inv = (·⁻¹) from rfl, show F.zero = 0 from rfl, hof2]
        field_simp [h0', h1', h2', h2_ne']
        ring
      | _ + 3 => omega
    have hb1b1 : A.pmul b1 b1 = fun _ : Fin 3 => F.zero := by
      funext i
      rcases i with ⟨n, hn⟩
      match n with
      | 0 | 1 | 2 =>
        change kahlerMul D b1 b1 _ = _
        unfold kahlerMul
        dsimp [D, threefoldKahlerData, threefoldVS, threefoldLam4, threefoldCup, b1]
        let _ : Field K := toField F
        simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
          show F.inv = (·⁻¹) from rfl, show F.zero = 0 from rfl]
        ring
      | _ + 3 => omega
    have hb0b0 : A.pmul b0 b0 = fun _ : Fin 3 => F.zero := by
      funext i
      rcases i with ⟨n, hn⟩
      match n with
      | 0 | 1 | 2 =>
        change kahlerMul D b0 b0 _ = _
        unfold kahlerMul
        dsimp [D, threefoldKahlerData, threefoldVS, threefoldLam4, threefoldCup, b0]
        let _ : Field K := toField F
        simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
          show F.inv = (·⁻¹) from rfl, show F.zero = 0 from rfl]
        ring
      | _ + 3 => omega
    refine ⟨?_, ?_, ?_⟩
    · intro hassoc
      have h0 := congrArg (fun f : ThreefoldH K => f ⟨0, by decide⟩) hassoc
      unfold algAssoc at h0
      rw [hb0b1, hb1b1] at h0
      have hzero : A.pmul b0 (fun _ : Fin 3 => F.zero) = fun _ : Fin 3 => F.zero := by
        funext i
        rcases i with ⟨n, hn⟩
        match n with
        | 0 | 1 | 2 =>
          change kahlerMul D b0 (fun _ => F.zero) _ = _
          unfold kahlerMul
          dsimp [D, threefoldKahlerData, threefoldVS, threefoldLam4, threefoldCup, b0]
          let _ : Field K := toField F
          simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
            show F.inv = (·⁻¹) from rfl, show F.zero = 0 from rfl]
          ring
        | _ + 3 => omega
      rw [hzero] at h0
      let _ : Field K := toField F
      have h0' : (t 0 : K) ≠ 0 := ht0
      have h1' : (t 1 : K) ≠ 0 := ht1
      have h2' : (t 2 : K) ≠ 0 := ht2
      have h2_ne' : (ofNat F 2 : K) ≠ 0 := h2_ne
      change ((ofNat F 2 : K)⁻¹ * ((t 2)⁻¹ * (0 * 0 +
          (ofNat F 2 : K)⁻¹ * t 0 * 0) +
          (t 1)⁻¹ * ((ofNat F 2 : K)⁻¹ * t 0 * t 1 +
          (ofNat F 2 : K)⁻¹ * t 1 * 0)) + -(0 : K)) = 0 at h0
      have ht0_eq : (t 0 : K) = 0 := by
        calc (t 0 : K)
            = (ofNat F 2 : K) * (ofNat F 2 : K) *
                ((ofNat F 2 : K)⁻¹ * ((t 2)⁻¹ * (0 * 0 +
                  (ofNat F 2 : K)⁻¹ * t 0 * 0) +
                  (t 1)⁻¹ * ((ofNat F 2 : K)⁻¹ * t 0 * t 1 +
                  (ofNat F 2 : K)⁻¹ * t 1 * 0)) + -(0 : K)) := by
                field_simp [h0', h1', h2', h2_ne']
                ring
          _ = (ofNat F 2 : K) * (ofNat F 2 : K) * 0 := by rw [h0]
          _ = 0 := by ring
      exact ht0 ht0_eq
    · rintro ⟨e, he⟩
      have h := he b0
      have h1 := congrArg (fun f : ThreefoldH K => f ⟨1, by decide⟩) h
      have h2 := congrArg (fun f : ThreefoldH K => f ⟨2, by decide⟩) h
      have h0 := congrArg (fun f : ThreefoldH K => f ⟨0, by decide⟩) h
      change kahlerMul D e b0 ⟨1, by decide⟩ = b0 ⟨1, by decide⟩ at h1
      change kahlerMul D e b0 ⟨2, by decide⟩ = b0 ⟨2, by decide⟩ at h2
      change kahlerMul D e b0 ⟨0, by decide⟩ = b0 ⟨0, by decide⟩ at h0
      unfold kahlerMul at h1 h2 h0
      dsimp [D, threefoldKahlerData, threefoldVS, threefoldLam4, threefoldCup, b0] at h1 h2 h0
      let _ : Field K := toField F
      have h0' : (t 0 : K) ≠ 0 := ht0
      have h1' : (t 1 : K) ≠ 0 := ht1
      have h2' : (t 2 : K) ≠ 0 := ht2
      have hof2 : ofNat F 2 = (2 : K) := by change (0 : K) + 1 + 1 = 2; ring
      have h2_ne' : (2 : K) ≠ 0 := by rw [← hof2]; exact h2_ne
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
        show F.inv = (·⁻¹) from rfl, show F.zero = 0 from rfl, hof2] at h1 h2 h0
      change (2 : K)⁻¹ * ((t 0)⁻¹ * (e 0 * 0 + e 1 * t 0) +
          (t 2)⁻¹ * (e 1 * 0 + e 2 * 0)) = 0 at h1
      change (2 : K)⁻¹ * ((t 1)⁻¹ * (e 1 * 0 + e 2 * 0) +
          (t 0)⁻¹ * (e 2 * t 0 + e 0 * 0)) = 0 at h2
      change (2 : K)⁻¹ * ((t 2)⁻¹ * (e 2 * t 0 + e 0 * 0) +
          (t 1)⁻¹ * (e 0 * 0 + e 1 * t 0)) = t 0 at h0
      have he1 : e 1 = 0 := by
        calc e 1 = (2 : K) * ((2 : K)⁻¹ * ((t 0)⁻¹ * (e 0 * 0 + e 1 * t 0) +
                (t 2)⁻¹ * (e 1 * 0 + e 2 * 0))) := by
                field_simp [h0', h2', h2_ne']
                ring
          _ = (2 : K) * 0 := by rw [h1]
          _ = 0 := by ring
      have he2 : e 2 = 0 := by
        calc e 2 = (2 : K) * ((2 : K)⁻¹ * ((t 1)⁻¹ * (e 1 * 0 + e 2 * 0) +
                (t 0)⁻¹ * (e 2 * t 0 + e 0 * 0))) := by
                field_simp [h0', h1', h2_ne']
                ring
          _ = (2 : K) * 0 := by rw [h2]
          _ = 0 := by ring
      rw [he1, he2] at h0
      have ht0_eq : (t 0 : K) = 0 := by
        calc (t 0 : K) = (2 : K)⁻¹ * ((t 2)⁻¹ * (0 * t 0 + e 0 * 0) +
                (t 1)⁻¹ * (e 0 * 0 + 0 * t 0)) := h0.symm
          _ = 0 := by ring
      exact ht0 ht0_eq
    · unfold algCurv
      rw [hb0b0, hb1b1, A.pmul_comm b1 b0, hb0b1]
      dsimp only [A, threefoldAlgebra]
      unfold threefoldIP
      rw [ofFinSum, ofFinSum, ofFinSum, ofFinSum, ofFinSum, ofFinSum, ofFinSum, ofFinSum]
      dsimp
      let _ : Field K := toField F
      have h0' : (t 0 : K) ≠ 0 := ht0
      have h1' : (t 1 : K) ≠ 0 := ht1
      have h2' : (t 2 : K) ≠ 0 := ht2
      have hof2 : ofNat F 2 = (2 : K) := by change (0 : K) + 1 + 1 = 2; ring
      have h2_ne' : (2 : K) ≠ 0 := by rw [← hof2]; exact h2_ne
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
        show F.neg = (- ·) from rfl, show F.inv = (·⁻¹) from rfl,
        show F.zero = 0 from rfl, hof2]
      field_simp [h0', h1', h2', h2_ne']
      ring
  · intro u v
    funext i
    rcases i with ⟨n, hn⟩
    match n with
    | 0 | 1 | 2 =>
      unfold threefoldRescale kahlerMul
      dsimp [D, D1, threefoldKahlerData, threefoldVS, threefoldLam4, threefoldCup, threefoldUnitClass]
      let _ : Field K := toField F
      have h0' : (t 0 : K) ≠ 0 := ht0
      have h1' : (t 1 : K) ≠ 0 := ht1
      have h2' : (t 2 : K) ≠ 0 := ht2
      have hof2 : ofNat F 2 = (2 : K) := by change (0 : K) + 1 + 1 = 2; ring
      have h2_ne' : (2 : K) ≠ 0 := by rw [← hof2]; exact h2_ne
      have h1_ne' : (1 : K) ≠ 0 := one_ne_zero F
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
        show F.inv = (·⁻¹) from rfl, show F.one = 1 from rfl, hof2]
      field_simp [h0', h1', h2', h2_ne', h1_ne']
    | _ + 3 => omega
  · intro lam _ Dlam _ _ hcup hlam4 hsmul u v
    unfold kahlerMul
    rw [hcup, hsmul, hlam4]
    change D.VS2.vsmul (F.inv (ofNat F 2)) (D.VS2.vsmul (F.inv lam) (D.lam4 (D.cup u v))) =
      D.VS2.vsmul (F.inv lam) (D.VS2.vsmul (F.inv (ofNat F 2)) (D.lam4 (D.cup u v)))
    rw [← D.VS2.vsmul_mul, F.mul_comm (F.inv (ofNat F 2)) (F.inv lam), D.VS2.vsmul_mul]
  · intro p1 p2
    have hp1_prim : IsPrimitive D p1 := by
      unfold IsPrimitive
      dsimp [D, threefoldKahlerData, threefoldLam2, p1]
      let _ : Field K := toField F
      have h0' : (t 0 : K) ≠ 0 := ht0
      have h1' : (t 1 : K) ≠ 0 := ht1
      have h2' : (t 2 : K) ≠ 0 := ht2
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
        show F.neg = (- ·) from rfl, show F.inv = (·⁻¹) from rfl,
        show F.zero = 0 from rfl]
      field_simp [h0', h1', h2']
      ring
    have hp2_prim : IsPrimitive D p2 := by
      unfold IsPrimitive
      dsimp [D, threefoldKahlerData, threefoldLam2, p2]
      let _ : Field K := toField F
      have h0' : (t 0 : K) ≠ 0 := ht0
      have h1' : (t 1 : K) ≠ 0 := ht1
      have h2' : (t 2 : K) ≠ 0 := ht2
      have hof2 : ofNat F 2 = (2 : K) := by change (0 : K) + 1 + 1 = 2; ring
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
        show F.neg = (- ·) from rfl, show F.inv = (·⁻¹) from rfl,
        show F.zero = 0 from rfl, hof2]
      field_simp [h0', h1', h2']
      ring
    have hip12 : A.ip p1 p2 = F.zero := by
      change threefoldIP F t p1 p2 = F.zero
      unfold threefoldIP
      rw [ofFinSum, ofFinSum, ofFinSum, ofFinSum]
      dsimp [p1, p2]
      let _ : Field K := toField F
      have h0' : (t 0 : K) ≠ 0 := ht0
      have h1' : (t 1 : K) ≠ 0 := ht1
      have h2' : (t 2 : K) ≠ 0 := ht2
      simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
        show F.neg = (- ·) from rfl, show F.inv = (·⁻¹) from rfl,
        show F.zero = 0 from rfl]
      field_simp [h0', h1', h2']
      ring
    have hp11 : A.pmul p1 p1 = fun i : Fin 3 =>
        match i.1 with
        | 0 => F.neg (t ⟨0, by decide⟩)
        | 1 => F.neg (t ⟨1, by decide⟩)
        | _ => F.zero := by
      funext i
      rcases i with ⟨n, hn⟩
      match n with
      | 0 | 1 | 2 =>
        change kahlerMul D p1 p1 _ = _
        unfold kahlerMul
        dsimp [D, threefoldKahlerData, threefoldVS, threefoldLam4, threefoldCup, p1]
        let _ : Field K := toField F
        have h0' : (t 0 : K) ≠ 0 := ht0
        have h1' : (t 1 : K) ≠ 0 := ht1
        have h2' : (t 2 : K) ≠ 0 := ht2
        have hof2 : ofNat F 2 = (2 : K) := by change (0 : K) + 1 + 1 = 2; ring
        have h2_ne' : (2 : K) ≠ 0 := by rw [← hof2]; exact h2_ne
        simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
          show F.neg = (- ·) from rfl, show F.inv = (·⁻¹) from rfl,
          show F.zero = 0 from rfl, hof2]
        field_simp [h0', h1', h2', h2_ne']
        ring
      | _ + 3 => omega
    have hp22 : A.pmul p2 p2 = fun i : Fin 3 =>
        match i.1 with
        | 0 => F.neg (t ⟨0, by decide⟩)
        | 1 => F.neg (t ⟨1, by decide⟩)
        | _ => F.neg (F.mul (ofNat F 4) (t ⟨2, by decide⟩)) := by
      funext i
      rcases i with ⟨n, hn⟩
      match n with
      | 0 | 1 | 2 =>
        change kahlerMul D p2 p2 _ = _
        unfold kahlerMul
        dsimp [D, threefoldKahlerData, threefoldVS, threefoldLam4, threefoldCup, p2]
        let _ : Field K := toField F
        have h0' : (t 0 : K) ≠ 0 := ht0
        have h1' : (t 1 : K) ≠ 0 := ht1
        have h2' : (t 2 : K) ≠ 0 := ht2
        have hof2 : ofNat F 2 = (2 : K) := by change (0 : K) + 1 + 1 = 2; ring
        have hof4 : ofNat F 4 = (4 : K) := by change (0 : K) + 1 + 1 + 1 + 1 = 4; ring
        have h2_ne' : (2 : K) ≠ 0 := by rw [← hof2]; exact h2_ne
        simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
          show F.neg = (- ·) from rfl, show F.inv = (·⁻¹) from rfl,
          hof2, hof4]
        field_simp [h0', h1', h2', h2_ne']
        ring
      | _ + 3 => omega
    have hp12 : A.pmul p1 p2 = fun i : Fin 3 =>
        match i.1 with
        | 0 => F.neg (t ⟨0, by decide⟩)
        | 1 => t ⟨1, by decide⟩
        | _ => F.zero := by
      funext i
      rcases i with ⟨n, hn⟩
      match n with
      | 0 | 1 | 2 =>
        change kahlerMul D p1 p2 _ = _
        unfold kahlerMul
        dsimp [D, threefoldKahlerData, threefoldVS, threefoldLam4, threefoldCup, p1, p2]
        let _ : Field K := toField F
        have h0' : (t 0 : K) ≠ 0 := ht0
        have h1' : (t 1 : K) ≠ 0 := ht1
        have h2' : (t 2 : K) ≠ 0 := ht2
        have hof2 : ofNat F 2 = (2 : K) := by change (0 : K) + 1 + 1 = 2; ring
        have h2_ne' : (2 : K) ≠ 0 := by rw [← hof2]; exact h2_ne
        simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
          show F.neg = (- ·) from rfl, show F.inv = (·⁻¹) from rfl,
          show F.zero = 0 from rfl, hof2]
        field_simp [h0', h1', h2', h2_ne']
        ring
      | _ + 3 => omega
    refine ⟨hp1_prim, hp2_prim, hip12, ?_⟩
    unfold algCurv
    rw [hp11, hp22, A.pmul_comm p2 p1, hp12]
    dsimp only [A, threefoldAlgebra]
    unfold threefoldIP
    rw [ofFinSum, ofFinSum, ofFinSum, ofFinSum, ofFinSum, ofFinSum, ofFinSum, ofFinSum]
    dsimp
    let _ : Field K := toField F
    have h0' : (t 0 : K) ≠ 0 := ht0
    have h1' : (t 1 : K) ≠ 0 := ht1
    have h2' : (t 2 : K) ≠ 0 := ht2
    have hof4 : ofNat F 4 = (4 : K) := by change (0 : K) + 1 + 1 + 1 + 1 = 4; ring
    simp only [show F.add = (· + ·) from rfl, show F.mul = (· * ·) from rfl,
      show F.neg = (- ·) from rfl, show F.inv = (·⁻¹) from rfl,
      show F.zero = 0 from rfl, hof4]
    field_simp [h0', h1', h2']
    ring

end OMA.P_mo_298471

theorem OMA.solution : type_of% @OMA.S_mo_298471.main := by
  exact ⟨OMA.P_mo_298471.part1_proof, OMA.P_mo_298471.part2_proof,
    OMA.P_mo_298471.part3_proof, OMA.P_mo_298471.part4_proof⟩
