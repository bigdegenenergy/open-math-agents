import OMAStatements.S_mo_285181
import Mathlib.Tactic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Lex

open OMA.S_mo_285181

namespace OMA.P_mo_285181

/-! ## Section 1: CommRingOn, SubringOn, IdealPow, and ValMonoidOn Helpers -/

section RingHelpers

variable {α : Type} (R : CommRingOn α)

lemma add_zero (a : α) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

lemma mul_one (a : α) : R.mul a R.one = a := by
  rw [R.mul_comm, R.one_mul]

lemma right_distrib (a b c : α) : R.mul (R.add a b) c = R.add (R.mul a c) (R.mul b c) := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

lemma neg_add_cancel (a : α) : R.add (R.neg a) a = R.zero := by
  rw [R.add_comm, R.add_neg_cancel]

lemma add_left_cancel {a b c : α} (h : R.add a b = R.add a c) : b = c := by
  have h1 := congrArg (R.add (R.neg a)) h
  simpa only [← R.add_assoc, neg_add_cancel R, R.zero_add] using h1

lemma zero_mul (a : α) : R.mul R.zero a = R.zero := by
  have h : R.add (R.mul R.zero a) (R.mul R.zero a) = R.add (R.mul R.zero a) R.zero := by
    rw [← right_distrib, R.zero_add, add_zero]
  exact add_left_cancel R h

lemma mul_zero (a : α) : R.mul a R.zero = R.zero := by
  rw [R.mul_comm, zero_mul]

lemma neg_eq_of_add_eq_zero {a b : α} (h : R.add a b = R.zero) : R.neg a = b := by
  apply add_left_cancel R (a := a)
  rw [R.add_neg_cancel, h]

lemma neg_zero : R.neg R.zero = R.zero := by
  exact neg_eq_of_add_eq_zero R (R.zero_add R.zero)

lemma neg_neg (a : α) : R.neg (R.neg a) = a := by
  exact neg_eq_of_add_eq_zero R (neg_add_cancel R a)

lemma neg_add (a b : α) : R.neg (R.add a b) = R.add (R.neg a) (R.neg b) := by
  apply neg_eq_of_add_eq_zero R
  calc
    R.add (R.add a b) (R.add (R.neg a) (R.neg b))
        = R.add (R.add a (R.neg a)) (R.add b (R.neg b)) := by
          simp only [R.add_assoc]; congr 1; rw [← R.add_assoc, R.add_comm b, R.add_assoc]
    _ = R.zero := by rw [R.add_neg_cancel, R.add_neg_cancel, R.zero_add]

lemma mul_neg (a b : α) : R.mul a (R.neg b) = R.neg (R.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero R
  rw [← R.left_distrib, R.add_neg_cancel, mul_zero]

lemma neg_mul (a b : α) : R.mul (R.neg a) b = R.neg (R.mul a b) := by
  rw [R.mul_comm, mul_neg, R.mul_comm]

lemma ringPow_add (a : α) (m n : Nat) :
    ringPow R a (m + n) = R.mul (ringPow R a m) (ringPow R a n) := by
  induction m with
  | zero => simp [ringPow, R.one_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [ringPow]
    rw [ih, R.mul_assoc]

lemma ringPow_mem (A₀ : SubringOn R) {a : α} (ha : A₀.mem a) (n : Nat) :
    A₀.mem (ringPow R a n) := by
  induction n with
  | zero => exact A₀.one_mem
  | succ n ih => exact A₀.mul_mem ha ih

lemma hom_neg {β : Type} {S : CommRingOn β} (φ : RingHomOn R S) (a : α) :
    φ.toFun (R.neg a) = S.neg (φ.toFun a) := by
  symm
  apply neg_eq_of_add_eq_zero S
  rw [← φ.map_add, R.add_neg_cancel, φ.map_zero]

lemma hom_ringPow {β : Type} {S : CommRingOn β} (φ : RingHomOn R S) (a : α) (n : Nat) :
    φ.toFun (ringPow R a n) = ringPow S (φ.toFun a) n := by
  induction n with
  | zero => exact φ.map_one
  | succ n ih => simp only [ringPow, φ.map_mul, ih]

end RingHelpers

section IdealHelpers

variable {α : Type} (R : CommRingOn α) (A₀ : SubringOn R) (gens : List α)

lemma genIdeal_mem_subring (hgens : ∀ g, g ∈ gens → A₀.mem g) {x : α}
    (hx : GenIdeal R A₀ gens x) : A₀.mem x := by
  induction hx with
  | zero => exact A₀.zero_mem
  | term a g ha hg => exact A₀.mul_mem ha (hgens g hg)
  | add _ _ ih1 ih2 => exact A₀.add_mem ih1 ih2
  | neg _ ih => exact A₀.neg_mem ih

lemma genIdeal_smul {c x : α} (hc : A₀.mem c) (hx : GenIdeal R A₀ gens x) :
    GenIdeal R A₀ gens (R.mul c x) := by
  induction hx with
  | zero => rw [mul_zero]; exact GenIdeal.zero
  | term a g ha hg =>
    rw [← R.mul_assoc]
    exact GenIdeal.term (R.mul c a) g (A₀.mul_mem hc ha) hg
  | add _ _ ih1 ih2 =>
    rw [R.left_distrib]
    exact GenIdeal.add ih1 ih2
  | neg _ ih =>
    rw [mul_neg]
    exact GenIdeal.neg ih

lemma idealProd_smul_left {I P : α → Prop}
    (hI : ∀ c g, A₀.mem c → I g → I (R.mul c g))
    {c x : α} (hc : A₀.mem c) (hx : IdealProd R I P x) :
    IdealProd R I P (R.mul c x) := by
  induction hx with
  | zero => rw [mul_zero]; exact IdealProd.zero
  | mul_mem hg hy =>
    rw [← R.mul_assoc]
    exact IdealProd.mul_mem (hI c _ hc hg) hy
  | add_mem _ _ ih1 ih2 =>
    rw [R.left_distrib]
    exact IdealProd.add_mem ih1 ih2
  | neg_mem _ ih =>
    rw [mul_neg]
    exact IdealProd.neg_mem ih

lemma idealPow_smul (n : Nat) {c x : α} (hc : A₀.mem c)
    (hx : IdealPow R A₀ (GenIdeal R A₀ gens) n x) :
    IdealPow R A₀ (GenIdeal R A₀ gens) n (R.mul c x) := by
  cases n with
  | zero => exact A₀.mul_mem hc hx
  | succ n => exact idealProd_smul_left R A₀ (fun c g hc hg => genIdeal_smul R A₀ gens hc hg) hc hx

lemma idealPow_zero (n : Nat) : IdealPow R A₀ (GenIdeal R A₀ gens) n R.zero := by
  cases n with
  | zero => exact A₀.zero_mem
  | succ n => exact IdealProd.zero

lemma idealPow_add (n : Nat) {x y : α}
    (hx : IdealPow R A₀ (GenIdeal R A₀ gens) n x)
    (hy : IdealPow R A₀ (GenIdeal R A₀ gens) n y) :
    IdealPow R A₀ (GenIdeal R A₀ gens) n (R.add x y) := by
  cases n with
  | zero => exact A₀.add_mem hx hy
  | succ n => exact IdealProd.add_mem hx hy

lemma idealPow_neg (n : Nat) {x : α}
    (hx : IdealPow R A₀ (GenIdeal R A₀ gens) n x) :
    IdealPow R A₀ (GenIdeal R A₀ gens) n (R.neg x) := by
  cases n with
  | zero => exact A₀.neg_mem hx
  | succ n => exact IdealProd.neg_mem hx

lemma idealPow_mem_subring (hgens : ∀ g, g ∈ gens → A₀.mem g) (n : Nat) {x : α}
    (hx : IdealPow R A₀ (GenIdeal R A₀ gens) n x) : A₀.mem x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    induction hx with
    | zero => exact A₀.zero_mem
    | mul_mem hg hy => exact A₀.mul_mem (genIdeal_mem_subring R A₀ gens hgens hg) (ih hy)
    | add_mem _ _ ih1 ih2 => exact A₀.add_mem ih1 ih2
    | neg_mem _ ih1 => exact A₀.neg_mem ih1

lemma idealPow_succ_le (hgens : ∀ g, g ∈ gens → A₀.mem g) (n : Nat) {x : α}
    (hx : IdealPow R A₀ (GenIdeal R A₀ gens) (n + 1) x) :
    IdealPow R A₀ (GenIdeal R A₀ gens) n x := by
  induction hx with
  | zero => exact idealPow_zero R A₀ gens n
  | mul_mem hg hy =>
    exact idealPow_smul R A₀ gens n (genIdeal_mem_subring R A₀ gens hgens hg) hy
  | add_mem _ _ ih1 ih2 => exact idealPow_add R A₀ gens n ih1 ih2
  | neg_mem _ ih => exact idealPow_neg R A₀ gens n ih

lemma idealPow_mono (hgens : ∀ g, g ∈ gens → A₀.mem g) {m n : Nat} (hmn : m ≤ n) {x : α}
    (hx : IdealPow R A₀ (GenIdeal R A₀ gens) n x) :
    IdealPow R A₀ (GenIdeal R A₀ gens) m x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih =>
    rw [← Nat.add_assoc] at hx
    exact ih (idealPow_succ_le R A₀ gens hgens (m + k) hx)

lemma ringPow_mem_idealPow {a : α} (ha : GenIdeal R A₀ gens a) (n : Nat) :
    IdealPow R A₀ (GenIdeal R A₀ gens) n (ringPow R a n) := by
  induction n with
  | zero => exact A₀.one_mem
  | succ n ih => exact IdealProd.mul_mem ha ih

def listMul : List α → α
  | [] => R.one
  | x :: xs => R.mul x (listMul xs)

lemma listMul_append (l₁ l₂ : List α) :
    listMul R (l₁ ++ l₂) = R.mul (listMul R l₁) (listMul R l₂) := by
  induction l₁ with
  | nil => simp [listMul, R.one_mul]
  | cons x xs ih => simp [listMul, ih, R.mul_assoc]

lemma listMul_mem_idealPow (L : List α) (hL : ∀ g, g ∈ L → g ∈ gens) :
    IdealPow R A₀ (GenIdeal R A₀ gens) L.length (listMul R L) := by
  induction L with
  | nil => exact A₀.one_mem
  | cons g gs ih =>
    have hg : GenIdeal R A₀ gens g := by
      rw [← R.one_mul g]
      exact GenIdeal.term R.one g A₀.one_mem (hL g (by simp))
    exact IdealProd.mul_mem hg (ih (fun x hx => hL x (by simp [hx])))

inductive AddSubgroupClosure (Q : α → Prop) : α → Prop
  | zero : AddSubgroupClosure Q R.zero
  | of {x : α} : Q x → AddSubgroupClosure Q x
  | add {x y : α} : AddSubgroupClosure Q x → AddSubgroupClosure Q y → AddSubgroupClosure Q (R.add x y)
  | neg {x : α} : AddSubgroupClosure Q x → AddSubgroupClosure Q (R.neg x)

lemma addSubgroupClosure_mul {P₁ P₂ Q : α → Prop}
    (hmul : ∀ x y, P₁ x → P₂ y → Q (R.mul x y))
    {x y : α} (hx : AddSubgroupClosure R P₁ x) (hy : AddSubgroupClosure R P₂ y) :
    AddSubgroupClosure R Q (R.mul x y) := by
  induction hx with
  | zero => rw [zero_mul]; exact AddSubgroupClosure.zero
  | @of x₀ hx₀ =>
    induction hy with
    | zero => rw [mul_zero]; exact AddSubgroupClosure.zero
    | of hy₀ => exact AddSubgroupClosure.of (hmul x₀ _ hx₀ hy₀)
    | add _ _ ih1 ih2 => rw [R.left_distrib]; exact AddSubgroupClosure.add ih1 ih2
    | neg _ ih => rw [mul_neg]; exact AddSubgroupClosure.neg ih
  | add _ _ ih1 ih2 => rw [right_distrib]; exact AddSubgroupClosure.add ih1 ih2
  | neg _ ih => rw [neg_mul]; exact AddSubgroupClosure.neg ih

lemma addSubgroupClosure_smul_left {Q : α → Prop} (c : α) (P : α → Prop)
    (hmul : ∀ x, Q x → P (R.mul c x)) {x : α} (hx : AddSubgroupClosure R Q x) :
    AddSubgroupClosure R P (R.mul c x) := by
  induction hx with
  | zero => rw [mul_zero]; exact AddSubgroupClosure.zero
  | of hq => exact AddSubgroupClosure.of (hmul _ hq)
  | add _ _ ih1 ih2 => rw [R.left_distrib]; exact AddSubgroupClosure.add ih1 ih2
  | neg _ ih => rw [mul_neg]; exact AddSubgroupClosure.neg ih

def GenMonTerm (n : Nat) (x : α) : Prop :=
  ∃ (L : List α) (a : α), L.length = n ∧ (∀ g, g ∈ L → g ∈ gens) ∧ A₀.mem a ∧
    x = R.mul (listMul R L) a

lemma genIdeal_subset_addClosure {x : α} (hx : GenIdeal R A₀ gens x) :
    AddSubgroupClosure R (fun z => ∃ a g, A₀.mem a ∧ g ∈ gens ∧ z = R.mul a g) x := by
  induction hx with
  | zero => exact AddSubgroupClosure.zero
  | term a g ha hg => exact AddSubgroupClosure.of ⟨a, g, ha, hg, rfl⟩
  | add _ _ ih1 ih2 => exact AddSubgroupClosure.add ih1 ih2
  | neg _ ih => exact AddSubgroupClosure.neg ih

lemma idealPow_subset_genMonTerm (n : Nat) {x : α}
    (hx : IdealPow R A₀ (GenIdeal R A₀ gens) n x) :
    AddSubgroupClosure R (GenMonTerm R A₀ gens n) x := by
  induction n generalizing x with
  | zero =>
    exact AddSubgroupClosure.of ⟨[], x, rfl, fun _ h => by simp at h, hx, by simp [listMul, R.one_mul]⟩
  | succ n ih =>
    induction hx with
    | zero => exact AddSubgroupClosure.zero
    | @mul_mem g y hg hy =>
      have hg' := genIdeal_subset_addClosure R A₀ gens hg
      have hy' := ih hy
      apply addSubgroupClosure_mul R _ hg' hy'
      rintro x₀ y₀ ⟨a, g₀, ha, hg₀, rfl⟩ ⟨L, b, hlen, hL, hb, rfl⟩
      refine ⟨g₀ :: L, R.mul a b, by simp [hlen], ?_, A₀.mul_mem ha hb, ?_⟩
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hg₀
        · exact hL z hz
      · simp only [listMul]
        rw [R.mul_assoc a g₀, R.mul_comm a (R.mul g₀ _)]
        simp only [R.mul_assoc]
        congr 1; congr 1
        exact R.mul_comm b a
    | add_mem _ _ ih1 ih2 => exact AddSubgroupClosure.add ih1 ih2
    | neg_mem _ ih1 => exact AddSubgroupClosure.neg ih1

lemma idealProd_assoc_left {I P Q : α → Prop} {x : α}
    (hx : IdealProd R I (IdealProd R P Q) x) :
    IdealProd R (IdealProd R I P) Q x := by
  induction hx with
  | zero => exact IdealProd.zero
  | @mul_mem g y hg hy =>
    induction hy with
    | zero => rw [mul_zero]; exact IdealProd.zero
    | mul_mem hp hq =>
      rw [← R.mul_assoc]
      exact IdealProd.mul_mem (IdealProd.mul_mem hg hp) hq
    | add_mem _ _ ih1 ih2 => rw [R.left_distrib]; exact IdealProd.add_mem ih1 ih2
    | neg_mem _ ih => rw [mul_neg]; exact IdealProd.neg_mem ih
  | add_mem _ _ ih1 ih2 => exact IdealProd.add_mem ih1 ih2
  | neg_mem _ ih => exact IdealProd.neg_mem ih

lemma idealPow_add_subset (m n : Nat) {x : α}
    (hx : IdealPow R A₀ (GenIdeal R A₀ gens) (m + n) x) :
    IdealProd R (IdealPow R A₀ (GenIdeal R A₀ gens) m)
      (IdealPow R A₀ (GenIdeal R A₀ gens) n) x := by
  induction m generalizing x with
  | zero =>
    rw [Nat.zero_add] at hx
    rw [← R.one_mul x]
    exact IdealProd.mul_mem A₀.one_mem hx
  | succ m ih =>
    rw [Nat.succ_add] at hx
    have hx' : IdealProd R (GenIdeal R A₀ gens)
        (IdealProd R (IdealPow R A₀ (GenIdeal R A₀ gens) m)
          (IdealPow R A₀ (GenIdeal R A₀ gens) n)) x := by
      induction hx with
      | zero => exact IdealProd.zero
      | mul_mem hg hy => exact IdealProd.mul_mem hg (ih hy)
      | add_mem _ _ ih1 ih2 => exact IdealProd.add_mem ih1 ih2
      | neg_mem _ ih1 => exact IdealProd.neg_mem ih1
    exact idealProd_assoc_left R hx'

end IdealHelpers

/-! ## Section 2: ValMonoidOn and ValuationOn Helpers -/

section ValHelpers

variable {Γ : Type} (M : ValMonoidOn Γ)

lemma mon_mul_zero (a : Γ) : M.mul a M.zero = M.zero := by
  rw [M.mul_comm, M.zero_mul]

lemma mon_mul_one (a : Γ) : M.mul a M.one = a := by
  rw [M.mul_comm, M.one_mul]

lemma mon_lt_of_le_of_lt {a b c : Γ} (h1 : M.le a b) (h2 : M.lt b c) : M.lt a c := by
  rw [M.lt_iff] at h2 ⊢
  refine ⟨M.le_trans h1 h2.1, ?_⟩
  intro h
  subst h
  exact h2.2 (M.le_antisymm h2.1 h1)

lemma mon_lt_of_lt_of_le {a b c : Γ} (h1 : M.lt a b) (h2 : M.le b c) : M.lt a c := by
  rw [M.lt_iff] at h1 ⊢
  refine ⟨M.le_trans h1.1 h2, ?_⟩
  intro h
  subst h
  exact h1.2 (M.le_antisymm h1.1 h2)

lemma mon_lt_trans {a b c : Γ} (h1 : M.lt a b) (h2 : M.lt b c) : M.lt a c :=
  mon_lt_of_lt_of_le M h1 (M.lt_iff b c |>.mp h2).1

lemma mon_not_lt_of_le {a b : Γ} (h : M.le a b) : ¬ M.lt b a := by
  intro hlt
  rw [M.lt_iff] at hlt
  exact hlt.2 (M.le_antisymm hlt.1 h)

lemma mon_le_of_not_lt {a b : Γ} (h : ¬ M.lt b a) : M.le a b := by
  rcases M.le_total a b with hab | hba
  · exact hab
  · by_cases heq : b = a
    · subst heq; exact M.le_refl _
    · exact absurd ((M.lt_iff b a).mpr ⟨hba, heq⟩) h

lemma mon_lt_of_not_le {a b : Γ} (h : ¬ M.le a b) : M.lt b a := by
  rcases M.le_total b a with hba | hab
  · rw [M.lt_iff]
    exact ⟨hba, fun heq => h (heq ▸ M.le_refl a)⟩
  · exact absurd hab h

lemma mon_mul_le_mul {a b c d : Γ} (h1 : M.le a b) (h2 : M.le c d) :
    M.le (M.mul a c) (M.mul b d) := by
  apply M.le_trans (M.mul_le_mul_left a h2)
  rw [M.mul_comm a d, M.mul_comm b d]
  exact M.mul_le_mul_left d h1

lemma mon_pos_of_mul_pos {a b : Γ} (h : M.lt M.zero (M.mul a b)) : M.lt M.zero a := by
  rw [M.lt_iff]
  refine ⟨M.zero_le a, ?_⟩
  intro ha
  rw [← ha, M.zero_mul] at h
  exact (M.lt_iff M.zero M.zero).mp h |>.2 rfl

lemma mon_le_of_mul_le_mul_right {a b c : Γ} (hc : M.lt M.zero c)
    (h : M.le (M.mul a c) (M.mul b c)) : M.le a b := by
  apply mon_le_of_not_lt M
  intro hba
  have hlt := M.mul_lt_mul_of_pos_left hc hba
  rw [M.mul_comm c b, M.mul_comm c a] at hlt
  exact mon_not_lt_of_le M h hlt

lemma mon_eq_one_of_mul_self_eq_one {u : Γ} (h : M.mul u u = M.one) : u = M.one := by
  rcases M.le_total u M.one with hle | hge
  · by_cases heq : u = M.one
    · exact heq
    · have hlt : M.lt u M.one := (M.lt_iff u M.one).mpr ⟨hle, heq⟩
      have hpos : M.lt M.zero u := by
        apply mon_pos_of_mul_pos M (b := u)
        rw [h]; exact M.zero_lt_one
      have h1 := M.mul_lt_mul_of_pos_left hpos hlt
      rw [mon_mul_one, h] at h1
      exact absurd (mon_lt_trans M h1 hlt) (fun hself => (M.lt_iff M.one M.one).mp hself |>.2 rfl)
  · by_cases heq : M.one = u
    · exact heq.symm
    · have hlt : M.lt M.one u := (M.lt_iff M.one u).mpr ⟨hge, heq⟩
      have h1 := M.mul_lt_mul_of_pos_left M.zero_lt_one hlt
      simp only [M.one_mul] at h1
      have hpos : M.lt M.zero u := mon_lt_trans M M.zero_lt_one h1
      have h2 := M.mul_lt_mul_of_pos_left hpos hlt
      rw [mon_mul_one, h] at h2
      exact absurd (mon_lt_trans M h1 h2) (fun hself => (M.lt_iff M.one M.one).mp hself |>.2 rfl)

lemma val_neg {α : Type} {R : CommRingOn α} (v : ValuationOn R M) (a : α) :
    v.val (R.neg a) = v.val a := by
  have h1 : R.mul (R.neg R.one) (R.neg R.one) = R.one := by
    rw [neg_mul, mul_neg, neg_neg, R.one_mul]
  have h2 : M.mul (v.val (R.neg R.one)) (v.val (R.neg R.one)) = M.one := by
    rw [← v.map_mul, h1, v.map_one]
  have hu := mon_eq_one_of_mul_self_eq_one M h2
  have h3 : R.neg a = R.mul (R.neg R.one) a := by
    rw [neg_mul, R.one_mul]
  rw [h3, v.map_mul, hu, M.one_mul]

lemma val_add_lt {α : Type} {R : CommRingOn α} (v : ValuationOn R M) {a b γ : α → Γ} :
    True := trivial

lemma val_add_lt_of_lt {α : Type} {R : CommRingOn α} (v : ValuationOn R M) {a b : α} {γ : Γ}
    (ha : M.lt (v.val a) γ) (hb : M.lt (v.val b) γ) : M.lt (v.val (R.add a b)) γ := by
  rcases v.map_add_le a b with h | h
  · exact mon_lt_of_le_of_lt M h ha
  · exact mon_lt_of_le_of_lt M h hb

lemma monPow_add (γ : Γ) (m n : Nat) :
    monPow M γ (m + n) = M.mul (monPow M γ m) (monPow M γ n) := by
  induction m with
  | zero => simp [monPow, M.one_mul]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [monPow]
    rw [ih, M.mul_assoc]

lemma monPow_le_one {γ : Γ} (hγ : M.le γ M.one) (n : Nat) : M.le (monPow M γ n) M.one := by
  induction n with
  | zero => exact M.le_refl M.one
  | succ n ih =>
    simpa [monPow, M.one_mul] using mon_mul_le_mul M hγ ih

lemma monPow_anti {γ : Γ} (hγ : M.le γ M.one) {m n : Nat} (hmn : m ≤ n) :
    M.le (monPow M γ n) (monPow M γ m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [monPow_add]
  simpa [mon_mul_one] using mon_mul_le_mul M (M.le_refl (monPow M γ m)) (monPow_le_one M hγ k)

end ValHelpers

/-! ## Section 3: Pillar 1 (Huber Ring Foundations and Continuity Criterion) -/

section Pillar1

lemma continuousVal_iff_atZero {α Γ : Type} {R : CommRingOn α} (T : TopologicalRingOn R)
    {M : ValMonoidOn Γ} (v : ValuationOn R M) :
    IsContinuousVal T v ↔ IsContinuousAtZero T v := by
  constructor
  · intro h γ hγ
    have h0 := h R.zero γ hγ
    apply T.nbhd_upward _ _ h0
    intro x hx
    rw [R.zero_add, v.map_zero] at hx
    exact hx.mpr hγ
  · intro h a γ hγ
    apply T.nbhd_upward _ _ (h γ hγ)
    intro x hx
    constructor
    · intro hax
      have ha : a = R.add (R.add a x) (R.neg x) := by
        rw [R.add_assoc, R.add_neg_cancel, add_zero]
      rw [ha]
      apply val_add_lt_of_lt M v hax
      rw [val_neg M v x]
      exact hx
    · intro ha
      exact val_add_lt_of_lt M v ha hx

lemma pigeonhole_list {α : Type} [DecidableEq α] (k L : List α) (m : Nat)
    (hsub : ∀ x, x ∈ L → x ∈ k) (hcnt : ∀ g, g ∈ k → L.count g ≤ m) :
    L.length ≤ k.length * m := by
  induction k generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons x _ => exact absurd (hsub x (by simp)) (by simp)
  | cons g gs ih =>
    have hsplit : L.length = (L.filter (· == g)).length + (L.filter (· != g)).length := by
      clear hsub hcnt
      induction L with
      | nil => simp
      | cons x xs ihx =>
        by_cases hxg : (x == g) = true
        · have hxg' : (x != g) = false := by simp [bne, hxg]
          simp only [List.filter_cons, hxg, hxg', ↓reduceIte, Bool.false_eq_true, List.length_cons]
          rw [ihx]; omega
        · have hxf : (x == g) = false := Bool.eq_false_iff.mpr hxg
          have hxg' : (x != g) = true := by simp [bne, hxf]
          simp only [List.filter_cons, hxf, hxg', ↓reduceIte, Bool.false_eq_true, List.length_cons]
          rw [ihx]; omega
    have hc1 : (L.filter (· == g)).length ≤ m := by
      rw [← List.count_eq_length_filter]
      exact hcnt g (by simp)
    have hc2 : (L.filter (· != g)).length ≤ gs.length * m := by
      apply ih
      · intro x hx
        rw [List.mem_filter] at hx
        have hx' := hsub x hx.1
        simp only [List.mem_cons] at hx'
        rcases hx' with rfl | hgs
        · simp at hx
        · exact hgs
      · intro g' hg'
        have hle : (L.filter (· != g)).count g' ≤ L.count g' := by
          rw [List.count_eq_length_filter, List.count_eq_length_filter]
          exact List.Sublist.length_le (List.filter_sublist.filter _)
        exact le_trans hle (hcnt g' (by simp [hg']))
    calc
      L.length = (L.filter (· == g)).length + (L.filter (· != g)).length := hsplit
      _ ≤ m + gs.length * m := Nat.add_le_add hc1 hc2
      _ = (gs.length + 1) * m := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

lemma val_listMul_le_monPow_clean {α Γ : Type} [DecidableEq α] {R : CommRingOn α} {M : ValMonoidOn Γ}
    (v : ValuationOn R M) (L : List α) (g : α) (hbound : ∀ x, x ∈ L → M.le (v.val x) M.one) :
    M.le (v.val (listMul R L)) (monPow M (v.val g) (L.count g)) := by
  induction L with
  | nil =>
    simp [listMul, monPow, v.map_one, M.le_refl]
  | cons x xs ih =>
    have ih' := ih (fun y hy => hbound y (by simp [hy]))
    simp only [listMul, v.map_mul]
    by_cases hxg : x = g
    · subst hxg
      rw [List.count_cons_self]
      simp only [monPow]
      exact mon_mul_le_mul M (M.le_refl _) ih'
    · rw [List.count_cons_of_ne hxg]
      have hx1 : M.le (v.val x) M.one := hbound x (by simp)
      have h1 := mon_mul_le_mul M hx1 ih'
      rw [M.one_mul] at h1
      exact h1

theorem pillar1 :
    ∀ {α : Type} (R : CommRingOn α) (T : TopologicalRingOn R)
      (H : HuberRingOn R T),
    (∀ a, H.A₀.mem a → IsPowerBounded T a) ∧
    (∀ a, GenIdeal R H.A₀ H.gens a → IsTopNilpotent T a) ∧
    (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
      IsContinuousVal T v ↔ IsContinuousAtZero T v) ∧
    (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
      (∀ a, H.A₀.mem a → M.le (v.val a) M.one) →
      (∀ g, g ∈ H.gens → ∀ γ, M.lt M.zero γ →
        ∃ N : Nat, M.lt (monPow M (v.val g) N) γ) →
      IsContinuousVal T v) := by
  intro α R T H
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha U hU
    obtain ⟨n, hn⟩ := (H.basis_iff U).mp hU
    refine ⟨IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) n, ?_, ?_⟩
    · exact (H.basis_iff _).mpr ⟨n, fun _ h => h⟩
    · rintro x b hx ⟨k, rfl⟩
      apply hn
      rw [R.mul_comm]
      exact idealPow_smul R H.A₀ H.gens n (ringPow_mem R H.A₀ ha (k + 1)) hx
  · intro a ha U hU
    obtain ⟨N, hN⟩ := (H.basis_iff U).mp hU
    refine ⟨N, fun n hn => hN _ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm N k, ringPow_add]
    have haA : H.A₀.mem a := genIdeal_mem_subring R H.A₀ H.gens H.gens_mem ha
    exact idealPow_smul R H.A₀ H.gens N (ringPow_mem R H.A₀ haA k) (ringPow_mem_idealPow R H.A₀ H.gens ha N)
  · intro Γ M v
    exact continuousVal_iff_atZero T v
  · intro Γ M v hA₀ hnilp
    rw [continuousVal_iff_atZero T v]
    intro γ hγ
    classical
    let N : α → Nat := fun g =>
      if hg : g ∈ H.gens then Classical.choose (hnilp g hg γ hγ) else 0
    let Mmax : Nat := H.gens.foldl (fun acc g => max acc (N g)) 0
    have hN_spec : ∀ g, g ∈ H.gens → M.lt (monPow M (v.val g) (N g)) γ := by
      intro g hg
      simp only [N, dif_pos hg]
      exact Classical.choose_spec (hnilp g hg γ hγ)
    have hMmax : ∀ g, g ∈ H.gens → N g ≤ Mmax := by
      have aux : ∀ (l : List α) (init : Nat) (g : α),
          g ∈ l → N g ≤ l.foldl (fun acc x => max acc (N x)) init := by
        intro l
        induction l with
        | nil => intro init g hg; simp at hg
        | cons x xs ih =>
          intro init g hg
          simp only [List.foldl_cons]
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hxs
          · have hmono : ∀ (ys : List α) (a : Nat), a ≤ ys.foldl (fun acc y => max acc (N y)) a := by
              intro ys
              induction ys with
              | nil => intro a; exact le_rfl
              | cons y ys ihy =>
                intro a
                simp only [List.foldl_cons]
                exact le_trans (le_max_left a (N y)) (ihy _)
            exact le_trans (le_max_right init (N g)) (hmono xs _)
          · exact ih _ g hxs
      exact fun g hg => aux H.gens 0 g hg
    by_cases hnil : H.gens = []
    · apply (H.basis_iff _).mpr
      refine ⟨1, fun x hx => ?_⟩
      have hcl := idealPow_subset_genMonTerm R H.A₀ H.gens 1 hx
      clear hx
      induction hcl with
      | zero => rw [v.map_zero]; exact hγ
      | of h =>
        rcases h with ⟨L, _, hlen, hL, _⟩
        cases L with
        | nil => simp at hlen
        | cons g _ => have := hL g (by simp); simp [hnil] at this
      | add _ _ ih1 ih2 => exact val_add_lt_of_lt M v ih1 ih2
      | neg _ ih => rw [val_neg M v]; exact ih
    · by_cases hM0 : Mmax = 0
      · obtain ⟨g0, hg0⟩ := List.exists_mem_of_ne_nil H.gens hnil
        have hN0 : N g0 = 0 := Nat.eq_zero_of_le_zero (hM0 ▸ hMmax g0 hg0)
        have h1lt : M.lt M.one γ := by
          have := hN_spec g0 hg0
          rwa [hN0, monPow] at this
        apply (H.basis_iff _).mpr
        refine ⟨0, fun x hx => mon_lt_of_le_of_lt M (hA₀ x hx) h1lt⟩
      · have hMpos : 1 ≤ Mmax := Nat.pos_of_ne_zero hM0
        apply (H.basis_iff _).mpr
        refine ⟨H.gens.length * Mmax, fun x hx => ?_⟩
        have hcl := idealPow_subset_genMonTerm R H.A₀ H.gens (H.gens.length * Mmax) hx
        clear hx
        induction hcl with
        | zero => rw [v.map_zero]; exact hγ
        | of h =>
          rcases h with ⟨L, a, hlen, hL, ha, rfl⟩
          have hex : ∃ g, g ∈ H.gens ∧ Mmax ≤ L.count g := by
            by_contra hno
            push Not at hno
            have hcnt : ∀ g, g ∈ H.gens → L.count g ≤ Mmax - 1 := fun g hg =>
              Nat.le_pred_of_lt (hno g hg)
            have hle := pigeonhole_list H.gens L (Mmax - 1) hL hcnt
            rw [hlen] at hle
            have hglen : 1 ≤ H.gens.length := List.length_pos_of_ne_nil hnil
            have hlt : H.gens.length * (Mmax - 1) < H.gens.length * Mmax :=
              Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hMpos Nat.one_pos) hglen
            omega
          obtain ⟨g, hg, hcnt⟩ := hex
          have hvg1 : M.le (v.val g) M.one := hA₀ g (H.gens_mem g hg)
          have hL1 : ∀ y, y ∈ L → M.le (v.val y) M.one := fun y hy =>
            hA₀ y (H.gens_mem y (hL y hy))
          have h1 := val_listMul_le_monPow_clean v L g hL1
          have h2 := monPow_anti M hvg1 (le_trans (hMmax g hg) hcnt)
          have h3 := mon_lt_of_le_of_lt M (M.le_trans h1 h2) (hN_spec g hg)
          rw [v.map_mul]
          have h4 := mon_mul_le_mul M (M.le_refl (v.val (listMul R L))) (hA₀ a ha)
          rw [mon_mul_one] at h4
          exact mon_lt_of_le_of_lt M h4 h3
        | add _ _ ih1 ih2 => exact val_add_lt_of_lt M v ih1 ih2
        | neg _ ih => rw [val_neg M v]; exact ih

end Pillar1

/-! ## Section 4: Pillar 2 (Non-Finitely Generated Augmentation Ideal in InfPoly) -/

section Pillar2

lemma isSorted_iff_pairwise (l : List Nat) : isSorted l = true ↔ l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [isSorted]
  | cons a t ih =>
    cases t with
    | nil => simp [isSorted]
    | cons b t' =>
      simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq]
      rw [List.pairwise_cons]
      constructor
      · rintro ⟨hab, ht⟩
        have hp := ih.mp ht
        refine ⟨fun x hx => ?_, hp⟩
        rcases List.mem_cons.mp hx with rfl | ht'
        · exact hab
        · exact le_trans hab (List.rel_of_pairwise_cons hp ht')
      · rintro ⟨hall, hp⟩
        exact ⟨hall b List.mem_cons_self, ih.mpr hp⟩

def oneMon : Monomial := ⟨[], rfl⟩

def mulMon (m₁ m₂ : Monomial) : Monomial :=
  ⟨List.mergeSort (m₁.1 ++ m₂.1) (fun a b => decide (a ≤ b)),
    (isSorted_iff_pairwise _).mpr (List.pairwise_mergeSort' (· ≤ ·) _)⟩

lemma mulMon_perm (m₁ m₂ : Monomial) : List.Perm (mulMon m₁ m₂).1 (m₁.1 ++ m₂.1) :=
  List.mergeSort_perm _ _

lemma mulMon_comm (m₁ m₂ : Monomial) : mulMon m₁ m₂ = mulMon m₂ m₁ := by
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise' ((isSorted_iff_pairwise _).mp (mulMon m₁ m₂).2)
    ((isSorted_iff_pairwise _).mp (mulMon m₂ m₁).2)
  exact (mulMon_perm m₁ m₂).trans ((List.perm_append_comm).trans (mulMon_perm m₂ m₁).symm)

lemma mulMon_assoc (m₁ m₂ m₃ : Monomial) :
    mulMon (mulMon m₁ m₂) m₃ = mulMon m₁ (mulMon m₂ m₃) := by
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise' ((isSorted_iff_pairwise _).mp (mulMon (mulMon m₁ m₂) m₃).2)
    ((isSorted_iff_pairwise _).mp (mulMon m₁ (mulMon m₂ m₃)).2)
  have p1 : List.Perm (mulMon (mulMon m₁ m₂) m₃).1 ((m₁.1 ++ m₂.1) ++ m₃.1) :=
    (mulMon_perm _ _).trans (List.Perm.append_right m₃.1 (mulMon_perm m₁ m₂))
  have p2 : List.Perm (mulMon m₁ (mulMon m₂ m₃)).1 (m₁.1 ++ (m₂.1 ++ m₃.1)) :=
    (mulMon_perm _ _).trans (List.Perm.append_left m₁.1 (mulMon_perm m₂ m₃))
  exact p1.trans (by rw [List.append_assoc]; exact p2.symm)

lemma oneMon_mul (m : Monomial) : mulMon oneMon m = m := by
  apply Subtype.ext
  apply List.Perm.eq_of_pairwise' ((isSorted_iff_pairwise _).mp (mulMon oneMon m).2)
    ((isSorted_iff_pairwise _).mp m.2)
  simpa [oneMon] using mulMon_perm oneMon m

lemma mulMon_length (m₁ m₂ : Monomial) : (mulMon m₁ m₂).1.length = m₁.1.length + m₂.1.length := by
  simpa [List.length_append] using (mulMon_perm m₁ m₂).length_eq

lemma mulMon_count (m₁ m₂ : Monomial) (k : Nat) :
    (mulMon m₁ m₂).1.count k = m₁.1.count k + m₂.1.count k := by
  simpa [List.count_append] using (mulMon_perm m₁ m₂).count_eq k

lemma rawCoeff_eq_sum (p : List (Monomial × Int)) (m : Monomial) :
    rawCoeff p m = (p.map (fun x => if x.1 == m then x.2 else 0)).sum := by
  induction p with
  | nil => simp [rawCoeff]
  | cons x xs ih =>
    simp only [rawCoeff, List.foldr_cons, List.map_cons, List.sum_cons] at ih ⊢
    by_cases h : x.1 == m
    · simp only [h, ↓reduceIte]; rw [ih]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Int.zero_add]; exact ih

lemma rawCoeff_append (p q : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (p ++ q) m = rawCoeff p m + rawCoeff q m := by
  simp only [rawCoeff_eq_sum, List.map_append, List.sum_append]

lemma rawCoeff_neg (p : List (Monomial × Int)) (m : Monomial) :
    rawCoeff (p.map (fun x => (x.1, -x.2))) m = - rawCoeff p m := by
  induction p with
  | nil => simp [rawCoeff]
  | cons x xs ih =>
    simp only [rawCoeff, List.map_cons, List.foldr_cons] at ih ⊢
    by_cases h : x.1 == m
    · simp only [h, ↓reduceIte]; rw [ih]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact ih

lemma sum_map_ite_nodup (S : List Monomial) (hS : S.Nodup) (g : Monomial → Int)
    (a₀ : Monomial) (ha₀ : a₀ ∈ S) :
    (S.map (fun a => g a * (if a == a₀ then (1 : Int) else 0))).sum = g a₀ := by
  induction S with
  | nil => simp at ha₀
  | cons s ss ih =>
    simp only [List.nodup_cons, List.mem_cons] at hS ha₀
    simp only [List.map_cons, List.sum_cons]
    rcases ha₀ with heq | hss
    · subst heq
      have h0 : (ss.map (fun a => g a * (if a == a₀ then (1 : Int) else 0))).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        rw [List.mem_map] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        have hne : a ≠ a₀ := fun h => hS.1 (h ▸ ha)
        rw [beq_false_of_ne hne]
        simp
      rw [beq_self_eq_true]
      simp only [↓reduceIte, Int.mul_one, h0, Int.add_zero]
    · have hne : s ≠ a₀ := fun heq => hS.1 (heq ▸ hss)
      rw [beq_false_of_ne hne]
      simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.zero_add]
      exact ih hS.2 hss

lemma sum_pair_eq_sum_supp (p : List (Monomial × Int)) (S : List Monomial) (hS : S.Nodup)
    (hsub : ∀ x, x ∈ p → x.1 ∈ S) (g : Monomial → Int) :
    (p.map (fun x => g x.1 * x.2)).sum = (S.map (fun a => g a * rawCoeff p a)).sum := by
  induction p with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨a, _, rfl⟩ := hy
    simp [rawCoeff]
  | cons x xs ih =>
    have hxS : x.1 ∈ S := hsub x (by simp)
    have ih' := ih (fun y hy => hsub y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, ih']
    have hcoeff : ∀ a : Monomial, rawCoeff (x :: xs) a =
        (if a == x.1 then (1 : Int) else 0) * x.2 + rawCoeff xs a := by
      intro a
      simp only [rawCoeff, List.foldr_cons]
      by_cases ha : x.1 = a
      · subst ha; simp
      · have h1 : (x.1 == a) = false := beq_false_of_ne ha
        have h2 : (a == x.1) = false := beq_false_of_ne (Ne.symm ha)
        simp [h1, h2]
    have hrhs : (S.map (fun a => g a * rawCoeff (x :: xs) a)).sum =
        (S.map (fun a => g a * (if a == x.1 then (1 : Int) else 0) * x.2 + g a * rawCoeff xs a)).sum := by
      congr 1
      apply List.map_congr_left
      intro a _
      rw [hcoeff a, Int.mul_add, Int.mul_assoc]
    rw [hrhs]
    have hsplit : ∀ (l : List Monomial) (f₁ f₂ : Monomial → Int),
        (l.map (fun a => f₁ a + f₂ a)).sum = (l.map f₁).sum + (l.map f₂).sum := by
      intro l f₁ f₂
      induction l with
      | nil => simp
      | cons a as iha => simp [iha]; omega
    rw [hsplit]
    have hmulc : ∀ (l : List Monomial) (f : Monomial → Int) (c : Int),
        (l.map (fun a => f a * c)).sum = (l.map f).sum * c := by
      intro l f c
      induction l with
      | nil => simp
      | cons a as iha => simp [iha, Int.add_mul]
    have hfirst : (S.map (fun a => g a * (if a == x.1 then (1 : Int) else 0) * x.2)).sum =
        g x.1 * x.2 := by
      rw [hmulc S (fun a => g a * (if a == x.1 then (1 : Int) else 0)) x.2]
      rw [sum_map_ite_nodup S hS g x.1 hxS]
    rw [hfirst]

def rawMul (p q : List (Monomial × Int)) : List (Monomial × Int) :=
  p.flatMap (fun x => q.map (fun y => (mulMon x.1 y.1, x.2 * y.2)))

lemma rawCoeff_rawMul (p q : List (Monomial × Int)) (m : Monomial)
    (Sp Sq : List Monomial) (hSp : Sp.Nodup) (hSq : Sq.Nodup)
    (hp : ∀ x, x ∈ p → x.1 ∈ Sp) (hq : ∀ y, y ∈ q → y.1 ∈ Sq) :
    rawCoeff (rawMul p q) m =
      (Sp.map (fun a => (Sq.map (fun b =>
        (if mulMon a b == m then (1 : Int) else 0) * rawCoeff q b)).sum * rawCoeff p a)).sum := by
  rw [rawCoeff_eq_sum]
  have hsingle : ∀ (x : Monomial × Int) (l : List (Monomial × Int)),
      (l.map (fun y => if (mulMon x.1 y.1) == m then x.2 * y.2 else 0)).sum =
      (l.map (fun y => (if mulMon x.1 y.1 == m then (1 : Int) else 0) * y.2)).sum * x.2 := by
    intro x l
    induction l with
    | nil => simp
    | cons y ys ihl =>
      simp only [List.map_cons, List.sum_cons] at ihl ⊢
      rw [ihl]
      by_cases h : mulMon x.1 y.1 == m
      · simp [h]; ring
      · simp [h]
  have hflat : ∀ l : List (Monomial × Int),
      ((rawMul l q).map (fun z => if z.1 == m then z.2 else 0)).sum =
      (l.map (fun x => (q.map (fun y => (if mulMon x.1 y.1 == m then (1 : Int) else 0) * y.2)).sum * x.2)).sum := by
    intro l
    induction l with
    | nil => simp [rawMul]
    | cons x xs ihl =>
      have hcons : rawMul (x :: xs) q = q.map (fun y => (mulMon x.1 y.1, x.2 * y.2)) ++ rawMul xs q := rfl
      rw [hcons, List.map_append, List.sum_append, ihl, List.map_cons, List.sum_cons]
      congr 1
      simpa only [List.map_map, Function.comp_def] using hsingle x q
  rw [hflat p, sum_pair_eq_sum_supp p Sp hSp hp (fun a =>
    (q.map (fun y => (if mulMon a y.1 == m then (1 : Int) else 0) * y.2)).sum)]
  congr 1
  apply List.map_congr_left
  intro a _
  apply congrArg (· * rawCoeff p a)
  exact sum_pair_eq_sum_supp q Sq hSq hq (fun b => if mulMon a b == m then (1 : Int) else 0)

lemma sum_map_swap {α₁ α₂ : Type} (l₁ : List α₁) (l₂ : List α₂) (f : α₁ → α₂ → Int) :
    (l₁.map (fun a => (l₂.map (fun b => f a b)).sum)).sum =
    (l₂.map (fun b => (l₁.map (fun a => f a b)).sum)).sum := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    symm
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨_, _, rfl⟩ := hy
    rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction l₂ with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons] at ihb ⊢
      omega

lemma rawCoeff_rawMul_symm (p q : List (Monomial × Int)) (m : Monomial)
    (Sp Sq : List Monomial) (hSp : Sp.Nodup) (hSq : Sq.Nodup)
    (hp : ∀ x, x ∈ p → x.1 ∈ Sp) (hq : ∀ y, y ∈ q → y.1 ∈ Sq) :
    rawCoeff (rawMul p q) m =
      (Sp.map (fun a => (Sq.map (fun b =>
        if mulMon a b == m then rawCoeff p a * rawCoeff q b else 0)).sum)).sum := by
  have hmul_sum : ∀ (l : List Monomial) (a : Monomial),
      (l.map (fun b => (if mulMon a b == m then (1 : Int) else 0) * rawCoeff q b)).sum * rawCoeff p a =
      (l.map (fun b => if mulMon a b == m then rawCoeff p a * rawCoeff q b else 0)).sum := by
    intro l a
    induction l with
    | nil => simp
    | cons b bs ihl =>
      simp only [List.map_cons, List.sum_cons] at ihl ⊢
      rw [Int.add_mul, ihl]
      by_cases h : mulMon a b == m
      · simp [h, Int.mul_comm]
      · simp [h]
  rw [rawCoeff_rawMul p q m Sp Sq hSp hSq hp hq]
  congr 1
  apply List.map_congr_left
  intro a _
  exact hmul_sum Sq a

lemma infPolyRel_rawMul {p₁ p₂ q₁ q₂ : List (Monomial × Int)}
    (hp : infPolyRel p₁ p₂) (hq : infPolyRel q₁ q₂) :
    infPolyRel (rawMul p₁ q₁) (rawMul p₂ q₂) := by
  intro m
  let Sp := (p₁.map Prod.fst ++ p₂.map Prod.fst).dedup
  let Sq := (q₁.map Prod.fst ++ q₂.map Prod.fst).dedup
  have hSp : Sp.Nodup := List.nodup_dedup _
  have hSq : Sq.Nodup := List.nodup_dedup _
  have hp1 : ∀ x, x ∈ p₁ → x.1 ∈ Sp := fun x hx =>
    List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have hp2 : ∀ x, x ∈ p₂ → x.1 ∈ Sp := fun x hx =>
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have hq1 : ∀ y, y ∈ q₁ → y.1 ∈ Sq := fun y hy =>
    List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
  have hq2 : ∀ y, y ∈ q₂ → y.1 ∈ Sq := fun y hy =>
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
  rw [rawCoeff_rawMul_symm p₁ q₁ m Sp Sq hSp hSq hp1 hq1]
  rw [rawCoeff_rawMul_symm p₂ q₂ m Sp Sq hSp hSq hp2 hq2]
  congr 1
  apply List.map_congr_left
  intro a _
  congr 1
  apply List.map_congr_left
  intro b _
  rw [hp a, hq b]

lemma rawMul_comm (p q : List (Monomial × Int)) : infPolyRel (rawMul p q) (rawMul q p) := by
  intro m
  let Sp := (p.map Prod.fst).dedup
  let Sq := (q.map Prod.fst).dedup
  have hp : ∀ x, x ∈ p → x.1 ∈ Sp := fun x hx => List.mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hq : ∀ y, y ∈ q → y.1 ∈ Sq := fun y hy => List.mem_dedup.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
  rw [rawCoeff_rawMul_symm p q m Sp Sq (List.nodup_dedup _) (List.nodup_dedup _) hp hq]
  rw [rawCoeff_rawMul_symm q p m Sq Sp (List.nodup_dedup _) (List.nodup_dedup _) hq hp]
  rw [sum_map_swap]
  congr 1
  apply List.map_congr_left
  intro b _
  congr 1
  apply List.map_congr_left
  intro a _
  rw [mulMon_comm a b, Int.mul_comm]

lemma rawMul_assoc (p q r : List (Monomial × Int)) :
    infPolyRel (rawMul (rawMul p q) r) (rawMul p (rawMul q r)) := by
  intro m
  have hsingle : ∀ (x : Monomial × Int) (l : List (Monomial × Int)),
      rawCoeff (rawMul (l.map (fun y => (mulMon x.1 y.1, x.2 * y.2))) r) m =
      rawCoeff ((rawMul l r).map (fun yz => (mulMon x.1 yz.1, x.2 * yz.2))) m := by
    intro x l
    induction l with
    | nil => simp [rawMul]
    | cons y ys ihl =>
      have ha : rawMul ((y :: ys).map (fun y => (mulMon x.1 y.1, x.2 * y.2))) r =
          r.map (fun z => (mulMon (mulMon x.1 y.1) z.1, (x.2 * y.2) * z.2)) ++
          rawMul (ys.map (fun y => (mulMon x.1 y.1, x.2 * y.2))) r := rfl
      have hb : (rawMul (y :: ys) r).map (fun yz => (mulMon x.1 yz.1, x.2 * yz.2)) =
          (r.map (fun z => (mulMon y.1 z.1, y.2 * z.2))).map (fun yz => (mulMon x.1 yz.1, x.2 * yz.2)) ++
          (rawMul ys r).map (fun yz => (mulMon x.1 yz.1, x.2 * yz.2)) := by
        simp [rawMul, List.map_append]
      rw [ha, hb, rawCoeff_append, rawCoeff_append, ihl]
      congr 1
      apply congrArg (fun l => rawCoeff l m)
      simp only [List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro z _
      rw [mulMon_assoc x.1 y.1 z.1, Int.mul_assoc]
  induction p with
  | nil => simp [rawMul, rawCoeff]
  | cons x xs ih =>
    have h2 : rawMul (rawMul (x :: xs) q) r =
        rawMul (q.map (fun y => (mulMon x.1 y.1, x.2 * y.2))) r ++ rawMul (rawMul xs q) r := by
      simp [rawMul, List.flatMap_append]
    have h3 : rawMul (x :: xs) (rawMul q r) =
        (rawMul q r).map (fun yz => (mulMon x.1 yz.1, x.2 * yz.2)) ++ rawMul xs (rawMul q r) := rfl
    rw [h2, h3, rawCoeff_append, rawCoeff_append, ih, hsingle x q]

lemma rawMul_one_left (p : List (Monomial × Int)) :
    infPolyRel (rawMul [(oneMon, 1)] p) p := by
  intro m
  simp only [rawMul, List.flatMap_cons, List.flatMap_nil, List.append_nil, rawCoeff_eq_sum,
    List.map_map, Function.comp_def, oneMon_mul, Int.one_mul]

lemma rawMul_left_distrib (p q r : List (Monomial × Int)) :
    infPolyRel (rawMul p (q ++ r)) (rawMul p q ++ rawMul p r) := by
  intro m
  rw [rawCoeff_append]
  induction p with
  | nil => simp [rawMul, rawCoeff]
  | cons x xs ih =>
    have h1 : rawMul (x :: xs) (q ++ r) =
        (q.map (fun y => (mulMon x.1 y.1, x.2 * y.2)) ++
         r.map (fun y => (mulMon x.1 y.1, x.2 * y.2))) ++ rawMul xs (q ++ r) := by
      simp [rawMul, List.map_append]
    have h2 : rawMul (x :: xs) q = q.map (fun y => (mulMon x.1 y.1, x.2 * y.2)) ++ rawMul xs q := rfl
    have h3 : rawMul (x :: xs) r = r.map (fun y => (mulMon x.1 y.1, x.2 * y.2)) ++ rawMul xs r := rfl
    rw [h1, h2, h3, rawCoeff_append, rawCoeff_append, rawCoeff_append, rawCoeff_append, ih]
    omega

def infPolyRing : CommRingOn InfPoly where
  zero := Quot.mk infPolyRel []
  one := Quot.mk infPolyRel [(oneMon, 1)]
  add := Quot.lift₂ (r := infPolyRel) (s := infPolyRel) (fun p q => Quot.mk infPolyRel (p ++ q))
    (fun p _ _ h => Quot.sound (fun m => by
      simp only [rawCoeff_append, h m]))
    (fun _ _ q h => Quot.sound (fun m => by
      simp only [rawCoeff_append, h m]))
  mul := Quot.lift₂ (r := infPolyRel) (s := infPolyRel) (fun p q => Quot.mk infPolyRel (rawMul p q))
    (fun _ _ _ h => Quot.sound (infPolyRel_rawMul (fun _ => rfl) h))
    (fun _ _ _ h => Quot.sound (infPolyRel_rawMul h (fun _ => rfl)))
  neg := Quot.lift (r := infPolyRel) (fun p => Quot.mk infPolyRel (p.map (fun x => (x.1, -x.2))))
    (fun _ _ h => Quot.sound (fun m => by
      simp only [rawCoeff_neg, h m]))
  add_assoc := by
    rintro ⟨p⟩ ⟨q⟩ ⟨r⟩
    exact Quot.sound (fun m => by simp only [rawCoeff_append, Int.add_assoc])
  add_comm := by
    rintro ⟨p⟩ ⟨q⟩
    exact Quot.sound (fun m => by simp only [rawCoeff_append, Int.add_comm])
  zero_add := by
    rintro ⟨p⟩
    exact Quot.sound (fun m => by
      simp only [rawCoeff_append]
      change 0 + rawCoeff p m = rawCoeff p m
      omega)
  add_neg_cancel := by
    rintro ⟨p⟩
    exact Quot.sound (fun m => by
      simp only [rawCoeff_append, rawCoeff_neg]
      change rawCoeff p m + -rawCoeff p m = 0
      omega)
  mul_assoc := by
    rintro ⟨p⟩ ⟨q⟩ ⟨r⟩
    exact Quot.sound (rawMul_assoc p q r)
  mul_comm := by
    rintro ⟨p⟩ ⟨q⟩
    exact Quot.sound (rawMul_comm p q)
  one_mul := by
    rintro ⟨p⟩
    exact Quot.sound (rawMul_one_left p)
  left_distrib := by
    rintro ⟨p⟩ ⟨q⟩ ⟨r⟩
    exact Quot.sound (rawMul_left_distrib p q r)

lemma infPolyDegGe_zero (n : Nat) : infPolyDegGe n infPolyRing.zero := by
  intro m hm
  simp [rawCoeff] at hm

lemma infPolyDegGe_add (n : Nat) {p q : InfPoly}
    (hp : infPolyDegGe n p) (hq : infPolyDegGe n q) :
    infPolyDegGe n (infPolyRing.add p q) := by
  rcases p with ⟨p⟩
  rcases q with ⟨q⟩
  intro m hm
  change rawCoeff (p ++ q) m ≠ 0 at hm
  rw [rawCoeff_append] at hm
  by_cases hp0 : rawCoeff p m = 0
  · rw [hp0, Int.zero_add] at hm
    exact hq m hm
  · exact hp m hp0

lemma infPolyDegGe_neg (n : Nat) {p : InfPoly}
    (hp : infPolyDegGe n p) : infPolyDegGe n (infPolyRing.neg p) := by
  rcases p with ⟨p⟩
  intro m hm
  change rawCoeff (p.map (fun x => (x.1, -x.2))) m ≠ 0 at hm
  rw [rawCoeff_neg] at hm
  exact hp m (fun h => hm (by simp [h]))

lemma infPolyDegGe_mul {n₁ n₂ : Nat} {p q : InfPoly}
    (hp : infPolyDegGe n₁ p) (hq : infPolyDegGe n₂ q) :
    infPolyDegGe (n₁ + n₂) (infPolyRing.mul p q) := by
  rcases p with ⟨p⟩
  rcases q with ⟨q⟩
  intro m hm
  change rawCoeff (rawMul p q) m ≠ 0 at hm
  let Sp := (p.map Prod.fst).dedup
  let Sq := (q.map Prod.fst).dedup
  have hpS : ∀ x, x ∈ p → x.1 ∈ Sp := fun x hx => List.mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hqS : ∀ y, y ∈ q → y.1 ∈ Sq := fun y hy => List.mem_dedup.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
  rw [rawCoeff_rawMul_symm p q m Sp Sq (List.nodup_dedup _) (List.nodup_dedup _) hpS hqS] at hm
  have hne : ∃ a ∈ Sp, ∃ b ∈ Sq, (if mulMon a b == m then rawCoeff p a * rawCoeff q b else 0) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hm
    apply List.sum_eq_zero
    intro y hy
    rw [List.mem_map] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    apply List.sum_eq_zero
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨b, hb, rfl⟩ := hz
    exact hnone a ha b hb
  obtain ⟨a, _, b, _, hab⟩ := hne
  by_cases heq : mulMon a b == m
  · simp only [heq, ↓reduceIte] at hab
    have ha0 : rawCoeff p a ≠ 0 := fun h => hab (by simp [h])
    have hb0 : rawCoeff q b ≠ 0 := fun h => hab (by simp [h])
    have hm_eq : mulMon a b = m := Subtype.ext (by simpa using heq)
    rw [← hm_eq, mulMon_length]
    exact Nat.add_le_add (hp a ha0) (hq b hb0)
  · simp [heq] at hab

lemma infPolyDegGe_mono {m n : Nat} (hmn : m ≤ n) {p : InfPoly}
    (hp : infPolyDegGe n p) : infPolyDegGe m p := by
  rcases p with ⟨p⟩
  intro x hx
  exact le_trans hmn (hp x hx)

def infPolyTop : TopologicalRingOn infPolyRing where
  IsNbhdZero U := ∃ n : Nat, ∀ p, infPolyDegGe n p → U p
  nbhd_univ := ⟨0, fun _ _ => trivial⟩
  nbhd_zero := fun _ ⟨n, hn⟩ => hn _ (infPolyDegGe_zero n)
  nbhd_upward := fun _ _ ⟨n, hn⟩ huv => ⟨n, fun p hp => huv p (hn p hp)⟩
  nbhd_inter := fun _ _ ⟨n₁, h1⟩ ⟨n₂, h2⟩ =>
    ⟨max n₁ n₂, fun p hp => ⟨h1 p (infPolyDegGe_mono (le_max_left _ _) hp),
      h2 p (infPolyDegGe_mono (le_max_right _ _) hp)⟩⟩
  nbhd_add := fun _ ⟨n, hn⟩ =>
    ⟨fun p => infPolyDegGe n p, ⟨n, fun _ h => h⟩,
      fun _ _ hx hy => hn _ (infPolyDegGe_add n hx hy)⟩
  nbhd_neg := fun _ ⟨n, hn⟩ =>
    ⟨fun p => infPolyDegGe n p, ⟨n, fun _ h => h⟩,
      fun _ hx => hn _ (infPolyDegGe_neg n hx)⟩
  nbhd_mul := fun _ ⟨n, hn⟩ =>
    ⟨fun p => infPolyDegGe n p, ⟨n, fun _ h => h⟩,
      fun _ _ hx hy => hn _ (infPolyDegGe_mono (by omega) (infPolyDegGe_mul hx hy))⟩
  nbhd_smul := fun a _ ⟨n, hn⟩ =>
    ⟨fun p => infPolyDegGe n p, ⟨n, fun _ h => h⟩,
      fun _ hx => by
        have ha0 : infPolyDegGe 0 a := by rcases a with ⟨l⟩; intro m _; exact Nat.zero_le _
        exact hn _ (infPolyDegGe_mono (Nat.le_add_left n 0) (infPolyDegGe_mul ha0 hx))⟩

/- Evaluation homomorphism sending X_k ↦ 1 and X_j ↦ 0 for j ≠ k -/
def monEval (k : Nat) (m : Monomial) : Int :=
  if ∀ x, x ∈ m.1 → x = k then 1 else 0

lemma monEval_one (k : Nat) : monEval k oneMon = 1 := by
  simp [monEval, oneMon]

lemma monEval_mul (k : Nat) (m₁ m₂ : Monomial) :
    monEval k (mulMon m₁ m₂) = monEval k m₁ * monEval k m₂ := by
  have hmem : (∀ x, x ∈ (mulMon m₁ m₂).1 → x = k) ↔
      (∀ x, x ∈ m₁.1 → x = k) ∧ (∀ x, x ∈ m₂.1 → x = k) := by
    simp only [(mulMon_perm m₁ m₂).mem_iff, List.mem_append]
    exact ⟨fun h => ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩,
      fun ⟨h1, h2⟩ x hx => hx.elim (h1 x) (h2 x)⟩
  simp only [monEval]
  by_cases h1 : ∀ x, x ∈ m₁.1 → x = k <;> by_cases h2 : ∀ x, x ∈ m₂.1 → x = k
  · have h12 : ∀ x, x ∈ (mulMon m₁ m₂).1 → x = k := hmem.mpr ⟨h1, h2⟩
    rw [if_pos h12, if_pos h1, if_pos h2]; ring
  · have h12 : ¬ (∀ x, x ∈ (mulMon m₁ m₂).1 → x = k) := fun h => h2 (hmem.mp h).2
    rw [if_neg h12, if_pos h1, if_neg h2]; ring
  · have h12 : ¬ (∀ x, x ∈ (mulMon m₁ m₂).1 → x = k) := fun h => h1 (hmem.mp h).1
    rw [if_neg h12, if_neg h1, if_pos h2]; ring
  · have h12 : ¬ (∀ x, x ∈ (mulMon m₁ m₂).1 → x = k) := fun h => h1 (hmem.mp h).1
    rw [if_neg h12, if_neg h1, if_neg h2]; ring

def rawEval (k : Nat) (p : List (Monomial × Int)) : Int :=
  (p.map (fun x => monEval k x.1 * x.2)).sum

lemma infPolyEval_wd (k : Nat) {p q : List (Monomial × Int)} (h : infPolyRel p q) :
    rawEval k p = rawEval k q := by
  let S := (p.map Prod.fst ++ q.map Prod.fst).dedup
  have hp : ∀ x, x ∈ p → x.1 ∈ S := fun x hx =>
    List.mem_dedup.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩))
  have hq : ∀ y, y ∈ q → y.1 ∈ S := fun y hy =>
    List.mem_dedup.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩))
  simp only [rawEval]
  rw [sum_pair_eq_sum_supp p S (List.nodup_dedup _) hp (monEval k)]
  rw [sum_pair_eq_sum_supp q S (List.nodup_dedup _) hq (monEval k)]
  congr 1
  apply List.map_congr_left
  intro a _
  rw [h a]

def infPolyEval (k : Nat) : InfPoly → Int :=
  Quot.lift (rawEval k) (fun _ _ h => infPolyEval_wd k h)

lemma infPolyEval_zero (k : Nat) : infPolyEval k infPolyRing.zero = 0 := rfl

lemma infPolyEval_add (k : Nat) (p q : InfPoly) :
    infPolyEval k (infPolyRing.add p q) = infPolyEval k p + infPolyEval k q := by
  rcases p with ⟨p⟩; rcases q with ⟨q⟩
  change rawEval k (p ++ q) = rawEval k p + rawEval k q
  simp [rawEval, List.map_append, List.sum_append]

lemma infPolyEval_neg (k : Nat) (p : InfPoly) :
    infPolyEval k (infPolyRing.neg p) = - infPolyEval k p := by
  rcases p with ⟨p⟩
  change rawEval k (p.map (fun x => (x.1, -x.2))) = - rawEval k p
  induction p with
  | nil => simp [rawEval]
  | cons x xs ih =>
    simp only [rawEval, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; ring

lemma infPolyEval_mul (k : Nat) (p q : InfPoly) :
    infPolyEval k (infPolyRing.mul p q) = infPolyEval k p * infPolyEval k q := by
  rcases p with ⟨p⟩; rcases q with ⟨q⟩
  change rawEval k (rawMul p q) = rawEval k p * rawEval k q
  have hsingle : ∀ (x : Monomial × Int) (l : List (Monomial × Int)),
      (List.map (fun a => monEval k a.1 * a.2)
        (List.map (fun y => (mulMon x.1 y.1, x.2 * y.2)) l)).sum =
      monEval k x.1 * x.2 * (List.map (fun a => monEval k a.1 * a.2) l).sum := by
    intro x l
    induction l with
    | nil => simp
    | cons y ys ihl =>
      simp only [List.map_cons, List.sum_cons] at ihl ⊢
      rw [ihl, monEval_mul]
      ring
  induction p with
  | nil => simp [rawMul, rawEval]
  | cons x xs ih =>
    have hcons : rawMul (x :: xs) q = q.map (fun y => (mulMon x.1 y.1, x.2 * y.2)) ++ rawMul xs q := rfl
    rw [hcons]
    simp only [rawEval, List.map_append, List.sum_append, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hsingle x q]
    ring

lemma infPolyEval_var_self (k : Nat) : infPolyEval k (infPolyVar k) = 1 := by
  simp [infPolyEval, infPolyVar, rawEval, monEval]

lemma infPoly_maxVar (p : InfPoly) :
    ∃ B : Nat, ∀ m : Monomial, (∃ x, x ∈ m.1 ∧ B ≤ x) →
      Quot.lift (fun l => rawCoeff l m = 0)
        (fun _ _ h => propext (by rw [h m])) p := by
  rcases p with ⟨p⟩
  refine ⟨(p.flatMap (fun x => x.1.1)).foldl max 0 + 1, fun m ⟨x, hxm, hxB⟩ => ?_⟩
  change rawCoeff p m = 0
  have aux : ∀ (l : List Nat) (init : Nat) (y : Nat),
      y ∈ l → y ≤ l.foldl max init := by
    intro l
    induction l with
    | nil => intro _ _ hy; simp at hy
    | cons a as ih =>
      intro init y hy
      simp only [List.foldl_cons]
      simp only [List.mem_cons] at hy
      rcases hy with rfl | has
      · have hmono : ∀ (zs : List Nat) (u : Nat), u ≤ zs.foldl max u := by
          intro zs; induction zs with
          | nil => intro u; exact le_rfl
          | cons z zs ihz => intro u; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihz _)
        exact le_trans (le_max_right _ _) (hmono as _)
      · exact ih _ y has
  have hm_not : ∀ pair ∈ p, pair.1 ≠ m := by
    intro pair hpair heq
    subst heq
    have hxmem : x ∈ p.flatMap (fun t => t.1.1) := List.mem_flatMap.mpr ⟨pair, hpair, hxm⟩
    have hle := aux (p.flatMap (fun t => t.1.1)) 0 x hxmem
    omega
  rw [rawCoeff_eq_sum]
  apply List.sum_eq_zero
  intro z hz
  rw [List.mem_map] at hz
  obtain ⟨pair, hpair, rfl⟩ := hz
  simp [beq_false_of_ne (hm_not pair hpair)]

lemma infPoly_gens_not_span (gens : List InfPoly)
    (hgens : ∀ g, g ∈ gens → infPolyDegGe 1 g) :
    ∃ k : Nat, ¬ GenIdeal infPolyRing (univSubring infPolyRing) gens (infPolyVar k) := by
  have hex : ∃ B : Nat, ∀ g, g ∈ gens →
      ∀ m : Monomial, (∃ x, x ∈ m.1 ∧ B ≤ x) →
        Quot.lift (fun l => rawCoeff l m = 0)
          (fun _ _ h => propext (by rw [h m])) g := by
    induction gens with
    | nil => exact ⟨0, fun _ h => by simp at h⟩
    | cons g gs ih =>
      obtain ⟨B1, hB1⟩ := infPoly_maxVar g
      obtain ⟨B2, hB2⟩ := ih (fun x hx => hgens x (by simp [hx]))
      refine ⟨max B1 B2, fun x hx m hm => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hgs
      · exact hB1 m (let ⟨y, hy, hyB⟩ := hm; ⟨y, hy, le_trans (le_max_left _ _) hyB⟩)
      · exact hB2 x hgs m (let ⟨y, hy, hyB⟩ := hm; ⟨y, hy, le_trans (le_max_right _ _) hyB⟩)
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, fun hmem => ?_⟩
  have hev0 : ∀ g, g ∈ gens → infPolyEval k g = 0 := by
    intro g hg
    have hg1 := hgens g hg
    have hk' := hk g hg
    rcases g with ⟨l⟩
    change rawEval k l = 0
    simp only [rawEval]
    let S := (l.map Prod.fst).dedup
    have hlS : ∀ x, x ∈ l → x.1 ∈ S := fun x hx => List.mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
    rw [sum_pair_eq_sum_supp l S (List.nodup_dedup _) hlS (monEval k)]
    apply List.sum_eq_zero
    intro z hz
    rw [List.mem_map] at hz
    obtain ⟨m, _, rfl⟩ := hz
    by_cases hc0 : rawCoeff l m = 0
    · simp [hc0]
    · have hlen := hg1 m hc0
      have hne : m.1 ≠ [] := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le Nat.one_pos hlen)
      obtain ⟨y, hym⟩ := List.exists_mem_of_ne_nil m.1 hne
      have hyne : y ≠ k := by
        intro hyk
        subst hyk
        exact hc0 (hk' m ⟨y, hym, le_rfl⟩)
      have hme0 : monEval k m = 0 := by
        simp [monEval]
        exact ⟨y, hym, hyne⟩
      simp [hme0]
  have hzero : ∀ x, GenIdeal infPolyRing (univSubring infPolyRing) gens x → infPolyEval k x = 0 := by
    intro x hx
    induction hx with
    | zero => exact infPolyEval_zero k
    | term a g _ hg => rw [infPolyEval_mul, hev0 g hg, Int.mul_zero]
    | add _ _ ih1 ih2 => rw [infPolyEval_add, ih1, ih2, Int.add_zero]
    | neg _ ih => rw [infPolyEval_neg, ih, Int.neg_zero]
  have h1 := hzero _ hmem
  rw [infPolyEval_var_self] at h1
  omega

/- RatVal Value Monoid -/
def ratValMonoid : ValMonoidOn RatVal where
  zero := none
  one := some 0
  mul x y := match x, y with
    | some a, some b => some (a + b)
    | _, _ => none
  le x y := match x, y with
    | none, _ => True
    | some _, none => False
    | some a, some b => a ≤ b
  lt x y := match x, y with
    | none, some _ => True
    | some a, some b => a < b
    | _, none => False
  mul_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [add_assoc]
  mul_comm a b := by
    cases a <;> cases b <;> simp [add_comm]
  one_mul a := by
    cases a <;> simp
  zero_mul a := by
    cases a <;> simp
  le_refl a := by
    cases a <;> simp
  le_trans {a b c} h1 h2 := by
    cases a <;> cases b <;> cases c <;> simp_all only
    exact le_trans h1 h2
  le_antisymm {a b} h1 h2 := by
    cases a <;> cases b <;> simp_all only
    exact congrArg some (le_antisymm h1 h2)
  le_total a b := by
    cases a <;> cases b <;> simp [le_total]
  lt_iff a b := by
    cases a <;> cases b <;> simp [lt_iff_le_and_ne]
  zero_le a := by
    cases a <;> simp
  zero_lt_one := trivial
  mul_le_mul_left {a b} c h := by
    cases a <;> cases b <;> cases c <;> simp_all
  mul_lt_mul_of_pos_left {a b c} hc h := by
    cases a <;> cases b <;> cases c <;> simp_all

/- Weight and Monomial Order for Valuation on InfPoly -/
def monWeight (m : Monomial) : Rat :=
  (m.1.map (fun (k : Nat) => (-1 : Rat) / ((k : Rat) + 1))).sum

lemma monWeight_one : monWeight oneMon = 0 := by
  simp [monWeight, oneMon]

lemma monWeight_nonpos (m : Monomial) : monWeight m ≤ 0 := by
  simp only [monWeight]
  have aux : ∀ l : List Nat, (l.map (fun (k : Nat) => (-1 : Rat) / ((k : Rat) + 1))).sum ≤ 0 := by
    intro l
    induction l with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons, List.sum_cons]
      have hk : (-1 : Rat) / ((k : Rat) + 1) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg (by norm_num)
        positivity
      linarith
  exact aux m.1

lemma monWeight_mul (m₁ m₂ : Monomial) :
    monWeight (mulMon m₁ m₂) = monWeight m₁ + monWeight m₂ := by
  simp only [monWeight]
  have hp := (mulMon_perm m₁ m₂).map (fun (k : Nat) => (-1 : Rat) / ((k : Rat) + 1))
  rw [hp.sum_eq, List.map_append, List.sum_append]

def monLt (m₁ m₂ : Monomial) : Prop :=
  monWeight m₁ < monWeight m₂ ∨
    (monWeight m₁ = monWeight m₂ ∧ List.Lex (· < ·) m₁.1.reverse m₂.1.reverse)

noncomputable instance : DecidableRel monLt := fun _ _ => Classical.dec _

lemma rev_pairwise_ge {l : List Nat} (h : l.Pairwise (· ≤ ·)) : l.reverse.Pairwise (· ≥ ·) := by
  rw [List.pairwise_reverse]
  exact h

lemma revLex_count_spec {l₁ l₂ : List Nat}
    (h1 : l₁.Pairwise (· ≥ ·)) (h2 : l₂.Pairwise (· ≥ ·))
    (hlex : List.Lex (· < ·) l₁ l₂) :
    ∃ k, l₁.count k < l₂.count k ∧ ∀ j, k < j → l₁.count j = l₂.count j := by
  induction hlex with
  | @nil b bs =>
    refine ⟨b, ?_, ?_⟩
    · simp [List.count_cons_self]
    · intro j hj
      have hb0 : (b :: bs).count j = 0 := by
        cases h2 with
        | cons hall _ =>
          rw [List.count_eq_zero]
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hbs
          · omega
          · have := hall j hbs; omega
      simp [List.count_nil, hb0]
  | @rel a as b bs hab =>
    refine ⟨b, ?_, ?_⟩
    · have ha0 : (a :: as).count b = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | has
        · omega
        · cases h1 with
          | cons hall _ => have := hall b has; omega
      rw [ha0]
      simp [List.count_cons_self]
    · intro j hj
      have h10 : (a :: as).count j = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | has
        · omega
        · cases h1 with
          | cons hall _ => have := hall j has; omega
      have h20 : (b :: bs).count j = 0 := by
        rw [List.count_eq_zero]
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hbs
        · omega
        · cases h2 with
          | cons hall _ => have := hall j hbs; omega
      rw [h10, h20]
  | @cons a as bs _ ih =>
    cases h1 with | cons _ h1' =>
    cases h2 with | cons _ h2' =>
    obtain ⟨k, hkc, hkj⟩ := ih h1' h2'
    refine ⟨k, ?_, ?_⟩
    · by_cases hka : a = k
      · subst hka
        rw [List.count_cons_self, List.count_cons_self]
        exact Nat.add_lt_add_right hkc 1
      · rw [List.count_cons_of_ne hka, List.count_cons_of_ne hka]
        exact hkc
    · intro j hj
      by_cases hja : a = j
      · subst hja
        rw [List.count_cons_self, List.count_cons_self, hkj a hj]
      · rw [List.count_cons_of_ne hja, List.count_cons_of_ne hja, hkj j hj]

lemma revLex_of_count_spec {l₁ l₂ : List Nat}
    (h1 : l₁.Pairwise (· ≥ ·)) (h2 : l₂.Pairwise (· ≥ ·))
    (hk : ∃ k, l₁.count k < l₂.count k ∧ ∀ j, k < j → l₁.count j = l₂.count j) :
    List.Lex (· < ·) l₁ l₂ := by
  obtain ⟨k, hkc, hkj⟩ := hk
  rcases trichotomous_of (List.Lex (· < ·)) l₁ l₂ with h | rfl | h
  · exact h
  · omega
  · obtain ⟨k', hk'c, hk'j⟩ := revLex_count_spec h2 h1 h
    rcases lt_trichotomy k k' with hkk | rfl | hkk
    · have := hkj k' hkk; omega
    · omega
    · have := hk'j k hkk; omega

lemma monLt_irrefl (m : Monomial) : ¬ monLt m m := by
  rintro (h | ⟨_, h⟩)
  · exact lt_irrefl _ h
  · exact asymm h h

lemma monLt_trans {a b c : Monomial} (hab : monLt a b) (hbc : monLt b c) : monLt a c := by
  rcases hab with h1 | ⟨e1, h1⟩ <;> rcases hbc with h2 | ⟨e2, h2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · refine Or.inr ⟨e1.trans e2, ?_⟩
    have ha := rev_pairwise_ge ((isSorted_iff_pairwise _).mp a.2)
    have hb := rev_pairwise_ge ((isSorted_iff_pairwise _).mp b.2)
    have hc := rev_pairwise_ge ((isSorted_iff_pairwise _).mp c.2)
    obtain ⟨k1, hk1c, hk1j⟩ := revLex_count_spec ha hb h1
    obtain ⟨k2, hk2c, hk2j⟩ := revLex_count_spec hb hc h2
    apply revLex_of_count_spec ha hc
    rcases le_total k1 k2 with hle | hle
    · by_cases heq : k1 = k2
      · subst heq
        refine ⟨k1, lt_trans hk1c hk2c, fun j hj => (hk1j j hj).trans (hk2j j hj)⟩
      · have hlt : k1 < k2 := lt_of_le_of_ne hle heq
        refine ⟨k2, ?_, fun j hj => (hk1j j (lt_trans hlt hj)).trans (hk2j j hj)⟩
        rw [hk1j k2 hlt]
        exact hk2c
    · refine ⟨k1, ?_, fun j hj => (hk1j j hj).trans (hk2j j (lt_of_le_of_lt hle hj))⟩
      have h2le : b.1.reverse.count k1 ≤ c.1.reverse.count k1 := by
        by_cases heq : k2 = k1
        · subst heq; exact le_of_lt hk2c
        · exact le_of_eq (hk2j k1 (lt_of_le_of_ne hle heq))
      exact lt_of_lt_of_le hk1c h2le

lemma monLt_trichotomy (a b : Monomial) : monLt a b ∨ a = b ∨ monLt b a := by
  rcases lt_trichotomy (monWeight a) (monWeight b) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases trichotomous_of (List.Lex (· < ·)) a.1.reverse b.1.reverse with hl | hl | hl
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · right; left
      apply Subtype.ext
      have hrev := congrArg List.reverse hl
      simpa using hrev
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hl⟩))
  · exact Or.inr (Or.inr (Or.inl h))

lemma monLt_mul_left {a b : Monomial} (c : Monomial) (hab : monLt a b) :
    monLt (mulMon a c) (mulMon b c) := by
  rcases hab with h | ⟨heq, h⟩
  · left
    rw [monWeight_mul, monWeight_mul]
    linarith
  · right
    refine ⟨by rw [monWeight_mul, monWeight_mul, heq], ?_⟩
    have ha := rev_pairwise_ge ((isSorted_iff_pairwise _).mp a.2)
    have hb := rev_pairwise_ge ((isSorted_iff_pairwise _).mp b.2)
    have hac := rev_pairwise_ge ((isSorted_iff_pairwise _).mp (mulMon a c).2)
    have hbc := rev_pairwise_ge ((isSorted_iff_pairwise _).mp (mulMon b c).2)
    obtain ⟨k, hkc, hkj⟩ := revLex_count_spec ha hb h
    apply revLex_of_count_spec hac hbc
    refine ⟨k, ?_, ?_⟩
    · simp only [List.count_reverse, mulMon_count] at hkc ⊢
      omega
    · intro j hj
      simp only [List.count_reverse, mulMon_count]
      have := hkj j hj
      simp only [List.count_reverse] at this
      rw [this]

lemma monLt_mul_right {a b : Monomial} (c : Monomial) (hab : monLt a b) :
    monLt (mulMon c a) (mulMon c b) := by
  rw [mulMon_comm c a, mulMon_comm c b]
  exact monLt_mul_left c hab

noncomputable def maxMonList (l : List (Monomial × Int)) : Option Monomial :=
  ((l.map Prod.fst).dedup.filter (fun m => decide (rawCoeff l m ≠ 0))).foldl
    (fun acc m => match acc with
      | none => some m
      | some m₀ => if monLt m₀ m then some m else some m₀)
    none

lemma maxMonList_eq_none_iff (l : List (Monomial × Int)) :
    maxMonList l = none ↔ ∀ m, rawCoeff l m = 0 := by
  let S := (l.map Prod.fst).dedup.filter (fun m => decide (rawCoeff l m ≠ 0))
  have aux : ∀ (xs : List Monomial) (acc : Option Monomial),
      xs.foldl (fun a m => match a with | none => some m | some m₀ => if monLt m₀ m then some m else some m₀) acc = none ↔
      acc = none ∧ xs = [] := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih]
      cases acc with
      | none => simp
      | some m₀ => by_cases h : monLt m₀ x <;> simp [h]
  constructor
  · intro h m
    have hS : S = [] := ((aux S none).mp h).2
    by_contra hm
    have hmem : m ∈ l.map Prod.fst := by
      by_contra hnot
      apply hm
      rw [rawCoeff_eq_sum]
      apply List.sum_eq_zero
      intro z hz
      rw [List.mem_map] at hz
      obtain ⟨pair, hpair, rfl⟩ := hz
      have hne : pair.1 ≠ m := fun heq => hnot (List.mem_map.mpr ⟨pair, hpair, heq⟩)
      simp [beq_false_of_ne hne]
    have hmS : m ∈ S := List.mem_filter.mpr ⟨List.mem_dedup.mpr hmem, decide_eq_true hm⟩
    rw [hS] at hmS
    simp at hmS
  · intro hall
    apply (aux S none).mpr
    refine ⟨rfl, List.eq_nil_iff_forall_not_mem.mpr fun m hm => ?_⟩
    rw [List.mem_filter] at hm
    exact absurd (hall m) (of_decide_eq_true hm.2)

lemma maxMonList_eq_some_spec (l : List (Monomial × Int)) (m : Monomial) :
    maxMonList l = some m ↔ rawCoeff l m ≠ 0 ∧ ∀ m', rawCoeff l m' ≠ 0 → m' = m ∨ monLt m' m := by
  let S := (l.map Prod.fst).dedup.filter (fun m => decide (rawCoeff l m ≠ 0))
  have fold_spec : ∀ (xs : List Monomial) (acc : Option Monomial) (res : Monomial),
      xs.foldl (fun a x => match a with | none => some x | some m₀ => if monLt m₀ x then some x else some m₀) acc = some res →
      (acc = some res ∨ res ∈ xs) ∧
      (∀ m₀, acc = some m₀ → m₀ = res ∨ monLt m₀ res) ∧
      (∀ x, x ∈ xs → x = res ∨ monLt x res) := by
    intro xs
    induction xs with
    | nil =>
      intro acc res h
      simp only [List.foldl_nil] at h
      subst h
      exact ⟨Or.inl rfl, fun m₀ hm₀ => Or.inl (Option.some.inj hm₀).symm, fun _ hx => by simp at hx⟩
    | cons x xs ih =>
      intro acc res h
      simp only [List.foldl_cons] at h
      cases acc with
      | none =>
        obtain ⟨h1, h2, h3⟩ := ih (some x) res h
        refine ⟨Or.inr ?_, fun _ hnone => by simp at hnone, ?_⟩
        · rcases h1 with h1 | h1
          · obtain rfl := Option.some.inj h1; exact List.mem_cons_self
          · exact List.mem_cons_of_mem x h1
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hys
          · exact h2 _ rfl
          · exact h3 y hys
      | some m₀ =>
        by_cases hlt : monLt m₀ x
        · simp only [hlt, ↓reduceIte] at h
          obtain ⟨h1, h2, h3⟩ := ih (some x) res h
          have hxres := h2 x rfl
          have hm0res : m₀ = res ∨ monLt m₀ res :=
            Or.inr (hxres.elim (fun heq => heq ▸ hlt) (fun hxr => monLt_trans hlt hxr))
          refine ⟨Or.inr ?_, fun m₁ hm₁ => ?_, fun y hy => ?_⟩
          · rcases h1 with h1 | h1
            · obtain rfl := Option.some.inj h1; exact List.mem_cons_self
            · exact List.mem_cons_of_mem x h1
          · obtain rfl := Option.some.inj hm₁; exact hm0res
          · rcases List.mem_cons.mp hy with rfl | hys
            · exact hxres
            · exact h3 y hys
        · simp only [hlt, ↓reduceIte] at h
          obtain ⟨h1, h2, h3⟩ := ih (some m₀) res h
          have hm0res := h2 m₀ rfl
          have hxm0 : x = m₀ ∨ monLt x m₀ := by
            rcases monLt_trichotomy m₀ x with hm | rfl | hx
            · exact absurd hm hlt
            · exact Or.inl rfl
            · exact Or.inr hx
          have hxres : x = res ∨ monLt x res := by
            rcases hxm0 with rfl | hxm0
            · exact hm0res
            · rcases hm0res with rfl | hm0res
              · exact Or.inr hxm0
              · exact Or.inr (monLt_trans hxm0 hm0res)
          refine ⟨?_, h2, fun y hy => ?_⟩
          · rcases h1 with h1 | h1
            · exact Or.inl h1
            · exact Or.inr (List.mem_cons_of_mem x h1)
          · rcases List.mem_cons.mp hy with rfl | hys
            · exact hxres
            · exact h3 y hys
  constructor
  · intro h
    obtain ⟨h1, _, h3⟩ := fold_spec S none m h
    have hmS : m ∈ S := h1.elim (fun hf => by simp at hf) id
    rw [List.mem_filter] at hmS
    refine ⟨of_decide_eq_true hmS.2, fun m' hm' => ?_⟩
    have hm'mem : m' ∈ l.map Prod.fst := by
      by_contra hnot
      apply hm'
      rw [rawCoeff_eq_sum]
      apply List.sum_eq_zero
      intro z hz
      rw [List.mem_map] at hz
      obtain ⟨pair, hpair, rfl⟩ := hz
      have hne : pair.1 ≠ m' := fun heq => hnot (List.mem_map.mpr ⟨pair, hpair, heq⟩)
      simp [beq_false_of_ne hne]
    exact h3 m' (List.mem_filter.mpr ⟨List.mem_dedup.mpr hm'mem, decide_eq_true hm'⟩)
  · rintro ⟨hm0, hmax⟩
    cases hres : maxMonList l with
    | none =>
      have := (maxMonList_eq_none_iff l).mp hres m
      exact absurd this hm0
    | some r =>
      obtain ⟨h1, _, h3⟩ := fold_spec S none r hres
      have hrS : r ∈ S := h1.elim (fun hf => by simp at hf) id
      rw [List.mem_filter] at hrS
      have hr0 : rawCoeff l r ≠ 0 := of_decide_eq_true hrS.2
      have hm_le_r : m = r ∨ monLt m r := by
        have hmmem : m ∈ l.map Prod.fst := by
          by_contra hnot
          apply hm0
          rw [rawCoeff_eq_sum]
          apply List.sum_eq_zero
          intro z hz
          rw [List.mem_map] at hz
          obtain ⟨pair, hpair, rfl⟩ := hz
          have hne : pair.1 ≠ m := fun heq => hnot (List.mem_map.mpr ⟨pair, hpair, heq⟩)
          simp [beq_false_of_ne hne]
        exact h3 m (List.mem_filter.mpr ⟨List.mem_dedup.mpr hmmem, decide_eq_true hm0⟩)
      have hr_le_m : r = m ∨ monLt r m := hmax r hr0
      rcases hm_le_r with rfl | hmr
      · rfl
      · rcases hr_le_m with rfl | hrm
        · rfl
        · exact absurd (monLt_trans hmr hrm) (monLt_irrefl m)

lemma maxMonList_wd {p q : List (Monomial × Int)} (h : infPolyRel p q) :
    maxMonList p = maxMonList q := by
  cases hp : maxMonList p with
  | none =>
    symm
    rw [maxMonList_eq_none_iff]
    intro m
    rw [← h m]
    exact (maxMonList_eq_none_iff p).mp hp m
  | some m =>
    symm
    rw [maxMonList_eq_some_spec]
    have hp' := (maxMonList_eq_some_spec p m).mp hp
    refine ⟨by rw [← h m]; exact hp'.1, fun m' hm' => hp'.2 m' (by rw [h m']; exact hm')⟩

noncomputable def infPolyValFun (p : InfPoly) : RatVal :=
  (Quot.lift maxMonList (fun _ _ h => maxMonList_wd h) p).map monWeight

noncomputable def infPolyValuation : ValuationOn infPolyRing ratValMonoid where
  val := infPolyValFun
  map_zero := by
    change (maxMonList []).map monWeight = none
    have h : maxMonList [] = none := (maxMonList_eq_none_iff []).mpr (fun _ => by simp [rawCoeff])
    rw [h]; rfl
  map_one := by
    change (maxMonList [(oneMon, 1)]).map monWeight = some 0
    have h : maxMonList [(oneMon, 1)] = some oneMon := by
      rw [maxMonList_eq_some_spec]
      refine ⟨by simp [rawCoeff], fun m' hm' => ?_⟩
      by_cases hm : m' = oneMon
      · exact Or.inl hm
      · exfalso; apply hm'
        have hne : oneMon.val ≠ m'.val := fun heq => hm (Subtype.ext heq.symm)
        simp [rawCoeff, hne]
    rw [h]
    simp [monWeight_one]
  map_mul := by
    rintro ⟨p⟩ ⟨q⟩
    change (maxMonList (rawMul p q)).map monWeight =
      ratValMonoid.mul ((maxMonList p).map monWeight) ((maxMonList q).map monWeight)
    cases hp : maxMonList p with
    | none =>
      have hp0 := (maxMonList_eq_none_iff p).mp hp
      have hpq0 : ∀ m, rawCoeff (rawMul p q) m = 0 := by
        intro m
        let Sp := (p.map Prod.fst).dedup
        let Sq := (q.map Prod.fst).dedup
        have hpS : ∀ x, x ∈ p → x.1 ∈ Sp := fun x hx => List.mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
        have hqS : ∀ y, y ∈ q → y.1 ∈ Sq := fun y hy => List.mem_dedup.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
        rw [rawCoeff_rawMul_symm p q m Sp Sq (List.nodup_dedup _) (List.nodup_dedup _) hpS hqS]
        apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨a, _, rfl⟩ := hy
        apply List.sum_eq_zero; intro z hz; rw [List.mem_map] at hz; obtain ⟨b, _, rfl⟩ := hz
        simp [hp0 a]
      rw [(maxMonList_eq_none_iff (rawMul p q)).mpr hpq0]
      rfl
    | some m₁ =>
      cases hq : maxMonList q with
      | none =>
        have hq0 := (maxMonList_eq_none_iff q).mp hq
        have hpq0 : ∀ m, rawCoeff (rawMul p q) m = 0 := by
          intro m
          let Sp := (p.map Prod.fst).dedup
          let Sq := (q.map Prod.fst).dedup
          have hpS : ∀ x, x ∈ p → x.1 ∈ Sp := fun x hx => List.mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
          have hqS : ∀ y, y ∈ q → y.1 ∈ Sq := fun y hy => List.mem_dedup.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
          rw [rawCoeff_rawMul_symm p q m Sp Sq (List.nodup_dedup _) (List.nodup_dedup _) hpS hqS]
          apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨a, _, rfl⟩ := hy
          apply List.sum_eq_zero; intro z hz; rw [List.mem_map] at hz; obtain ⟨b, _, rfl⟩ := hz
          simp [hq0 b]
        rw [(maxMonList_eq_none_iff (rawMul p q)).mpr hpq0]
        simp [ratValMonoid]
      | some m₂ =>
        obtain ⟨hm1, hmax1⟩ := (maxMonList_eq_some_spec p m₁).mp hp
        obtain ⟨hm2, hmax2⟩ := (maxMonList_eq_some_spec q m₂).mp hq
        let Sp := (p.map Prod.fst).dedup
        let Sq := (q.map Prod.fst).dedup
        have hpS : ∀ x, x ∈ p → x.1 ∈ Sp := fun x hx => List.mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
        have hqS : ∀ y, y ∈ q → y.1 ∈ Sq := fun y hy => List.mem_dedup.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
        have hm1S : m₁ ∈ Sp := by
          by_contra hnot
          apply hm1
          rw [rawCoeff_eq_sum]
          apply List.sum_eq_zero; intro z hz; rw [List.mem_map] at hz; obtain ⟨x, hx, rfl⟩ := hz
          have hne : x.1 ≠ m₁ := fun heq => hnot (heq ▸ hpS x hx)
          simp [beq_false_of_ne hne]
        have hm2S : m₂ ∈ Sq := by
          by_contra hnot
          apply hm2
          rw [rawCoeff_eq_sum]
          apply List.sum_eq_zero; intro z hz; rw [List.mem_map] at hz; obtain ⟨y, hy, rfl⟩ := hz
          have hne : y.1 ≠ m₂ := fun heq => hnot (heq ▸ hqS y hy)
          simp [beq_false_of_ne hne]
        have hprod_ne : rawCoeff (rawMul p q) (mulMon m₁ m₂) ≠ 0 := by
          rw [rawCoeff_rawMul_symm p q (mulMon m₁ m₂) Sp Sq (List.nodup_dedup _) (List.nodup_dedup _) hpS hqS]
          have hsum_eq : (Sp.map (fun a => (Sq.map (fun b =>
              if mulMon a b == mulMon m₁ m₂ then rawCoeff p a * rawCoeff q b else 0)).sum)).sum =
              rawCoeff p m₁ * rawCoeff q m₂ := by
            have hsum_ite : ∀ (l : List Monomial) (m₀ : Monomial) (v : Int),
                l.Nodup → m₀ ∈ l → (l.map (fun x => if x == m₀ then v else 0)).sum = v := by
              intro l m₀ v hnod hmem
              induction l with
              | nil => simp at hmem
              | cons x xs ihx =>
                simp only [List.nodup_cons, List.mem_cons, List.map_cons, List.sum_cons] at hnod hmem ⊢
                rcases hmem with heq | hxs
                · subst heq
                  have h0 : (xs.map (fun c => if c == m₀ then v else 0)).sum = 0 := by
                    apply List.sum_eq_zero; intro z hz; rw [List.mem_map] at hz; obtain ⟨c, hc, rfl⟩ := hz
                    have hne : c.1 ≠ m₀.1 := fun h => hnod.1 (Subtype.ext h ▸ hc)
                    simp [hne]
                  rw [beq_self_eq_true]
                  simp only [↓reduceIte, h0, Int.add_zero]
                · have hne0 : x ≠ m₀ := fun h => hnod.1 (h ▸ hxs)
                  rw [beq_false_of_ne hne0]
                  simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
                  exact ihx hnod.2 hxs
            have hinner : ∀ a ∈ Sp, (Sq.map (fun b =>
                if mulMon a b == mulMon m₁ m₂ then rawCoeff p a * rawCoeff q b else 0)).sum =
                if a == m₁ then rawCoeff p m₁ * rawCoeff q m₂ else 0 := by
              intro a ha
              by_cases ham1 : a = m₁
              · rw [ham1]
                simp only [beq_self_eq_true, ↓reduceIte]
                have hbm : ∀ b ∈ Sq, (if mulMon m₁ b == mulMon m₁ m₂ then rawCoeff p m₁ * rawCoeff q b else 0) =
                    if b == m₂ then rawCoeff p m₁ * rawCoeff q m₂ else 0 := by
                  intro b _
                  by_cases hbm2 : b = m₂
                  · rw [hbm2]; simp
                  · by_cases hb0 : rawCoeff q b = 0
                    · have hne2 : b.1 ≠ m₂.1 := fun h => hbm2 (Subtype.ext h)
                      simp [hb0, hne2]
                    · have hlt : monLt b m₂ := (hmax2 b hb0).elim (fun heq => absurd heq hbm2) id
                      have hmlt := monLt_mul_right m₁ hlt
                      have hne1 : (mulMon m₁ b).1 ≠ (mulMon m₁ m₂).1 := fun heq =>
                        monLt_irrefl _ (Subtype.ext heq ▸ hmlt)
                      have hne2 : b.1 ≠ m₂.1 := fun h => hbm2 (Subtype.ext h)
                      simp [hne1, hne2]
                rw [List.map_congr_left hbm]
                exact hsum_ite Sq m₂ (rawCoeff p m₁ * rawCoeff q m₂) (List.nodup_dedup _) hm2S
              · have hne_a : a.1 ≠ m₁.1 := fun h => ham1 (Subtype.ext h)
                simp only [beq_false_of_ne ham1]
                apply List.sum_eq_zero
                intro z hz; rw [List.mem_map] at hz; obtain ⟨b, _, rfl⟩ := hz
                by_cases ha0 : rawCoeff p a = 0
                · simp [ha0]
                · by_cases hb0 : rawCoeff q b = 0
                  · simp [hb0]
                  · have hlt_a : monLt a m₁ := (hmax1 a ha0).elim (fun heq => absurd heq ham1) id
                    have h1 := monLt_mul_left b hlt_a
                    have h2 : mulMon m₁ b = mulMon m₁ m₂ ∨ monLt (mulMon m₁ b) (mulMon m₁ m₂) := by
                      rcases hmax2 b hb0 with rfl | hlt_b
                      · exact Or.inl rfl
                      · exact Or.inr (monLt_mul_right m₁ hlt_b)
                    have hlt_ab : monLt (mulMon a b) (mulMon m₁ m₂) :=
                      h2.elim (fun heq => heq ▸ h1) (fun h12 => monLt_trans h1 h12)
                    have hne : (mulMon a b).1 ≠ (mulMon m₁ m₂).1 := fun heq =>
                      monLt_irrefl _ (Subtype.ext heq ▸ hlt_ab)
                    simp [hne]
            rw [List.map_congr_left hinner]
            exact hsum_ite Sp m₁ (rawCoeff p m₁ * rawCoeff q m₂) (List.nodup_dedup _) hm1S
          rw [hsum_eq]
          exact Int.mul_ne_zero hm1 hm2
        have hmax_prod : maxMonList (rawMul p q) = some (mulMon m₁ m₂) := by
          rw [maxMonList_eq_some_spec]
          refine ⟨hprod_ne, fun m hm => ?_⟩
          rw [rawCoeff_rawMul_symm p q m Sp Sq (List.nodup_dedup _) (List.nodup_dedup _) hpS hqS] at hm
          have hne : ∃ a ∈ Sp, ∃ b ∈ Sq, (if mulMon a b == m then rawCoeff p a * rawCoeff q b else 0) ≠ 0 := by
            by_contra hnone; push Not at hnone; apply hm
            apply List.sum_eq_zero; intro y hy; rw [List.mem_map] at hy; obtain ⟨a, ha, rfl⟩ := hy
            apply List.sum_eq_zero; intro z hz; rw [List.mem_map] at hz; obtain ⟨b, hb, rfl⟩ := hz
            exact hnone a ha b hb
          obtain ⟨a, _, b, _, hab⟩ := hne
          by_cases heqm : mulMon a b == m
          · simp only [heqm, ↓reduceIte] at hab
            have hm_eq : mulMon a b = m := Subtype.ext (by simpa using heqm)
            have ha0 : rawCoeff p a ≠ 0 := fun h => hab (by simp [h])
            have hb0 : rawCoeff q b ≠ 0 := fun h => hab (by simp [h])
            rw [← hm_eq]
            rcases hmax1 a ha0 with rfl | hlt_a <;> rcases hmax2 b hb0 with rfl | hlt_b
            · exact Or.inl rfl
            · exact Or.inr (monLt_mul_right a hlt_b)
            · exact Or.inr (monLt_mul_left b hlt_a)
            · exact Or.inr (monLt_trans (monLt_mul_left b hlt_a) (monLt_mul_right m₁ hlt_b))
          · simp [heqm] at hab
        rw [hmax_prod]
        simp [ratValMonoid, monWeight_mul]
  map_add_le := by
    rintro ⟨p⟩ ⟨q⟩
    change ratValMonoid.le ((maxMonList (p ++ q)).map monWeight) ((maxMonList p).map monWeight) ∨
      ratValMonoid.le ((maxMonList (p ++ q)).map monWeight) ((maxMonList q).map monWeight)
    cases hpq : maxMonList (p ++ q) with
    | none => left; trivial
    | some m =>
      obtain ⟨hm, _⟩ := (maxMonList_eq_some_spec (p ++ q) m).mp hpq
      rw [rawCoeff_append] at hm
      have hne : rawCoeff p m ≠ 0 ∨ rawCoeff q m ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hm (by simp [hboth.1, hboth.2])
      rcases hne with hp0 | hq0
      · left
        cases hp : maxMonList p with
        | none => exact absurd ((maxMonList_eq_none_iff p).mp hp m) hp0
        | some mp =>
          obtain ⟨_, hmaxp⟩ := (maxMonList_eq_some_spec p mp).mp hp
          rcases hmaxp m hp0 with rfl | hlt
          · exact le_refl _
          · rcases hlt with hlt | ⟨heq, _⟩
            · exact le_of_lt hlt
            · exact le_of_eq heq
      · right
        cases hq : maxMonList q with
        | none => exact absurd ((maxMonList_eq_none_iff q).mp hq m) hq0
        | some mq =>
          obtain ⟨_, hmaxq⟩ := (maxMonList_eq_some_spec q mq).mp hq
          rcases hmaxq m hq0 with rfl | hlt
          · exact le_refl _
          · rcases hlt with hlt | ⟨heq, _⟩
            · exact le_of_lt hlt
            · exact le_of_eq heq

lemma infPolyVal_var (k : Nat) :
    infPolyValuation.val (infPolyVar k) = some ((-1 : Rat) / ((k : Rat) + 1)) := by
  change (maxMonList [(⟨[k], rfl⟩, 1)]).map monWeight = _
  have h : maxMonList [(⟨[k], rfl⟩, 1)] = some ⟨[k], rfl⟩ := by
    rw [maxMonList_eq_some_spec]
    refine ⟨by simp [rawCoeff], fun m' hm' => ?_⟩
    by_cases hm : m' = ⟨[k], rfl⟩
    · exact Or.inl hm
    · exfalso; apply hm'
      have hne : [k] ≠ m'.val := fun heq => hm (Subtype.ext heq.symm)
      simp [rawCoeff, hne]
  rw [h]
  simp [monWeight]

lemma monPow_ratVal_some (r : Rat) (n : Nat) :
    monPow ratValMonoid (some r) n = some ((n : Rat) * r) := by
  induction n with
  | zero => simp [monPow, ratValMonoid]
  | succ n ih =>
    simp only [monPow]
    rw [ih]
    simp only [ratValMonoid, Nat.cast_add, Nat.cast_one]
    congr 1; ring

lemma infPolyRing_pow_var (k n : Nat) :
    ringPow infPolyRing (infPolyVar k) n =
      Quot.mk infPolyRel [(⟨List.replicate n k, (isSorted_iff_pairwise _).mpr
        (List.pairwise_replicate.mpr (Or.inr le_rfl))⟩, 1)] := by
  induction n with
  | zero =>
    dsimp only [ringPow, infPolyRing, oneMon]
    rfl
  | succ n ih =>
    simp only [ringPow, ih]
    change Quot.mk infPolyRel (rawMul [(⟨[k], rfl⟩, 1)]
      [(⟨List.replicate n k, (isSorted_iff_pairwise _).mpr
        (List.pairwise_replicate.mpr (Or.inr le_rfl))⟩, 1)]) = _
    apply Quot.sound
    intro m
    have hmul : mulMon ⟨[k], rfl⟩ ⟨List.replicate n k, (isSorted_iff_pairwise _).mpr
        (List.pairwise_replicate.mpr (Or.inr le_rfl))⟩ =
        ⟨List.replicate (n + 1) k, (isSorted_iff_pairwise _).mpr
          (List.pairwise_replicate.mpr (Or.inr le_rfl))⟩ := by
      apply Subtype.ext
      have hmp := List.mergeSort_perm ([k] ++ List.replicate n k) (fun a b => decide (a ≤ b))
      have hperm : List.Perm (mulMon ⟨[k], rfl⟩ ⟨List.replicate n k, (isSorted_iff_pairwise _).mpr
          (List.pairwise_replicate.mpr (Or.inr le_rfl))⟩).1 (List.replicate (n + 1) k) := by
        simpa [mulMon, List.replicate_succ] using hmp
      exact List.Perm.eq_of_pairwise' ((isSorted_iff_pairwise _).mp (mulMon _ _).2)
        (List.pairwise_replicate.mpr (Or.inr le_rfl)) hperm
    simp only [rawMul, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.map_cons, List.map_nil, Int.one_mul]
    rw [hmul]

theorem pillar2 :
    ∃ (R : CommRingOn InfPoly) (T : TopologicalRingOn R)
      (M : ValMonoidOn RatVal) (v : ValuationOn R M),
    (∀ U, T.IsNbhdZero U ↔ ∃ n : Nat, ∀ p, infPolyDegGe n p → U p) ∧
    (∀ gens : List InfPoly,
      (∀ g, g ∈ gens → infPolyDegGe 1 g) →
      ∃ k : Nat, ¬ GenIdeal R (univSubring R) gens (infPolyVar k)) ∧
    (∀ p, M.le (v.val p) M.one) ∧
    (∀ k : Nat, ∀ γ : RatVal, M.lt M.zero γ →
      ∃ N : Nat, M.lt (monPow M (v.val (infPolyVar k)) N) γ) ∧
    ¬ IsContinuousVal T v := by
  refine ⟨infPolyRing, infPolyTop, ratValMonoid, infPolyValuation, ?_, ?_, ?_, ?_, ?_⟩
  · intro U; exact Iff.rfl
  · exact infPoly_gens_not_span
  · rintro ⟨p⟩
    change ratValMonoid.le ((maxMonList p).map monWeight) (some 0)
    cases maxMonList p with
    | none => trivial
    | some m => exact monWeight_nonpos m
  · intro k γ hγ
    cases γ with
    | none => exact absurd hγ (by simp [ratValMonoid])
    | some r =>
      rw [infPolyVal_var]
      obtain ⟨N, hN⟩ := exists_nat_gt (-r * ((k : Rat) + 1))
      refine ⟨N, ?_⟩
      rw [monPow_ratVal_some]
      change (N : Rat) * ((-1 : Rat) / ((k : Rat) + 1)) < r
      have hkpos : (0 : Rat) < (k : Rat) + 1 := by positivity
      rw [mul_div_assoc', mul_neg_one, div_lt_iff₀ hkpos]
      linarith
  · intro hcont
    have h0 := (continuousVal_iff_atZero infPolyTop infPolyValuation).mp hcont (some (-1)) trivial
    obtain ⟨n, hn⟩ := h0
    let p := ringPow infPolyRing (infPolyVar n) n
    have hp_deg : infPolyDegGe n p := by
      dsimp only [p]
      rw [infPolyRing_pow_var]
      intro m hm
      change rawCoeff [(⟨List.replicate n n, _⟩, 1)] m ≠ 0 at hm
      by_cases hmeq : m.val = List.replicate n n
      · rw [hmeq, List.length_replicate]
      · exfalso; apply hm
        have hne : List.replicate n n ≠ m.val := Ne.symm hmeq
        simp [rawCoeff, hne]
    have hvp : ratValMonoid.lt (infPolyValuation.val p) (some (-1)) := hn p hp_deg
    have hval_p : infPolyValuation.val p =
        monPow ratValMonoid (infPolyValuation.val (infPolyVar n)) n := by
      dsimp only [p]
      have aux : ∀ m : Nat, infPolyValuation.val (ringPow infPolyRing (infPolyVar n) m) =
          monPow ratValMonoid (infPolyValuation.val (infPolyVar n)) m := by
        intro m
        induction m with
        | zero => exact infPolyValuation.map_one
        | succ m ihm => simp only [ringPow, monPow, infPolyValuation.map_mul, ihm]
      exact aux n
    rw [hval_p, infPolyVal_var, monPow_ratVal_some] at hvp
    change (n : Rat) * ((-1 : Rat) / ((n : Rat) + 1)) < -1 at hvp
    have hnpos : (0 : Rat) < (n : Rat) + 1 := by positivity
    rw [mul_div_assoc', mul_neg_one, div_lt_iff₀ hnpos] at hvp
    linarith

end Pillar2

/-! ## Section 5: Pillar 3 (Archimedean ℚ Has No Open Subring of Definition) -/

section Pillar3

def ratCommRing : CommRingOn Rat where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg_cancel := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib

def ratArchTop : TopologicalRingOn ratCommRing where
  IsNbhdZero := ratArchNbhd
  nbhd_univ := ⟨1, one_pos, fun _ _ => trivial⟩
  nbhd_zero := fun _ ⟨ε, hε, hU⟩ => hU 0 ⟨by linarith, hε⟩
  nbhd_upward := fun _ _ ⟨ε, hε, hU⟩ h => ⟨ε, hε, fun q hq => h q (hU q hq)⟩
  nbhd_inter := fun _ _ ⟨ε₁, h1, hU⟩ ⟨ε₂, h2, hV⟩ =>
    ⟨min ε₁ ε₂, lt_min h1 h2, fun q ⟨hq1, hq2⟩ =>
      ⟨hU q ⟨by linarith [min_le_left ε₁ ε₂], by linarith [min_le_left ε₁ ε₂]⟩,
       hV q ⟨by linarith [min_le_right ε₁ ε₂], by linarith [min_le_right ε₁ ε₂]⟩⟩⟩
  nbhd_add := fun _ ⟨ε, hε, hU⟩ =>
    ⟨fun q => -(ε / 2) < q ∧ q < ε / 2, ⟨ε / 2, by linarith, fun _ h => h⟩,
      fun _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => hU _ ⟨by dsimp [ratCommRing]; linarith, by dsimp [ratCommRing]; linarith⟩⟩
  nbhd_neg := fun _ ⟨ε, hε, hU⟩ =>
    ⟨fun q => -ε < q ∧ q < ε, ⟨ε, hε, fun _ h => h⟩,
      fun _ ⟨hx1, hx2⟩ => hU _ ⟨by dsimp [ratCommRing]; linarith, by dsimp [ratCommRing]; linarith⟩⟩
  nbhd_mul := fun _ ⟨ε, hε, hU⟩ =>
    let δ := min (ε / 2) 1
    ⟨fun q => -δ < q ∧ q < δ, ⟨δ, lt_min (by linarith) one_pos, fun _ h => h⟩,
      fun x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩ => by
        apply hU
        have hδ1 : δ ≤ ε / 2 := min_le_left _ _
        have hδ2 : δ ≤ 1 := min_le_right _ _
        have hax : |x| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hay : |y| < ε / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
        have hxy : |x * y| < ε := by
          rw [abs_mul]
          nlinarith [abs_nonneg x, abs_nonneg y]
        exact abs_lt.mp hxy⟩
  nbhd_smul := fun a _ ⟨ε, hε, hU⟩ =>
    let δ := ε / (|a| + 1)
    ⟨fun q => -δ < q ∧ q < δ, ⟨δ, div_pos hε (by positivity), fun _ h => h⟩,
      fun x ⟨hx1, hx2⟩ => by
        apply hU
        have ha1 : (0 : Rat) < |a| + 1 := by positivity
        have hax : |x| < ε / (|a| + 1) := abs_lt.mpr ⟨hx1, hx2⟩
        have hprod : |a * x| < ε := by
          rw [abs_mul]
          calc
            |a| * |x| ≤ (|a| + 1) * |x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg x)
            _ < (|a| + 1) * (ε / (|a| + 1)) := mul_lt_mul_of_pos_left hax ha1
            _ = ε := mul_div_cancel₀ ε (ne_of_gt ha1)
        exact abs_lt.mp hprod⟩

lemma subring_nat_mem (A₀ : SubringOn ratCommRing) (n : Nat) : A₀.mem (n : Rat) := by
  induction n with
  | zero => exact A₀.zero_mem
  | succ n ih =>
    have heq : ((n + 1 : Nat) : Rat) = ratCommRing.add (n : Rat) ratCommRing.one := by
      simp [ratCommRing]
    rw [heq]
    exact A₀.add_mem ih A₀.one_mem

lemma ratArch_open_subring_eq_univ (A₀ : SubringOn ratCommRing)
    (hopen : ratArchTop.IsNbhdZero A₀.mem) (q : Rat) : A₀.mem q := by
  obtain ⟨ε, hε, hball⟩ := hopen
  obtain ⟨n, hn⟩ := exists_nat_gt (|q| / ε)
  have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have hn_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := by positivity
  have hqn : -(ε : Rat) < q / ((n + 1 : Nat) : Rat) ∧ q / ((n + 1 : Nat) : Rat) < ε := by
    apply abs_lt.mp
    rw [abs_div, abs_of_pos hn_pos]
    rw [div_lt_iff₀ hn_pos]
    have h1 : |q| / ε < ((n + 1 : Nat) : Rat) := by
      have : (n : Rat) < ((n + 1 : Nat) : Rat) := by simp
      linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  have hmem := hball (q / ((n + 1 : Nat) : Rat)) hqn
  have hprod := A₀.mul_mem (subring_nat_mem A₀ (n + 1)) hmem
  have hne : ((n + 1 : Nat) : Rat) ≠ 0 := ne_of_gt hn_pos
  have heq : ratCommRing.mul ((n + 1 : Nat) : Rat) (q / ((n + 1 : Nat) : Rat)) = q := by
    change ((n + 1 : Nat) : Rat) * (q / ((n + 1 : Nat) : Rat)) = q
    exact mul_div_cancel₀ q hne
  rwa [heq] at hprod

lemma val_nat_le_one {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn ratCommRing M) (n : Nat) :
    M.le (v.val (n : Rat)) M.one := by
  induction n with
  | zero =>
    change M.le (v.val ratCommRing.zero) M.one
    rw [v.map_zero]
    exact (M.lt_iff M.zero M.one).mp M.zero_lt_one |>.1
  | succ n ih =>
    have heq : ((n + 1 : Nat) : Rat) = ratCommRing.add (n : Rat) ratCommRing.one := by
      simp [ratCommRing]
    rw [heq]
    rcases v.map_add_le (n : Rat) ratCommRing.one with h | h
    · exact M.le_trans h ih
    · rwa [v.map_one] at h

theorem pillar3 :
    ∃ (R : CommRingOn Rat) (T : TopologicalRingOn R),
      R.zero = 0 ∧ R.one = 1 ∧ R.add = (· + ·) ∧ R.mul = (· * ·) ∧
      R.neg = (- ·) ∧
      (∀ U, T.IsNbhdZero U ↔ ratArchNbhd U) ∧
      (∀ A₀ : SubringOn R, T.IsNbhdZero A₀.mem → ∀ q : Rat, A₀.mem q) ∧
      (HuberRingOn R T → False) ∧
      (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
        ¬ IsContinuousVal T v) := by
  refine ⟨ratCommRing, ratArchTop, rfl, rfl, rfl, rfl, rfl,
    fun _ => Iff.rfl, ratArch_open_subring_eq_univ, ?_, ?_⟩
  · intro H
    have hA0 : ∀ q : Rat, H.A₀.mem q := ratArch_open_subring_eq_univ H.A₀ H.A₀_open
    by_cases hzero : ∀ g, g ∈ H.gens → g = 0
    · have hI1 : ∀ x, IdealPow ratCommRing H.A₀ (GenIdeal ratCommRing H.A₀ H.gens) 1 x → x = 0 := by
        intro x hx
        have hgen : ∀ y, GenIdeal ratCommRing H.A₀ H.gens y → y = 0 := by
          intro y hy
          induction hy with
          | zero => rfl
          | term a g _ hg => simp [ratCommRing, hzero g hg]
          | add _ _ ih1 ih2 => simp [ratCommRing, ih1, ih2]
          | neg _ ih => simp [ratCommRing, ih]
        induction hx with
        | zero => rfl
        | mul_mem hg _ => simp [ratCommRing, hgen _ hg]
        | add_mem _ _ ih1 ih2 => simp [ratCommRing, ih1, ih2]
        | neg_mem _ ih => simp [ratCommRing, ih]
      have hnbhd : ratArchTop.IsNbhdZero (fun x => x = 0) :=
        (H.basis_iff (fun x => x = 0)).mpr ⟨1, hI1⟩
      obtain ⟨ε, hε, hball⟩ := hnbhd
      have := hball (ε / 2) ⟨by linarith, by linarith⟩
      linarith
    · push Not at hzero
      obtain ⟨g, hg, hg0⟩ := hzero
      have h1I : GenIdeal ratCommRing H.A₀ H.gens 1 := by
        have heq : (1 : Rat) = ratCommRing.mul g⁻¹ g := by
          change 1 = g⁻¹ * g
          exact (inv_mul_cancel₀ hg0).symm
        rw [heq]
        exact GenIdeal.term g⁻¹ g (hA0 g⁻¹) hg
      have h1Pow : ∀ n : Nat, IdealPow ratCommRing H.A₀ (GenIdeal ratCommRing H.A₀ H.gens) n 1 := by
        intro n
        have hpow1 : ∀ k : Nat, ringPow ratCommRing 1 k = 1 := fun k => by
          induction k with
          | zero => rfl
          | succ k ih =>
            simp only [ringPow]
            rw [ih]
            change (1 : Rat) * 1 = 1
            norm_num
        rw [← hpow1 n]
        exact ringPow_mem_idealPow ratCommRing H.A₀ H.gens h1I n
      have hnbhd : ratArchTop.IsNbhdZero (fun q => -1 < q ∧ q < 1) :=
        ⟨1, one_pos, fun _ h => h⟩
      obtain ⟨n, hn⟩ := (H.basis_iff _).mp hnbhd
      have := hn 1 (h1Pow n)
      linarith
  · intro Γ M v hcont
    have h0 := (continuousVal_iff_atZero ratArchTop v).mp hcont M.one M.zero_lt_one
    obtain ⟨ε, hε, hball⟩ := h0
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hn_pos : (0 : Rat) < ((n + 1 : Nat) : Rat) := by positivity
    have hinv_ball : -ε < 1 / ((n + 1 : Nat) : Rat) ∧ 1 / ((n + 1 : Nat) : Rat) < ε := by
      have hpos : (0 : Rat) < 1 / ((n + 1 : Nat) : Rat) := by positivity
      refine ⟨by linarith, ?_⟩
      rw [div_lt_iff₀ hn_pos]
      have h1 : 1 / ε < ((n + 1 : Nat) : Rat) := by
        have : (n : Rat) < ((n + 1 : Nat) : Rat) := by simp
        linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    have hlt := hball (1 / ((n + 1 : Nat) : Rat)) hinv_ball
    have hprod : ratCommRing.mul ((n + 1 : Nat) : Rat) (1 / ((n + 1 : Nat) : Rat)) =
        ratCommRing.one := by
      change ((n + 1 : Nat) : Rat) * (1 / ((n + 1 : Nat) : Rat)) = 1
      exact mul_div_cancel₀ 1 (ne_of_gt hn_pos)
    have hv1 : M.one = M.mul (v.val ((n + 1 : Nat) : Rat)) (v.val (1 / ((n + 1 : Nat) : Rat))) := by
      rw [← v.map_mul, hprod, v.map_one]
    have hle := mon_mul_le_mul M (val_nat_le_one M v (n + 1)) (M.le_refl (v.val (1 / ((n + 1 : Nat) : Rat))))
    rw [M.one_mul, ← hv1] at hle
    exact mon_not_lt_of_le M hle hlt

end Pillar3

/-! ## Section 6: Pillar 4 (Rational Subsets, Rational Localization, and Dyadic Tate Benchmark) -/

section Pillar4a

lemma genIdeal_univ_mul_mem {α : Type} (R : CommRingOn α) (ts₁ ts₂ : List α)
    {x y : α} (hx : GenIdeal R (univSubring R) ts₁ x)
    (hy : GenIdeal R (univSubring R) ts₂ y) :
    GenIdeal R (univSubring R) (listProd R ts₁ ts₂) (R.mul x y) := by
  induction hx with
  | zero => rw [zero_mul]; exact GenIdeal.zero
  | @term a t₁ _ ht₁ =>
    induction hy with
    | zero => rw [mul_zero]; exact GenIdeal.zero
    | @term b t₂ _ ht₂ =>
      have heq : R.mul (R.mul a t₁) (R.mul b t₂) = R.mul (R.mul a b) (R.mul t₁ t₂) := by
        rw [R.mul_assoc, ← R.mul_assoc t₁ b t₂, R.mul_comm t₁ b, R.mul_assoc b t₁ t₂, ← R.mul_assoc]
      rw [heq]
      apply GenIdeal.term (R.mul a b) (R.mul t₁ t₂) trivial
      simp only [listProd, List.mem_flatMap, List.mem_map]
      exact ⟨t₁, ht₁, t₂, ht₂, rfl⟩
    | add _ _ ih1 ih2 => rw [R.left_distrib]; exact GenIdeal.add ih1 ih2
    | neg _ ih => rw [mul_neg]; exact GenIdeal.neg ih
  | add _ _ ih1 ih2 => rw [right_distrib]; exact GenIdeal.add ih1 ih2
  | neg _ ih => rw [neg_mul]; exact GenIdeal.neg ih

lemma idealProd_genIdeal_univ_subset {α : Type} (R : CommRingOn α) (ts₁ ts₂ : List α)
    {I₁ I₂ : α → Prop}
    (h1 : ∀ x, I₁ x → GenIdeal R (univSubring R) ts₁ x)
    (h2 : ∀ y, I₂ y → GenIdeal R (univSubring R) ts₂ y)
    {z : α} (hz : IdealProd R I₁ I₂ z) :
    GenIdeal R (univSubring R) (listProd R ts₁ ts₂) z := by
  induction hz with
  | zero => exact GenIdeal.zero
  | mul_mem hx hy => exact genIdeal_univ_mul_mem R ts₁ ts₂ (h1 _ hx) (h2 _ hy)
  | add_mem _ _ ih1 ih2 => exact GenIdeal.add ih1 ih2
  | neg_mem _ ih => exact GenIdeal.neg ih

theorem pillar4a :
    ∀ {α : Type} (R : CommRingOn α) (T : TopologicalRingOn R)
      (_H : HuberRingOn R T) (Aplus : SubringOn R)
      (ts₁ ts₂ : List α) (s₁ s₂ : α),
      s₁ ∈ ts₁ → s₂ ∈ ts₂ →
      T.IsNbhdZero (GenIdeal R (univSubring R) ts₁) →
      T.IsNbhdZero (GenIdeal R (univSubring R) ts₂) →
      T.IsNbhdZero (GenIdeal R (univSubring R) (listProd R ts₁ ts₂)) ∧
      (∀ {Γ : Type} (M : ValMonoidOn Γ) (v : ValuationOn R M),
        (InRationalSubset T Aplus ts₁ s₁ v ∧ InRationalSubset T Aplus ts₂ s₂ v) ↔
        InRationalSubset T Aplus (listProd R ts₁ ts₂) (R.mul s₁ s₂) v) := by
  intro α R T H Aplus ts₁ ts₂ s₁ s₂ hs₁ hs₂ h1 h2
  refine ⟨?_, ?_⟩
  · obtain ⟨n₁, hn1⟩ := (H.basis_iff _).mp h1
    obtain ⟨n₂, hn2⟩ := (H.basis_iff _).mp h2
    apply (H.basis_iff _).mpr
    refine ⟨n₁ + n₂, fun z hz => ?_⟩
    exact idealProd_genIdeal_univ_subset R ts₁ ts₂ hn1 hn2
      (idealPow_add_subset R H.A₀ H.gens n₁ n₂ hz)
  · intro Γ M v
    constructor
    · rintro ⟨⟨hspa, hs1pos, hts1⟩, ⟨_, hs2pos, hts2⟩⟩
      refine ⟨hspa, ?_, ?_⟩
      · rw [v.map_mul]
        have := M.mul_lt_mul_of_pos_left hs1pos hs2pos
        rwa [mon_mul_zero] at this
      · intro t ht
        simp only [listProd, List.mem_flatMap, List.mem_map] at ht
        obtain ⟨t₁, ht1, t₂, ht2, rfl⟩ := ht
        rw [v.map_mul, v.map_mul]
        exact mon_mul_le_mul M (hts1 t₁ ht1) (hts2 t₂ ht2)
    · rintro ⟨hspa, hs12pos, hts12⟩
      rw [v.map_mul] at hs12pos
      have hs1pos : M.lt M.zero (v.val s₁) := mon_pos_of_mul_pos M hs12pos
      have hs2pos : M.lt M.zero (v.val s₂) := by
        rw [M.mul_comm] at hs12pos
        exact mon_pos_of_mul_pos M hs12pos
      refine ⟨⟨hspa, hs1pos, fun t₁ ht1 => ?_⟩, ⟨hspa, hs2pos, fun t₂ ht2 => ?_⟩⟩
      · have hmem : R.mul t₁ s₂ ∈ listProd R ts₁ ts₂ := by
          simp only [listProd, List.mem_flatMap, List.mem_map]
          exact ⟨t₁, ht1, s₂, hs₂, rfl⟩
        have hle := hts12 _ hmem
        rw [v.map_mul, v.map_mul] at hle
        exact mon_le_of_mul_le_mul_right M hs2pos hle
      · have hmem : R.mul s₁ t₂ ∈ listProd R ts₁ ts₂ := by
          simp only [listProd, List.mem_flatMap, List.mem_map]
          exact ⟨s₁, hs₁, t₂, ht2, rfl⟩
        have hle := hts12 _ hmem
        rw [v.map_mul, v.map_mul, M.mul_comm (v.val s₁), M.mul_comm (v.val s₁)] at hle
        exact mon_le_of_mul_le_mul_right M hs1pos hle

end Pillar4a

section Pillar4b

lemma list_map_lift {α β : Type} (f : α → β) (gs : List α) (L' : List β)
    (hL' : ∀ y, y ∈ L' → y ∈ gs.map f) :
    ∃ L : List α, L.length = L'.length ∧ (∀ x, x ∈ L → x ∈ gs) ∧ L.map f = L' := by
  induction L' with
  | nil => exact ⟨[], rfl, fun _ h => by simp at h, rfl⟩
  | cons y ys ih =>
    have hy := hL' y (by simp)
    rw [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨L, hlen, hsub, hmap⟩ := ih (fun z hz => hL' z (by simp [hz]))
    refine ⟨x :: L, by simp [hlen], ?_, by simp [hmap]⟩
    intro z hz
    simp only [List.mem_cons] at hz
    exact hz.elim (fun heq => heq ▸ hx) (hsub z)

lemma hom_genIdeal {α β : Type} {R : CommRingOn α} {S : CommRingOn β}
    (ι : RingHomOn R S) (A₀ : SubringOn R) (ws : List β) (gens : List α)
    {x : α} (hx : GenIdeal R A₀ gens x) :
    GenIdeal S (adjoinSubring ι A₀ ws) (gens.map ι.toFun) (ι.toFun x) := by
  induction hx with
  | zero => rw [ι.map_zero]; exact GenIdeal.zero
  | term a g ha hg =>
    rw [ι.map_mul]
    exact GenIdeal.term (ι.toFun a) (ι.toFun g) (AdjoinSubringMem.of_base ha)
      (List.mem_map.mpr ⟨g, hg, rfl⟩)
  | add _ _ ih1 ih2 => rw [ι.map_add]; exact GenIdeal.add ih1 ih2
  | neg _ ih => rw [hom_neg R ι]; exact GenIdeal.neg ih

lemma hom_idealPow {α β : Type} {R : CommRingOn α} {S : CommRingOn β}
    (ι : RingHomOn R S) (A₀ : SubringOn R) (ws : List β) (gens : List α)
    (n : Nat) {x : α} (hx : IdealPow R A₀ (GenIdeal R A₀ gens) n x) :
    IdealPow S (adjoinSubring ι A₀ ws) (GenIdeal S (adjoinSubring ι A₀ ws) (gens.map ι.toFun)) n
      (ι.toFun x) := by
  induction n generalizing x with
  | zero => exact AdjoinSubringMem.of_base hx
  | succ n ih =>
    induction hx with
    | zero => rw [ι.map_zero]; exact IdealProd.zero
    | mul_mem hg hy =>
      rw [ι.map_mul]
      exact IdealProd.mul_mem (hom_genIdeal ι A₀ ws gens hg) (ih hy)
    | add_mem _ _ ih1 ih2 => rw [ι.map_add]; exact IdealProd.add_mem ih1 ih2
    | neg_mem _ ih1 => rw [hom_neg R ι]; exact IdealProd.neg_mem ih1

theorem pillar4b :
    ∀ {α β : Type} (R : CommRingOn α) (S : CommRingOn β)
      (T : TopologicalRingOn R) (H : HuberRingOn R T)
      (ι : RingHomOn R S) (ws : List β),
      (∀ x : β, ∃ n : Nat, ∀ y : α,
        IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) n y →
        (adjoinSubring ι H.A₀ ws).mem (S.mul (ι.toFun y) x)) →
      ∃ (T_S : TopologicalRingOn S) (H_S : HuberRingOn S T_S),
        H_S.A₀ = adjoinSubring ι H.A₀ ws ∧
        H_S.gens = H.gens.map ι.toFun ∧
        IsContinuousHom T T_S ι := by
  intro α β R S T H ι ws hloc
  let B₀ := adjoinSubring ι H.A₀ ws
  let gens' := H.gens.map ι.toFun
  let J := GenIdeal S B₀ gens'
  have hgens' : ∀ g', g' ∈ gens' → B₀.mem g' := by
    intro g' hg'
    rw [List.mem_map] at hg'
    obtain ⟨g, hg, rfl⟩ := hg'
    exact AdjoinSubringMem.of_base (H.gens_mem g hg)
  let T_S : TopologicalRingOn S :=
    { IsNbhdZero := fun U => ∃ n : Nat, ∀ x, IdealPow S B₀ J n x → U x
      nbhd_univ := ⟨0, fun _ _ => trivial⟩
      nbhd_zero := fun _ ⟨n, hn⟩ => hn _ (idealPow_zero S B₀ gens' n)
      nbhd_upward := fun _ _ ⟨n, hn⟩ huv => ⟨n, fun x hx => huv x (hn x hx)⟩
      nbhd_inter := fun _ _ ⟨n₁, h1⟩ ⟨n₂, h2⟩ =>
        ⟨max n₁ n₂, fun x hx =>
          ⟨h1 x (idealPow_mono S B₀ gens' hgens' (le_max_left _ _) hx),
           h2 x (idealPow_mono S B₀ gens' hgens' (le_max_right _ _) hx)⟩⟩
      nbhd_add := fun _ ⟨n, hn⟩ =>
        ⟨fun x => IdealPow S B₀ J n x, ⟨n, fun _ h => h⟩,
          fun _ _ hx hy => hn _ (idealPow_add S B₀ gens' n hx hy)⟩
      nbhd_neg := fun _ ⟨n, hn⟩ =>
        ⟨fun x => IdealPow S B₀ J n x, ⟨n, fun _ h => h⟩,
          fun _ hx => hn _ (idealPow_neg S B₀ gens' n hx)⟩
      nbhd_mul := fun _ ⟨n, hn⟩ =>
        ⟨fun x => IdealPow S B₀ J n x, ⟨n, fun _ h => h⟩,
          fun x y hx hy => by
            apply hn
            have hcl := idealPow_subset_genMonTerm S B₀ gens' n hx
            apply idealPow_mono S B₀ gens' hgens' (le_refl n)
            have hsmul : ∀ z, IdealPow S B₀ J n z → IdealPow S B₀ J n (S.mul z y) := by
              intro z hz
              rw [S.mul_comm]
              exact idealPow_smul S B₀ gens' n (idealPow_mem_subring S B₀ gens' hgens' n hy) hz
            exact hsmul x hx⟩
      nbhd_smul := fun a _ ⟨n, hn⟩ => by
        obtain ⟨m, hm⟩ := hloc a
        refine ⟨fun z => IdealPow S B₀ J (n + m) z, ⟨n + m, fun _ h => h⟩, fun z hz => ?_⟩
        apply hn
        have hcl := idealPow_subset_genMonTerm S B₀ gens' (n + m) hz
        clear hz
        induction hcl with
        | zero => rw [mul_zero]; exact idealPow_zero S B₀ gens' n
        | of h =>
          rcases h with ⟨L', b, hlen, hL', hb, rfl⟩
          obtain ⟨L, hLlen, hLmem, hLmap⟩ := list_map_lift ι.toFun H.gens L' hL'
          let L₁ := L.take m
          let L₂ := L.drop m
          have hLsplit : L = L₁ ++ L₂ := (List.take_append_drop m L).symm
          have hL1len : L₁.length = m := by
            rw [List.length_take, Nat.min_eq_left]
            omega
          have hL2len : L₂.length = n := by
            rw [List.length_drop]; omega
          have hL1mem : ∀ g, g ∈ L₁ → g ∈ H.gens := fun g hg => hLmem g (List.mem_of_mem_take hg)
          have hL2mem : ∀ g, g ∈ L₂ → g ∈ H.gens := fun g hg => hLmem g (List.mem_of_mem_drop hg)
          let y := listMul R L₁
          have hyPow : IdealPow R H.A₀ (GenIdeal R H.A₀ H.gens) m y := by
            rw [← hL1len]
            exact listMul_mem_idealPow R H.A₀ H.gens L₁ hL1mem
          have hya : B₀.mem (S.mul (ι.toFun y) a) := hm y hyPow
          have hhom_mul : ∀ l : List α, ι.toFun (listMul R l) = listMul S (l.map ι.toFun) := by
            intro l
            induction l with
            | nil => exact ι.map_one
            | cons g gs ihg => simp [listMul, ι.map_mul, ihg]
          have hL'eq : listMul S L' = S.mul (ι.toFun y) (listMul S (L₂.map ι.toFun)) := by
            rw [← hLmap, hLsplit, List.map_append, listMul_append, hhom_mul L₁]
          have hprod : S.mul a (S.mul (listMul S L') b) =
              S.mul (S.mul (S.mul (ι.toFun y) a) b) (listMul S (L₂.map ι.toFun)) := by
            rw [hL'eq]
            calc
              S.mul a (S.mul (S.mul (ι.toFun y) (listMul S (L₂.map ι.toFun))) b)
                  = S.mul (S.mul a (ι.toFun y)) (S.mul (listMul S (L₂.map ι.toFun)) b) := by
                    simp only [S.mul_assoc]
              _ = S.mul (S.mul (ι.toFun y) a) (S.mul b (listMul S (L₂.map ι.toFun))) := by
                    rw [S.mul_comm a (ι.toFun y), S.mul_comm (listMul S (L₂.map ι.toFun)) b]
              _ = S.mul (S.mul (S.mul (ι.toFun y) a) b) (listMul S (L₂.map ι.toFun)) := by
                    rw [← S.mul_assoc]
          rw [hprod]
          have hcoef : B₀.mem (S.mul (S.mul (ι.toFun y) a) b) := B₀.mul_mem hya hb
          have hL2pow : IdealPow S B₀ J n (listMul S (L₂.map ι.toFun)) := by
            have hlen2 : (L₂.map ι.toFun).length = n := by simp [hL2len]
            rw [← hlen2]
            exact listMul_mem_idealPow S B₀ gens' (L₂.map ι.toFun) (fun g' hg' => by
              rw [List.mem_map] at hg'
              obtain ⟨g, hg, rfl⟩ := hg'
              exact List.mem_map.mpr ⟨g, hL2mem g hg, rfl⟩)
          exact idealPow_smul S B₀ gens' n hcoef hL2pow
        | add _ _ ih1 ih2 => rw [S.left_distrib]; exact idealPow_add S B₀ gens' n ih1 ih2
        | neg _ ih => rw [mul_neg]; exact idealPow_neg S B₀ gens' n ih }
  let H_S : HuberRingOn S T_S :=
    { A₀ := B₀
      A₀_open := ⟨0, fun _ hx => hx⟩
      gens := gens'
      gens_mem := hgens'
      basis_iff := fun _ => Iff.rfl }
  refine ⟨T_S, H_S, rfl, rfl, ?_⟩
  intro U ⟨n, hn⟩
  apply (H.basis_iff _).mpr
  refine ⟨n, fun a ha => hn _ (hom_idealPow ι H.A₀ ws H.gens n ha)⟩

end Pillar4b

section Pillar4c

lemma dyadicRel_symm {x y : Int × Nat} (h : dyadicRel x y) : dyadicRel y x := h.symm

lemma dyadicRel_trans {x y z : Int × Nat} (hxy : dyadicRel x y) (hyz : dyadicRel y z) :
    dyadicRel x z := by
  unfold dyadicRel at hxy hyz ⊢
  have h1 : (x.1 * (2 : Int) ^ z.2) * (2 : Int) ^ y.2 =
      (z.1 * (2 : Int) ^ x.2) * (2 : Int) ^ y.2 := by
    calc
      (x.1 * (2 : Int) ^ z.2) * (2 : Int) ^ y.2
          = (x.1 * (2 : Int) ^ y.2) * (2 : Int) ^ z.2 := by ring
      _ = (y.1 * (2 : Int) ^ x.2) * (2 : Int) ^ z.2 := by rw [hxy]
      _ = (y.1 * (2 : Int) ^ z.2) * (2 : Int) ^ x.2 := by ring
      _ = (z.1 * (2 : Int) ^ y.2) * (2 : Int) ^ x.2 := by rw [hyz]
      _ = (z.1 * (2 : Int) ^ x.2) * (2 : Int) ^ y.2 := by ring
  exact Int.eq_of_mul_eq_mul_right (by positivity) h1

def dyadicAddRaw (x y : Int × Nat) : Int × Nat :=
  (x.1 * (2 : Int) ^ y.2 + y.1 * (2 : Int) ^ x.2, x.2 + y.2)

def dyadicMulRaw (x y : Int × Nat) : Int × Nat :=
  (x.1 * y.1, x.2 + y.2)

def dyadicNegRaw (x : Int × Nat) : Int × Nat :=
  (-x.1, x.2)

def dyadicRing : CommRingOn OMA.S_mo_285181.Dyadic where
  zero := Quot.mk dyadicRel (0, 0)
  one := Quot.mk dyadicRel (1, 0)
  add := Quot.lift₂ (r := dyadicRel) (s := dyadicRel) (fun x y => Quot.mk dyadicRel (dyadicAddRaw x y))
    (fun x y₁ y₂ h => Quot.sound (by
      unfold dyadicRel at h ⊢
      unfold dyadicAddRaw
      calc
        (x.1 * 2 ^ y₁.2 + y₁.1 * 2 ^ x.2) * 2 ^ (x.2 + y₂.2)
            = x.1 * 2 ^ y₁.2 * 2 ^ x.2 * 2 ^ y₂.2 + (y₁.1 * 2 ^ y₂.2) * 2 ^ x.2 * 2 ^ x.2 := by
              rw [pow_add]; ring
        _ = x.1 * 2 ^ y₁.2 * 2 ^ x.2 * 2 ^ y₂.2 + (y₂.1 * 2 ^ y₁.2) * 2 ^ x.2 * 2 ^ x.2 := by rw [h]
        _ = (x.1 * 2 ^ y₂.2 + y₂.1 * 2 ^ x.2) * 2 ^ (x.2 + y₁.2) := by rw [pow_add]; ring))
    (fun x₁ x₂ y h => Quot.sound (by
      unfold dyadicRel at h ⊢
      unfold dyadicAddRaw
      calc
        (x₁.1 * 2 ^ y.2 + y.1 * 2 ^ x₁.2) * 2 ^ (x₂.2 + y.2)
            = (x₁.1 * 2 ^ x₂.2) * 2 ^ y.2 * 2 ^ y.2 + y.1 * 2 ^ x₁.2 * 2 ^ x₂.2 * 2 ^ y.2 := by
              rw [pow_add]; ring
        _ = (x₂.1 * 2 ^ x₁.2) * 2 ^ y.2 * 2 ^ y.2 + y.1 * 2 ^ x₁.2 * 2 ^ x₂.2 * 2 ^ y.2 := by rw [h]
        _ = (x₂.1 * 2 ^ y.2 + y.1 * 2 ^ x₂.2) * 2 ^ (x₁.2 + y.2) := by rw [pow_add]; ring))
  mul := Quot.lift₂ (r := dyadicRel) (s := dyadicRel) (fun x y => Quot.mk dyadicRel (dyadicMulRaw x y))
    (fun x y₁ y₂ h => Quot.sound (by
      unfold dyadicRel at h ⊢
      unfold dyadicMulRaw
      calc
        x.1 * y₁.1 * 2 ^ (x.2 + y₂.2) = x.1 * (y₁.1 * 2 ^ y₂.2) * 2 ^ x.2 := by rw [pow_add]; ring
        _ = x.1 * (y₂.1 * 2 ^ y₁.2) * 2 ^ x.2 := by rw [h]
        _ = x.1 * y₂.1 * 2 ^ (x.2 + y₁.2) := by rw [pow_add]; ring))
    (fun x₁ x₂ y h => Quot.sound (by
      unfold dyadicRel at h ⊢
      unfold dyadicMulRaw
      calc
        x₁.1 * y.1 * 2 ^ (x₂.2 + y.2) = (x₁.1 * 2 ^ x₂.2) * y.1 * 2 ^ y.2 := by rw [pow_add]; ring
        _ = (x₂.1 * 2 ^ x₁.2) * y.1 * 2 ^ y.2 := by rw [h]
        _ = x₂.1 * y.1 * 2 ^ (x₁.2 + y.2) := by rw [pow_add]; ring))
  neg := Quot.lift (r := dyadicRel) (fun x => Quot.mk dyadicRel (dyadicNegRaw x))
    (fun x y h => Quot.sound (by
      unfold dyadicRel at h ⊢
      unfold dyadicNegRaw
      linarith))
  add_assoc := by
    rintro ⟨a, ka⟩ ⟨b, kb⟩ ⟨c, kc⟩
    apply Quot.sound
    unfold dyadicRel dyadicAddRaw
    simp only [pow_add]
    ring
  add_comm := by
    rintro ⟨a, ka⟩ ⟨b, kb⟩
    apply Quot.sound
    unfold dyadicRel dyadicAddRaw
    simp only [pow_add]
    ring
  zero_add := by
    rintro ⟨a, ka⟩
    apply Quot.sound
    unfold dyadicRel dyadicAddRaw
    simp only [pow_add, pow_zero]
    ring
  add_neg_cancel := by
    rintro ⟨a, ka⟩
    apply Quot.sound
    unfold dyadicRel dyadicAddRaw dyadicNegRaw
    simp only [pow_add, pow_zero]
    ring
  mul_assoc := by
    rintro ⟨a, ka⟩ ⟨b, kb⟩ ⟨c, kc⟩
    apply Quot.sound
    unfold dyadicRel dyadicMulRaw
    simp only [pow_add]
    ring
  mul_comm := by
    rintro ⟨a, ka⟩ ⟨b, kb⟩
    apply Quot.sound
    unfold dyadicRel dyadicMulRaw
    simp only [pow_add]
    ring
  one_mul := by
    rintro ⟨a, ka⟩
    apply Quot.sound
    unfold dyadicRel dyadicMulRaw
    simp only [pow_add, pow_zero]
    ring
  left_distrib := by
    rintro ⟨a, ka⟩ ⟨b, kb⟩ ⟨c, kc⟩
    apply Quot.sound
    unfold dyadicRel dyadicAddRaw dyadicMulRaw
    simp only [pow_add]
    ring

def dyadicA0 : SubringOn dyadicRing where
  mem x := ∃ a : Int, x = dyadicOfInt a
  zero_mem := ⟨0, rfl⟩
  one_mem := ⟨1, rfl⟩
  add_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a + b, Quot.sound ?_⟩
    unfold dyadicRel dyadicAddRaw
    simp
  mul_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a * b, Quot.sound ?_⟩
    unfold dyadicRel dyadicMulRaw
    simp
  neg_mem := by
    rintro _ ⟨a, rfl⟩
    refine ⟨-a, Quot.sound ?_⟩
    unfold dyadicRel dyadicNegRaw
    simp

lemma dyadicOfInt_add (a b : Int) :
    dyadicRing.add (dyadicOfInt a) (dyadicOfInt b) = dyadicOfInt (a + b) :=
  Quot.sound (by unfold dyadicRel dyadicAddRaw; simp)

lemma dyadicOfInt_mul (a b : Int) :
    dyadicRing.mul (dyadicOfInt a) (dyadicOfInt b) = dyadicOfInt (a * b) :=
  Quot.sound (by unfold dyadicRel dyadicMulRaw; simp)

lemma dyadicOfInt_neg (a : Int) :
    dyadicRing.neg (dyadicOfInt a) = dyadicOfInt (-a) :=
  Quot.sound (by unfold dyadicRel dyadicNegRaw; simp)

lemma dyadic_idealPow_mem_iff (n : Nat) (x : OMA.S_mo_285181.Dyadic) :
    IdealPow dyadicRing dyadicA0 (GenIdeal dyadicRing dyadicA0 [dyadicOfInt 2]) n x ↔
      ∃ a : Int, x = dyadicOfInt (a * (2 : Int) ^ n) := by
  constructor
  · intro hx
    induction n generalizing x with
    | zero =>
      rcases hx with ⟨a, rfl⟩
      exact ⟨a, by simp⟩
    | succ n ih =>
      induction hx with
      | zero => exact ⟨0, by simp; rfl⟩
      | @mul_mem g y hg hy =>
        have hg' : ∃ b : Int, g = dyadicOfInt (b * 2) := by
          clear hy
          induction hg with
          | zero => exact ⟨0, by simp; rfl⟩
          | term a g ha hmem =>
            rcases ha with ⟨b, rfl⟩
            simp only [List.mem_singleton] at hmem
            subst hmem
            exact ⟨b, dyadicOfInt_mul b 2⟩
          | add _ _ ih1 ih2 =>
            obtain ⟨b₁, hb1⟩ := ih1
            obtain ⟨b₂, hb2⟩ := ih2
            exact ⟨b₁ + b₂, by rw [hb1, hb2, dyadicOfInt_add, Int.add_mul]⟩
          | neg _ ih1 =>
            obtain ⟨b, hb⟩ := ih1
            exact ⟨-b, by rw [hb, dyadicOfInt_neg, Int.neg_mul]⟩
        obtain ⟨b, hgb⟩ := hg'
        obtain ⟨a, hya⟩ := ih y hy
        refine ⟨b * a, ?_⟩
        rw [hgb, hya, dyadicOfInt_mul, pow_succ]
        congr 1; ring
      | add_mem _ _ ih1 ih2 =>
        obtain ⟨a₁, h1⟩ := ih1
        obtain ⟨a₂, h2⟩ := ih2
        exact ⟨a₁ + a₂, by rw [h1, h2, dyadicOfInt_add, Int.add_mul]⟩
      | neg_mem _ ih1 =>
        obtain ⟨a, h1⟩ := ih1
        exact ⟨-a, by rw [h1, dyadicOfInt_neg, Int.neg_mul]⟩
  · rintro ⟨a, rfl⟩
    induction n generalizing a with
    | zero => exact ⟨a * (2 : Int) ^ 0, rfl⟩
    | succ n ih =>
      have h2 : GenIdeal dyadicRing dyadicA0 [dyadicOfInt 2] (dyadicOfInt 2) := by
        have hterm := GenIdeal.term dyadicRing.one (dyadicOfInt 2) dyadicA0.one_mem (List.mem_singleton.mpr rfl)
        rwa [dyadicRing.one_mul] at hterm
      have heq : dyadicOfInt (a * (2 : Int) ^ (n + 1)) =
          dyadicRing.mul (dyadicOfInt 2) (dyadicOfInt (a * (2 : Int) ^ n)) := by
        rw [dyadicOfInt_mul, pow_succ]
        congr 1; ring
      rw [heq]
      exact IdealProd.mul_mem h2 (ih a)

def dyadicTop : TopologicalRingOn dyadicRing where
  IsNbhdZero U := ∃ n : Nat, ∀ x,
    IdealPow dyadicRing dyadicA0 (GenIdeal dyadicRing dyadicA0 [dyadicOfInt 2]) n x → U x
  nbhd_univ := ⟨0, fun _ _ => trivial⟩
  nbhd_zero := fun _ ⟨n, hn⟩ => hn _ (idealPow_zero dyadicRing dyadicA0 [dyadicOfInt 2] n)
  nbhd_upward := fun _ _ ⟨n, hn⟩ huv => ⟨n, fun x hx => huv x (hn x hx)⟩
  nbhd_inter := fun _ _ ⟨n₁, h1⟩ ⟨n₂, h2⟩ =>
    ⟨max n₁ n₂, fun x hx =>
      ⟨h1 x (idealPow_mono dyadicRing dyadicA0 [dyadicOfInt 2] (fun _ hg => by simp at hg; subst hg; exact ⟨2, rfl⟩) (le_max_left _ _) hx),
       h2 x (idealPow_mono dyadicRing dyadicA0 [dyadicOfInt 2] (fun _ hg => by simp at hg; subst hg; exact ⟨2, rfl⟩) (le_max_right _ _) hx)⟩⟩
  nbhd_add := fun _ ⟨n, hn⟩ =>
    ⟨fun x => IdealPow dyadicRing dyadicA0 (GenIdeal dyadicRing dyadicA0 [dyadicOfInt 2]) n x,
      ⟨n, fun _ h => h⟩,
      fun _ _ hx hy => hn _ (idealPow_add dyadicRing dyadicA0 [dyadicOfInt 2] n hx hy)⟩
  nbhd_neg := fun _ ⟨n, hn⟩ =>
    ⟨fun x => IdealPow dyadicRing dyadicA0 (GenIdeal dyadicRing dyadicA0 [dyadicOfInt 2]) n x,
      ⟨n, fun _ h => h⟩,
      fun _ hx => hn _ (idealPow_neg dyadicRing dyadicA0 [dyadicOfInt 2] n hx)⟩
  nbhd_mul := fun _ ⟨n, hn⟩ =>
    ⟨fun x => IdealPow dyadicRing dyadicA0 (GenIdeal dyadicRing dyadicA0 [dyadicOfInt 2]) n x,
      ⟨n, fun _ h => h⟩,
      fun _ _ hx hy => by
        apply hn
        have hgens : ∀ g, g ∈ [dyadicOfInt 2] → dyadicA0.mem g := by
          intro g hg; simp at hg; subst hg; exact ⟨2, rfl⟩
        rw [dyadicRing.mul_comm]
        exact idealPow_smul dyadicRing dyadicA0 [dyadicOfInt 2] n
          (idealPow_mem_subring dyadicRing dyadicA0 [dyadicOfInt 2] hgens n hy) hx⟩
  nbhd_smul := fun x _ ⟨n, hn⟩ => by
    rcases x with ⟨a, k⟩
    refine ⟨fun y => IdealPow dyadicRing dyadicA0 (GenIdeal dyadicRing dyadicA0 [dyadicOfInt 2]) (n + k) y,
      ⟨n + k, fun _ h => h⟩, fun y hy => ?_⟩
    apply hn
    obtain ⟨b, rfl⟩ := (dyadic_idealPow_mem_iff (n + k) y).mp hy
    rw [dyadic_idealPow_mem_iff]
    refine ⟨a * b, Quot.sound ?_⟩
    unfold dyadicRel dyadicMulRaw
    simp only [pow_zero, pow_add, Int.mul_one]
    ring

def dyadicHuber : HuberRingOn dyadicRing dyadicTop where
  A₀ := dyadicA0
  A₀_open := ⟨0, fun _ hx => hx⟩
  gens := [dyadicOfInt 2]
  gens_mem := fun g hg => by simp at hg; subst hg; exact ⟨2, rfl⟩
  basis_iff := fun _ => Iff.rfl

def intValMonoid : ValMonoidOn IntVal where
  zero := none
  one := some 0
  mul x y := match x, y with
    | some a, some b => some (a + b)
    | _, _ => none
  le x y := match x, y with
    | none, _ => True
    | some _, none => False
    | some a, some b => a ≤ b
  lt x y := match x, y with
    | none, some _ => True
    | some a, some b => a < b
    | _, none => False
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> simp [Int.add_assoc]
  mul_comm a b := by cases a <;> cases b <;> simp [Int.add_comm]
  one_mul a := by cases a <;> simp
  zero_mul a := by cases a <;> simp
  le_refl a := by cases a <;> simp
  le_trans {a b c} h1 h2 := by
    cases a <;> cases b <;> cases c <;> simp_all; omega
  le_antisymm {a b} h1 h2 := by
    cases a <;> cases b <;> simp_all; omega
  le_total a b := by
    cases a <;> cases b <;> simp [le_total]
  lt_iff a b := by
    cases a <;> cases b <;> simp; omega
  zero_le a := by cases a <;> simp
  zero_lt_one := trivial
  mul_le_mul_left {a b} c h := by
    cases a <;> cases b <;> cases c <;> simp_all
  mul_lt_mul_of_pos_left {a b c} hc h := by
    cases a <;> cases b <;> cases c <;> simp_all

def twoVal : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + twoVal ((n + 1) / 2) else 0

lemma twoVal_mul_two {n : Nat} (hn : n ≠ 0) : twoVal (2 * n) = 1 + twoVal n := by
  have hpos : 2 * n = (2 * n - 1) + 1 := by omega
  rw [hpos]
  conv_lhs => unfold twoVal
  have hev : ((2 * n - 1) + 1) % 2 = 0 := by omega
  have hdiv : ((2 * n - 1) + 1) / 2 = n := by omega
  simp [hev, hdiv]

lemma twoVal_mul_pow_two {n : Nat} (hn : n ≠ 0) (k : Nat) :
    twoVal (n * 2 ^ k) = twoVal n + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (n * 2 ^ k) 2, twoVal_mul_two (by positivity)]
    omega

lemma twoVal_odd {n : Nat} (hn : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => simp at hn
  | succ n =>
    unfold twoVal
    have : (n + 1) % 2 ≠ 0 := by omega
    simp [this]

lemma twoVal_mul {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) :
    twoVal (a * b) = twoVal a + twoVal b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a iha =>
    by_cases ha2 : a % 2 = 0
    · obtain ⟨a', rfl⟩ := Nat.dvd_of_mod_eq_zero ha2
      have ha' : a' ≠ 0 := fun h => ha (by simp [h])
      have hlt : a' < 2 * a' := by omega
      rw [Nat.mul_assoc, twoVal_mul_two (Nat.mul_ne_zero ha' hb),
        twoVal_mul_two ha', iha a' hlt ha' hb]
      omega
    · have ha1 : a % 2 = 1 := by omega
      rw [twoVal_odd ha1, Nat.zero_add]
      induction b using Nat.strong_induction_on with
      | h b ihb =>
        by_cases hb2 : b % 2 = 0
        · obtain ⟨b', rfl⟩ := Nat.dvd_of_mod_eq_zero hb2
          have hb' : b' ≠ 0 := fun h => hb (by simp [h])
          have hlt : b' < 2 * b' := by omega
          have heq : a * (2 * b') = 2 * (a * b') := by ring
          rw [heq, twoVal_mul_two (Nat.mul_ne_zero ha hb'), twoVal_mul_two hb', ihb b' hlt hb']
        · have hb1 : b % 2 = 1 := by omega
          have hab1 : (a * b) % 2 = 1 := by
            rw [Nat.mul_mod, ha1, hb1]
          rw [twoVal_odd hab1, twoVal_odd hb1]

lemma twoVal_pow_dvd {n : Nat} (hn : n ≠ 0) : 2 ^ twoVal n ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn2 : n % 2 = 0
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hn2
      have hm : m ≠ 0 := fun h => hn (by simp [h])
      rw [twoVal_mul_two hm, Nat.add_comm 1, pow_succ']
      exact Nat.mul_dvd_mul_left 2 (ih m (by omega) hm)
    · rw [twoVal_odd (by omega), pow_zero]
      exact Nat.one_dvd n

lemma dvd_pow_le_twoVal {n d : Nat} (hn : n ≠ 0) (hd : 2 ^ d ∣ n) : d ≤ twoVal n := by
  induction d generalizing n with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    have h2 : 2 ∣ n := dvd_trans ⟨2 ^ d, by rw [pow_succ']⟩ hd
    obtain ⟨m, rfl⟩ := h2
    have hm : m ≠ 0 := fun h => hn (by simp [h])
    rw [twoVal_mul_two hm]
    rw [pow_succ'] at hd
    have hdm : 2 ^ d ∣ m := Nat.dvd_of_mul_dvd_mul_left (by omega) hd
    have := ih hm hdm
    omega

def dyadicValRaw (x : Int × Nat) : IntVal :=
  if x.1 = 0 then none
  else some ((x.2 : Int) - (twoVal x.1.natAbs : Int))

lemma dyadicValRaw_wd {x y : Int × Nat} (h : dyadicRel x y) :
    dyadicValRaw x = dyadicValRaw y := by
  unfold dyadicRel at h
  by_cases hx : x.1 = 0
  · have hy : y.1 = 0 := by
      rw [hx, Int.zero_mul] at h
      exact (Int.mul_eq_zero.mp h.symm).resolve_right (by positivity)
    simp [dyadicValRaw, hx, hy]
  · have hy : y.1 ≠ 0 := by
      intro hy0
      rw [hy0, Int.zero_mul] at h
      exact hx ((Int.mul_eq_zero.mp h).resolve_right (by positivity))
    simp only [dyadicValRaw, hx, ↓reduceIte, hy]
    congr 1
    have habs : x.1.natAbs * 2 ^ y.2 = y.1.natAbs * 2 ^ x.2 := by
      have h1 := congrArg Int.natAbs h
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    have htv := congrArg twoVal habs
    rw [twoVal_mul_pow_two (Int.natAbs_ne_zero.mpr hx),
        twoVal_mul_pow_two (Int.natAbs_ne_zero.mpr hy)] at htv
    omega

def dyadicValuation : ValuationOn dyadicRing intValMonoid where
  val := Quot.lift dyadicValRaw (fun _ _ h => dyadicValRaw_wd h)
  map_zero := by simp [dyadicRing, dyadicValRaw]; rfl
  map_one := by simp [dyadicRing, dyadicValRaw, twoVal_odd (n := 1) rfl]; rfl
  map_mul := by
    rintro ⟨a, ka⟩ ⟨b, kb⟩
    change dyadicValRaw (a * b, ka + kb) =
      intValMonoid.mul (dyadicValRaw (a, ka)) (dyadicValRaw (b, kb))
    by_cases ha : a = 0
    · simp [dyadicValRaw, ha, intValMonoid]
    · by_cases hb : b = 0
      · simp [dyadicValRaw, hb, intValMonoid]
      · have hab : a * b ≠ 0 := Int.mul_ne_zero ha hb
        simp only [dyadicValRaw, hab, ↓reduceIte, ha, hb, intValMonoid]
        congr 1
        rw [Int.natAbs_mul, twoVal_mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)]
        omega
  map_add_le := by
    rintro ⟨a, ka⟩ ⟨b, kb⟩
    change intValMonoid.le (dyadicValRaw (a * 2 ^ kb + b * 2 ^ ka, ka + kb))
        (dyadicValRaw (a, ka)) ∨
      intValMonoid.le (dyadicValRaw (a * 2 ^ kb + b * 2 ^ ka, ka + kb))
        (dyadicValRaw (b, kb))
    by_cases hab : a * 2 ^ kb + b * 2 ^ ka = 0
    · left; simp [dyadicValRaw, hab, intValMonoid]
    · by_cases ha : a = 0
      · right
        have hb : b ≠ 0 := fun hb0 => hab (by simp [ha, hb0])
        simp only [dyadicValRaw, hab, ↓reduceIte, hb, intValMonoid]
        have hsum : a * (2 : Int) ^ kb + b * (2 : Int) ^ ka = b * (2 : Int) ^ ka := by
          simp [ha]
        rw [hsum, Int.natAbs_mul, Int.natAbs_pow]
        have h2a : ((2 : Int).natAbs) = 2 := rfl
        rw [h2a, twoVal_mul_pow_two (Int.natAbs_ne_zero.mpr hb)]
        omega
      · by_cases hb : b = 0
        · left
          simp only [dyadicValRaw, hab, ↓reduceIte, ha, intValMonoid]
          have hsum : a * (2 : Int) ^ kb + b * (2 : Int) ^ ka = a * (2 : Int) ^ kb := by
            simp [hb]
          rw [hsum, Int.natAbs_mul, Int.natAbs_pow]
          have h2a : ((2 : Int).natAbs) = 2 := rfl
          rw [h2a, twoVal_mul_pow_two (Int.natAbs_ne_zero.mpr ha)]
          omega
        · let va := twoVal a.natAbs + kb
          let vb := twoVal b.natAbs + ka
          have hdvd_a : ((2 : Int) ^ va) ∣ a * (2 : Int) ^ kb := by
            have h1 := Int.natCast_dvd_natCast.mpr (twoVal_pow_dvd (Int.natAbs_ne_zero.mpr ha))
            rw [Int.natCast_pow] at h1
            have h1' : ((2 : Int) ^ twoVal a.natAbs) ∣ a := Int.dvd_natAbs.mp h1
            rw [pow_add]
            exact mul_dvd_mul h1' (dvd_refl _)
          have hdvd_b : ((2 : Int) ^ vb) ∣ b * (2 : Int) ^ ka := by
            have h1 := Int.natCast_dvd_natCast.mpr (twoVal_pow_dvd (Int.natAbs_ne_zero.mpr hb))
            rw [Int.natCast_pow] at h1
            have h1' : ((2 : Int) ^ twoVal b.natAbs) ∣ b := Int.dvd_natAbs.mp h1
            rw [pow_add]
            exact mul_dvd_mul h1' (dvd_refl _)
          by_cases hle : va ≤ vb
          · left
            simp only [dyadicValRaw, hab, ↓reduceIte, ha, intValMonoid]
            have hdvd_b' : ((2 : Int) ^ va) ∣ b * (2 : Int) ^ ka :=
              dvd_trans (pow_dvd_pow 2 hle) hdvd_b
            have hdvd_sum : ((2 : Int) ^ va) ∣ (a * (2 : Int) ^ kb + b * (2 : Int) ^ ka) :=
              Int.dvd_add hdvd_a hdvd_b'
            have hdvd_nat : 2 ^ va ∣ (a * (2 : Int) ^ kb + b * (2 : Int) ^ ka).natAbs := by
              rw [← Int.natCast_dvd_natCast, Int.natCast_pow]
              exact Int.dvd_natAbs.mpr hdvd_sum
            have hvle := dvd_pow_le_twoVal (Int.natAbs_ne_zero.mpr hab) hdvd_nat
            change (ka : Int) + (kb : Int) - (twoVal (a * 2 ^ kb + b * 2 ^ ka).natAbs : Int) ≤
              (ka : Int) - (twoVal a.natAbs : Int)
            dsimp [va] at hvle
            omega
          · right
            simp only [dyadicValRaw, hab, ↓reduceIte, hb, intValMonoid]
            have hlt : vb ≤ va := by omega
            have hdvd_a' : ((2 : Int) ^ vb) ∣ a * (2 : Int) ^ kb :=
              dvd_trans (pow_dvd_pow 2 hlt) hdvd_a
            have hdvd_sum : ((2 : Int) ^ vb) ∣ (a * (2 : Int) ^ kb + b * (2 : Int) ^ ka) :=
              Int.dvd_add hdvd_a' hdvd_b
            have hdvd_nat : 2 ^ vb ∣ (a * (2 : Int) ^ kb + b * (2 : Int) ^ ka).natAbs := by
              rw [← Int.natCast_dvd_natCast, Int.natCast_pow]
              exact Int.dvd_natAbs.mpr hdvd_sum
            have hvle := dvd_pow_le_twoVal (Int.natAbs_ne_zero.mpr hab) hdvd_nat
            change (ka : Int) + (kb : Int) - (twoVal (a * 2 ^ kb + b * 2 ^ ka).natAbs : Int) ≤
              (kb : Int) - (twoVal b.natAbs : Int)
            dsimp [vb] at hvle
            omega

lemma monPow_intVal_some (z : Int) (n : Nat) :
    monPow intValMonoid (some z) n = some ((n : Int) * z) := by
  induction n with
  | zero => simp [monPow, intValMonoid]
  | succ n ih =>
    simp only [monPow]
    rw [ih]
    simp only [intValMonoid, Int.natCast_add]
    congr 1; ring

theorem pillar4c :
    ∃ (R : CommRingOn OMA.S_mo_285181.Dyadic) (T : TopologicalRingOn R)
      (H : HuberRingOn R T) (M : ValMonoidOn IntVal) (v : ValuationOn R M),
      R.mul (dyadicOfInt 2) dyadicHalf = R.one ∧
      (∀ x, H.A₀.mem x ↔ ∃ a : Int, x = dyadicOfInt a) ∧
      H.gens = [dyadicOfInt 2] ∧
      InSpa T H.A₀ v ∧
      M.lt (v.val (dyadicOfInt 2)) M.one ∧
      M.lt M.one (v.val dyadicHalf) := by
  refine ⟨dyadicRing, dyadicTop, dyadicHuber, intValMonoid, dyadicValuation, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · apply Quot.sound
    unfold dyadicRel dyadicMulRaw
    simp
  · intro x; exact Iff.rfl
  · refine ⟨?_, ?_⟩
    · have hA0 : ∀ a, dyadicHuber.A₀.mem a → intValMonoid.le (dyadicValuation.val a) intValMonoid.one := by
        rintro _ ⟨a, rfl⟩
        by_cases ha : a = 0
        · simp [dyadicOfInt, dyadicValuation, dyadicValRaw, ha, intValMonoid]
        · simp [dyadicOfInt, dyadicValuation, dyadicValRaw, ha, intValMonoid]
      apply (pillar1 dyadicRing dyadicTop dyadicHuber).2.2.2 intValMonoid dyadicValuation hA0
      intro g hg γ hγ
      simp only [dyadicHuber, List.mem_singleton] at hg
      subst hg
      cases γ with
      | none => exact absurd hγ (by simp [intValMonoid])
      | some z =>
        have hv2 : dyadicValuation.val (dyadicOfInt 2) = some (-1) := by
          simp [dyadicValuation, dyadicValRaw, dyadicOfInt, twoVal_mul_two (n := 1) one_ne_zero,
            twoVal_odd (n := 1) rfl]
        rw [hv2]
        refine ⟨z.natAbs + 1, ?_⟩
        rw [monPow_intVal_some]
        change ((z.natAbs + 1 : Nat) : Int) * (-1) < z
        omega
    · rintro _ ⟨a, rfl⟩
      by_cases ha : a = 0
      · simp [dyadicOfInt, dyadicValuation, dyadicValRaw, ha, intValMonoid]
      · simp [dyadicOfInt, dyadicValuation, dyadicValRaw, ha, intValMonoid]
  · change intValMonoid.lt (dyadicValRaw (2, 0)) (some 0)
    simp [dyadicValRaw, twoVal_mul_two (n := 1) one_ne_zero, twoVal_odd (n := 1) rfl]
    change (-1 : Int) < 0; omega
  · change intValMonoid.lt (some 0) (dyadicValRaw (1, 1))
    simp [dyadicValRaw, twoVal_odd (n := 1) rfl]
    change (0 : Int) < 1; omega

end Pillar4c

end OMA.P_mo_285181

theorem OMA.solution : type_of% @OMA.S_mo_285181.main := by
  refine ⟨@OMA.P_mo_285181.pillar1, OMA.P_mo_285181.pillar2, OMA.P_mo_285181.pillar3, ?_⟩
  exact ⟨@OMA.P_mo_285181.pillar4a, @OMA.P_mo_285181.pillar4b, OMA.P_mo_285181.pillar4c⟩
