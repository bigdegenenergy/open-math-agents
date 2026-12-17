import OMAStatements.S_mo_95499
import Mathlib

open OMA.S_mo_95499

namespace OMA.P_mo_95499

def E (b : Bool) : Int := if b then -1 else 1

theorem E_xor (a b : Bool) : E (xor a b) = E a * E b := by
  cases a <;> cases b <;> simp [E]

theorem E_inj {a b : Bool} (h : E a = E b) : a = b := by
  cases a <;> cases b <;> simp_all [E]

theorem finEqAux_iff {α : Type} (eqb : α → α → Bool) (heq : ∀ a b, eqb a b = true ↔ a = b) :
    ∀ (k n : Nat) (h : k ≤ n) (f g : Fin n → α),
      finEqAux eqb k n h f g = true ↔ ∀ i : Fin n, i.val < k → f i = g i
  | 0, n, h, f, g => by simp [finEqAux]
  | k+1, n, h, f, g => by
    rw [finEqAux, Bool.and_eq_true, finEqAux_iff eqb heq k n _ f g, heq]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact h1 i hi
      · have : i = ⟨k, h⟩ := Fin.ext hi
        subst this; exact h2
    · intro H
      exact ⟨fun i hi => H i (by omega), H _ (show k < k + 1 by omega)⟩

theorem feq {α : Type} (eqb : α → α → Bool) (heq : ∀ a b, eqb a b = true ↔ a = b) (n : Nat)
    (f g : Fin n → α) : finEqAux eqb n n (Nat.le_refl n) f g = true ↔ f = g := by
  rw [finEqAux_iff eqb heq]
  exact ⟨fun H => funext fun i => H i i.2, fun H i _ => H ▸ rfl⟩

@[simp] theorem feF (n : Nat) (f g : Fin n → Fin n) :
    finEqAux (fun a b : Fin n => decide (a.val = b.val)) n n (Nat.le_refl n) f g = true ↔ f = g :=
  feq _ (fun a b => by simp [Fin.ext_iff]) n f g

@[simp] theorem feB (n : Nat) (f g : Fin n → Bool) :
    finEqAux (fun a b : Bool => a == b) n n (Nat.le_refl n) f g = true ↔ f = g :=
  feq _ (fun a b => by simp) n f g

theorem foldr_ite {β : Type} (L : List β) (c : β → Bool) (h : β → Int) :
    L.foldr (fun x acc => if c x = true then h x + acc else acc) 0
      = (L.map fun x => if c x = true then h x else 0).sum := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.foldr_cons, ih, List.map_cons, List.sum_cons]
    split <;> simp

theorem foldr_addG {β : Type} (L : List β) (G : β → Int) :
    L.foldr (fun x acc => acc + G x) 0 = (L.map G).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.foldr_cons, ih, List.map_cons, List.sum_cons, add_comm]

theorem sum_swap {β γ : Type} (M : List γ) (L : List β) (F : γ → β → Int) :
    (M.map fun y => (L.map fun x => F y x).sum).sum
      = (L.map fun x => (M.map fun y => F y x).sum).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [List.sum_map_add, ih]

theorem parAux_snoc {n : Nat} (b : Bool) (ε : Fin n → Bool) :
    ∀ (k : Nat) (h : k ≤ n) (h' : k ≤ n + 1),
      signParityAux k (n + 1) h' (signSnoc b ε) = signParityAux k n h ε
  | 0, _, _ => rfl
  | k+1, h, h' => by
    rw [signParityAux, signParityAux, parAux_snoc b ε k (Nat.le_of_succ_le h)]
    congr 1
    simp [signSnoc, show k < n by omega]

theorem par_snoc {n : Nat} (b : Bool) (ε : Fin n → Bool) :
    signParity (signSnoc b ε) = xor (signParity ε) b := by
  unfold signParity
  rw [signParityAux, parAux_snoc b ε n (Nat.le_refl n)]
  congr 1
  simp [signSnoc]

def snocE (n : Nat) : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun x := signSnoc x.1 x.2
  invFun ε := (ε (Fin.last n), fun i => ε i.castSucc)
  left_inv x := by
    rcases x with ⟨b, ε⟩
    refine Prod.ext ?_ (funext fun i => ?_) <;> simp [signSnoc]
  right_inv ε := by
    funext i
    simp only [signSnoc]
    split_ifs with h
    · rfl
    · have : i = Fin.last n := Fin.ext (by have := i.2; simp at *; omega)
      subst this; rfl

theorem K : ∀ (n : Nat) (p : Bool) (F : (Fin n → Bool) → Int),
    ((signVecsWithParity n p).map F).sum
      = ∑ ε : Fin n → Bool, if signParity ε = p then F ε else 0
  | 0, false, F => by
    have h1 : ∀ ε : Fin 0 → Bool, ε = fun i => Fin.elim0 i := fun ε => funext fun i => i.elim0
    rw [Fintype.sum_eq_single (fun i => Fin.elim0 i) (fun ε hε => absurd (h1 ε) hε)]
    simp [signVecsWithParity, signParity, signParityAux]
  | 0, true, F => by simp [signVecsWithParity, signParity, signParityAux]
  | n+1, p, F => by
    rw [signVecsWithParity, List.map_append, List.sum_append, List.map_map, List.map_map,
      K n p, K n (!p)]
    rw [← (snocE n).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [snocE, Equiv.coe_fn_mk, par_snoc, Function.comp]
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro ε _ <;> cases signParity ε <;> cases p <;> simp

theorem mem_par : ∀ (n : Nat) (p : Bool) (ε : Fin n → Bool),
    ε ∈ signVecsWithParity n p → signParity ε = p
  | 0, false, ε, _ => rfl
  | 0, true, ε, h => by simp [signVecsWithParity] at h
  | n+1, p, ε, h => by
    simp only [signVecsWithParity, List.mem_append, List.mem_map] at h
    rcases h with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [par_snoc, mem_par n p a ha]; simp
    · rw [par_snoc, mem_par n (!p) a ha]; simp

theorem charAux_prod {n : Nat} (A ε : Fin n → Bool) : ∀ (k : Nat) (h : k ≤ n),
    signCharAux k n h A ε = ∏ i : Fin k, (if A (Fin.castLE h i) then E (ε (Fin.castLE h i)) else 1)
  | 0, h => by simp [signCharAux]
  | k+1, h => by
    rw [signCharAux, charAux_prod A ε k, Fin.prod_univ_castSucc]
    rfl

theorem chi_prod {n : Nat} (A ε : Fin n → Bool) :
    signChar A ε = ∏ i, (if A i then E (ε i) else 1) := by
  rw [signChar, charAux_prod]; rfl

theorem parAux_prod {n : Nat} (ε : Fin n → Bool) : ∀ (k : Nat) (h : k ≤ n),
    E (signParityAux k n h ε) = ∏ i : Fin k, E (ε (Fin.castLE h i))
  | 0, h => by simp [signParityAux, E]
  | k+1, h => by
    have e1 := parAux_prod ε k (Nat.le_of_succ_le h)
    rw [signParityAux, Fin.prod_univ_castSucc, E_xor]
    have e2 : (∏ i : Fin k, E (ε (Fin.castLE h i.castSucc)))
        = E (signParityAux k n (Nat.le_of_succ_le h) ε) := by rw [e1]; rfl
    rw [e2]
    rfl

theorem par_prod {n : Nat} (ε : Fin n → Bool) : E (signParity ε) = ∏ i, E (ε i) := by
  rw [signParity, parAux_prod]; rfl

theorem par_xor {n : Nat} (a b : Fin n → Bool) :
    signParity (signXor a b) = xor (signParity a) (signParity b) := by
  apply E_inj
  rw [E_xor, par_prod, par_prod, par_prod, ← Finset.prod_mul_distrib]
  simp only [signXor, E_xor]

def pe {n : Nat} (σ : Perm n) : Fin n ≃ Fin n := ⟨σ.toFun, σ.invFun, σ.left_inv, σ.right_inv⟩

theorem par_perm {n : Nat} (σ : Perm n) (s : Fin n → Bool) :
    signParity (fun j => s (σ.invFun j)) = signParity s := by
  apply E_inj
  rw [par_prod, par_prod]
  exact Fintype.prod_equiv (pe σ).symm _ _ (fun x => rfl)

theorem chi_xor {n : Nat} (B ε s : Fin n → Bool) :
    signChar B (signXor ε s) = signChar B ε * signChar B s := by
  rw [chi_prod, chi_prod, chi_prod, ← Finset.prod_mul_distrib]
  congr 1; funext i; simp only [signXor, E_xor]; split <;> simp

theorem chi_mul {n : Nat} (A B ε : Fin n → Bool) :
    signChar A ε * signChar B ε = signChar (fun i => xor (A i) (B i)) ε := by
  rw [chi_prod, chi_prod, chi_prod, ← Finset.prod_mul_distrib]
  congr 1; funext i; cases A i <;> cases B i <;> cases ε i <;> simp [E]

theorem chi_self {n : Nat} (A ε : Fin n → Bool) : signChar A ε * signChar A ε = 1 := by
  rw [chi_mul, chi_prod]; simp

theorem chi_compl {n : Nat} (A ε : Fin n → Bool) (h : signParity ε = false) :
    signChar (fun i => !(A i)) ε = signChar A ε := by
  have : signChar (fun i => !(A i)) ε = signChar A ε * E (signParity ε) := by
    rw [chi_prod, chi_prod, par_prod, ← Finset.prod_mul_distrib]
    congr 1; funext i; cases A i <;> cases ε i <;> simp [E]
  rw [this, h]; simp [E]

theorem chi_perm {n : Nat} (A s : Fin n → Bool) (σ : Perm n) :
    signChar A (fun j => s (σ.invFun j)) = signChar (fun j => A (σ.toFun j)) s := by
  rw [chi_prod, chi_prod]
  exact Fintype.prod_equiv (pe σ).symm _ _ (fun x => by simp [pe, σ.right_inv])

theorem K2 {n : Nat} (C : Fin n → Bool) (i₀ j₀ : Fin n) (hi : C i₀ = true) (hj : C j₀ = false) :
    ∑ ε : Fin n → Bool, (if signParity ε = false then signChar C ε else 0) = 0 := by
  have h2 : ∀ ε : Fin n → Bool, 2 * (if signParity ε = false then signChar C ε else 0)
      = signChar C ε + E (signParity ε) * signChar C ε := by
    intro ε; cases signParity ε <;> simp [E] <;> ring
  have hA : ∑ ε : Fin n → Bool, signChar C ε = 0 := by
    simp only [chi_prod]
    have := Fintype.prod_sum (fun (i : Fin n) (b : Bool) => if C i then E b else 1)
    rw [← this]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Fintype.sum_bool, hi, E])
  have hB : ∑ ε : Fin n → Bool, E (signParity ε) * signChar C ε = 0 := by
    simp only [chi_prod, par_prod, ← Finset.prod_mul_distrib]
    have := Fintype.prod_sum (fun (i : Fin n) (b : Bool) => E b * (if C i then E b else 1))
    rw [← this]
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [Fintype.sum_bool, hj, E])
  have : 2 * ∑ ε : Fin n → Bool, (if signParity ε = false then signChar C ε else 0) = 0 := by
    rw [Finset.mul_sum]; simp only [h2]; rw [Finset.sum_add_distrib, hA, hB]; simp
  omega

theorem PT {n : Nat} (c : (Fin n → Bool) → Bool) (h : (Fin n → Bool) → Int) (Q : Prop) [Decidable Q]
    (t : Fin n → Bool) (hc : ∀ ε, c ε = true ↔ Q ∧ ε = t) :
    ((signVecsWithParity n false).map (fun ε => if c ε = true then h ε else 0)).sum
      = if Q ∧ signParity t = false then h t else 0 := by
  rw [K]
  by_cases hQ : Q
  · rw [Fintype.sum_eq_single t]
    · have : c t = true := (hc t).2 ⟨hQ, rfl⟩
      by_cases hp : signParity t = false <;> simp [this, hQ, hp]
    · intro ε hε
      have : c ε = false := by
        by_contra hne
        exact hε ((hc ε).1 (by simpa using hne)).2
      simp [this]
  · rw [if_neg (fun h => hQ h.1)]
    refine Fintype.sum_eq_zero _ (fun ε => ?_)
    have : c ε = false := by
      by_contra hne
      exact hQ ((hc ε).1 (by simpa using hne)).1
    simp [this]

theorem sx_iff {n : Nat} (a b s : Fin n → Bool) : signXor a b = s ↔ b = signXor a s := by
  constructor <;> rintro rfl <;> funext i <;> simp only [signXor] <;> cases a i <;> simp

theorem sx_iff2 {n : Nat} (a b s : Fin n → Bool) : signXor a b = s ↔ a = signXor b s := by
  constructor <;> rintro rfl <;> funext i <;> simp only [signXor] <;> cases b i <;> simp

@[simp] theorem sx_false {n : Nat} (s : Fin n → Bool) : signXor (fun _ => false) s = s := by
  funext i; simp [signXor]

theorem comp_iff {n : Nat} (σ : Perm n) (ε u : Fin n → Bool) :
    (fun i => ε (σ.toFun i)) = u ↔ ε = fun j => u (σ.invFun j) := by
  constructor
  · rintro rfl; funext j; simp [σ.right_inv]
  · rintro rfl; funext i; simp [σ.left_inv]

theorem CF_even {n : Nat} (A : Fin n → Bool) (g : WDn n) :
    evenSignCoeff A g = if (fun i => i) = g.perm.toFun then signChar A g.sign else 0 := by
  unfold evenSignCoeff
  simp only [foldr_ite]
  rw [PT _ _ ((fun i => i) = g.perm.toFun) g.sign (fun ε => by simp [Bool.and_eq_true])]
  simp [g.even]

theorem CF_ee {n : Nat} (A B : Fin n → Bool) (g : WDn n) :
    mulEvenSignEvenSign A B g = if (fun i => i) = g.perm.toFun then
      ((signVecsWithParity n false).map fun ε => signChar A ε * signChar B (signXor ε g.sign)).sum
      else 0 := by
  unfold mulEvenSignEvenSign
  simp only [foldr_ite, foldr_addG]
  rw [List.map_congr_left (g := fun ε₁ => if (fun i => i) = g.perm.toFun then
      signChar A ε₁ * signChar B (signXor ε₁ g.sign) else 0)]
  · split_ifs <;> simp
  · intro ε₁ hε₁
    rw [PT _ _ ((fun i => i) = g.perm.toFun) (signXor ε₁ g.sign)
      (fun ε => by simp [Bool.and_eq_true, sx_iff])]
    rw [par_xor, mem_par n false ε₁ hε₁, g.even]
    simp

theorem CF_R {n : Nat} (L : AlgElem n) (A : Fin n → Bool) (g : WDn n) :
    mulRightEvenSign L A g = (L.map fun p =>
      if p.2.perm.toFun = g.perm.toFun ∧ signParity (signXor p.2.sign g.sign) = false
      then p.1 * signChar A (signXor p.2.sign g.sign) else 0).sum := by
  unfold mulRightEvenSign
  simp only [foldr_ite, foldr_addG]
  congr 1
  apply List.map_congr_left
  intro p _
  exact PT _ _ _ _ (fun ε => by simp [Bool.and_eq_true, sx_iff])

theorem CF_L {n : Nat} (L : AlgElem n) (A : Fin n → Bool) (g : WDn n) :
    mulLeftEvenSign A L g = (L.map fun p =>
      if p.2.perm.toFun = g.perm.toFun ∧
          signParity (fun j => signXor p.2.sign g.sign (p.2.perm.invFun j)) = false
      then signChar A (fun j => signXor p.2.sign g.sign (p.2.perm.invFun j)) * p.1 else 0).sum := by
  unfold mulLeftEvenSign
  simp only [foldr_ite, foldr_addG]
  rw [sum_swap]
  congr 1
  apply List.map_congr_left
  intro p _
  exact PT _ _ _ _ (fun ε => by simp [Bool.and_eq_true, sx_iff2, comp_iff])

theorem R_append {n : Nat} (L₁ L₂ : AlgElem n) (A : Fin n → Bool) (g : WDn n) :
    mulRightEvenSign (L₁ ++ L₂) A g = mulRightEvenSign L₁ A g + mulRightEvenSign L₂ A g := by
  rw [CF_R, CF_R, CF_R, List.map_append, List.sum_append]

theorem L_append {n : Nat} (L₁ L₂ : AlgElem n) (A : Fin n → Bool) (g : WDn n) :
    mulLeftEvenSign A (L₁ ++ L₂) g = mulLeftEvenSign A L₁ g + mulLeftEvenSign A L₂ g := by
  rw [CF_L, CF_L, CF_L, List.map_append, List.sum_append]

theorem P4 {n : Nat} (A : Fin n → Bool) (σ : Perm n) (c : Int)
    (hσ : (∀ i : Fin n, A (σ.toFun i) = A i) ∨ (∀ i : Fin n, A (σ.toFun i) = !(A i)))
    (g : WDn n) :
    mulRightEvenSign [(c, wdnOfPerm σ)] A g = mulLeftEvenSign A [(c, wdnOfPerm σ)] g := by
  rw [CF_R, CF_L]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, wdnOfPerm,
    sx_false]
  rw [par_perm, chi_perm]
  rcases hσ with h | h
  · have : (fun j => A (σ.toFun j)) = A := funext h
    rw [this]; split_ifs <;> ring
  · have : (fun j => A (σ.toFun j)) = fun j => !(A j) := funext h
    rw [this, chi_compl _ _ g.even]; split_ifs <;> ring

end OMA.P_mo_95499

open OMA.P_mo_95499 in
theorem OMA.solution : type_of% @OMA.S_mo_95499.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n A g
    rw [CF_ee, CF_even]
    split_ifs
    · have : ((signVecsWithParity n false).map fun ε =>
          signChar A ε * signChar A (signXor ε g.sign))
          = (signVecsWithParity n false).map (fun _ => signChar A g.sign) :=
        List.map_congr_left (fun ε _ => by rw [chi_xor, ← mul_assoc, chi_self, one_mul])
      rw [this]; simp
    · simp
  · intro n A g
    rw [CF_even, CF_even]
    split_ifs
    · exact chi_compl _ _ g.even
    · rfl
  · intro n A B i₀ j₀ hi hj g
    rw [CF_ee]
    split_ifs
    · rw [K]
      have : ∀ ε : Fin n → Bool,
          (if signParity ε = false then signChar A ε * signChar B (signXor ε g.sign) else 0)
          = signChar B g.sign *
            (if signParity ε = false then signChar (fun i => xor (A i) (B i)) ε else 0) := by
        intro ε; rw [chi_xor, ← chi_mul]; split <;> ring
      simp only [this]
      rw [← Finset.mul_sum, K2 (fun i => xor (A i) (B i)) i₀ j₀
        (by cases h1 : A i₀ <;> cases h2 : B i₀ <;> simp_all)
        (by simp [hj])]
      simp
    · rfl
  · intro n A σ hσ g
    exact P4 A σ 1 hσ g
  · intro n A w₀ hw hA
    dsimp only
    have hid : (∀ i : Fin n, A ((permId n).toFun i) = A i) ∨
        (∀ i : Fin n, A ((permId n).toFun i) = !(A i)) := Or.inl (fun i => rfl)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g
      simp only [algAdd, permElem]
      rw [R_append, L_append, P4 A _ 1 hid g, P4 A w₀ 1 (Or.inr hA) g]
    · intro g
      simp only [algAdd, algScale, permElem, List.map_cons, List.map_nil]
      rw [R_append, L_append, P4 A _ 1 hid g, P4 A w₀ _ (Or.inr hA) g]
    · intro g
      simp only [algAdd, algScale, permElem, List.map_cons, List.map_nil, CF_R, List.cons_append,
        List.nil_append, CF_even, List.sum_cons, List.sum_nil, wdnOfPerm, permId, sx_false, g.even, and_true]
      split_ifs <;> ring
    · intro g
      simp only [algMulCoeff, algAdd, algScale, permElem, List.map_cons, List.map_nil,
        List.singleton_append, List.foldr_cons, List.foldr_nil, wdnOfPerm, permId, hw, sx_false,
        feF, feB, Bool.and_eq_true]
      split_ifs <;> simp_all
