import OMAStatements.S_mo_290977
import Mathlib

open OMA.S_mo_290977

namespace OMA.P_mo_290977

theorem finSum_eq {R : Type*} [Ring R] : ∀ {m : Nat} (f : Fin m → R), finSum f = ∑ i, f i
  | 0, f => by simp [finSum]
  | m + 1, f => by rw [finSum, finSum_eq, Fin.sum_univ_castSucc]

theorem altFinSum_eq {R : Type*} [Ring R] {m : Nat} (f : Fin m → R) :
    altFinSum f = ∑ j : Fin m, ((-1 : ℤ) ^ j.val) • f j := by
  rw [altFinSum, finSum_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases Nat.even_or_odd j.val with h | h
  · rw [h.neg_one_pow, one_smul, if_pos (Nat.even_iff.mp h)]
  · rw [h.neg_one_pow, if_neg (by have := Nat.odd_iff.mp h; omega)]
    simp

theorem face_eq {n k : Nat} (j : Fin (k + 2)) (x : Fin (k + 2) → Fin n) :
    face j x = x ∘ j.succAbove := by
  funext i
  simp only [face, Function.comp_apply]
  congr 1

theorem diff_eq {n k : Nat} {R : Type*} [Ring R] (f : HomogCochain n k R)
    (x : Fin (k + 2) → Fin n) :
    diff f x = ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.val) • f (x ∘ j.succAbove) := by
  simp only [diff, altFinSum_eq, face_eq]

theorem comm_id {k : Nat} (a b : Fin (k + 2)) (h : a.val ≤ b.val) :
    (b.succ).succAbove ∘ a.succAbove = (a.castSucc).succAbove ∘ b.succAbove := by
  funext m
  apply Fin.ext
  simp only [Function.comp_apply, Fin.succAbove]
  split_ifs <;> simp [Fin.lt_def] at * <;> omega

def T {n k : Nat} {R : Type*} [Ring R] (f : HomogCochain n k R) (x : Fin (k + 3) → Fin n)
    (p : Fin (k + 3) × Fin (k + 2)) : R :=
  ((-1 : ℤ) ^ p.1.val * (-1 : ℤ) ^ p.2.val) • f (x ∘ p.1.succAbove ∘ p.2.succAbove)

theorem pair {n k : Nat} {R : Type*} [Ring R] (f : HomogCochain n k R) (x : Fin (k + 3) → Fin n)
    (a b : Fin (k + 2)) (h : a.val ≤ b.val) :
    T f x (b.succ, a) + T f x (a.castSucc, b) = 0 := by
  simp only [T]
  rw [comm_id a b h, ← add_smul]
  have : ((-1 : ℤ) ^ (b.succ).val * (-1) ^ a.val + (-1) ^ (a.castSucc).val * (-1) ^ b.val) = 0 := by
    rw [show (b.succ).val = b.val + 1 from rfl, show (a.castSucc).val = a.val from rfl, pow_succ]
    ring
  rw [this, zero_smul]

def swapIdx {k : Nat} (p : Fin (k + 3) × Fin (k + 2)) : Fin (k + 3) × Fin (k + 2) :=
  if h : p.2.val < p.1.val then
    (p.2.castSucc, p.1.pred (fun h0 => by rw [h0] at h; exact Nat.not_lt_zero _ h))
  else (p.2.succ, p.1.castLT (by have := p.2.isLt; omega))

theorem swap1 {k : Nat} (p : Fin (k + 3) × Fin (k + 2)) :
    (swapIdx p).1.val = if p.2.val < p.1.val then p.2.val else p.2.val + 1 := by
  unfold swapIdx; split_ifs <;> simp

theorem swap2 {k : Nat} (p : Fin (k + 3) × Fin (k + 2)) :
    (swapIdx p).2.val = if p.2.val < p.1.val then p.1.val - 1 else p.1.val := by
  unfold swapIdx; split_ifs <;> simp

theorem dd {n k : Nat} {R : Type*} [Ring R] (f : HomogCochain n k R) :
    diff (diff f) = fun _ => 0 := by
  funext x
  have hx : diff (diff f) x = ∑ p : Fin (k + 3) × Fin (k + 2), T f x p := by
    rw [diff_eq]
    simp only [diff_eq, Finset.smul_sum, smul_smul]
    rw [← Fintype.sum_prod_type']
    rfl
  rw [hx]
  refine Finset.sum_involution (fun p _ => swapIdx p) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩ -
    by_cases h : j.val < i.val
    · have hi : i ≠ 0 := fun h0 => by rw [h0] at h; exact Nat.not_lt_zero _ h
      have e : swapIdx (i, j) = (j.castSucc, i.pred hi) := by
        unfold swapIdx; rw [dif_pos h]
      rw [e]
      have := pair f x j (i.pred hi) (by simp; omega)
      rwa [Fin.succ_pred] at this
    · have hl : i.val < k + 2 := by have := j.isLt; omega
      have e : swapIdx (i, j) = (j.succ, i.castLT hl) := by
        unfold swapIdx; rw [dif_neg h]
      rw [e]
      have := pair f x (i.castLT hl) j (by simp; omega)
      rw [Fin.castSucc_castLT] at this
      rwa [add_comm]
  · rintro ⟨i, j⟩ - - heq
    have h1 := congrArg (fun q => q.1.val) heq
    simp only [swap1] at h1
    split_ifs at h1 <;> omega
  · rintro ⟨i, j⟩ -
    apply Prod.ext
    · apply Fin.ext
      rw [swap1, swap1, swap2]
      split_ifs <;> simp_all <;> omega
    · apply Fin.ext
      rw [swap2, swap1, swap2]
      split_ifs <;> simp_all <;> omega

def actHom {n : Nat} {R : Type*} [Ring R] {G : FinGroup n} (act : GAction G R) (g : Fin n) :
    R →+ R where
  toFun := act.smul g
  map_zero' := act.smul_zero g
  map_add' := act.smul_add g

theorem smul_sum' {n : Nat} {R : Type*} [Ring R] {G : FinGroup n} (act : GAction G R) (g : Fin n)
    {ι : Type*} (s : Finset ι) (F : ι → R) :
    act.smul g (∑ i ∈ s, F i) = ∑ i ∈ s, act.smul g (F i) :=
  map_sum (actHom act g) F s

theorem smul_zsmul' {n : Nat} {R : Type*} [Ring R] {G : FinGroup n} (act : GAction G R)
    (g : Fin n) (z : ℤ) (r : R) : act.smul g (z • r) = z • act.smul g r :=
  map_zsmul (actHom act g) z r

theorem smul_sub' {n : Nat} {R : Type*} [Ring R] {G : FinGroup n} (act : GAction G R)
    (g : Fin n) (a b : R) : act.smul g (a - b) = act.smul g a - act.smul g b :=
  map_sub (actHom act g) a b

theorem mul_left_bij {n : Nat} (G : FinGroup n) (g : Fin n) : Function.Bijective (G.mul g) := by
  rw [← Finite.injective_iff_bijective]
  intro a b h
  have := congrArg (G.mul (G.inv g)) h
  rwa [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at this

theorem part1_equiv {n : Nat} {R : Type*} [Ring R] {G : FinGroup n} (act : GAction G R) {k : Nat}
    (f : HomogCochain n k R) (hf : IsEquiv act f) : IsEquiv act (diff f) := by
  intro g x
  rw [diff_eq, diff_eq, smul_sum']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_zsmul']
  congr 1
  exact hf g (x ∘ j.succAbove)

theorem diff0 {n : Nat} {R : Type*} [Ring R] (f : HomogCochain n 0 R) (x : Fin 2 → Fin n) :
    diff f x = f (fun _ => x 1) - f (fun _ => x 0) := by
  rw [diff_eq, Fin.sum_univ_two]
  have e0 : x ∘ (0 : Fin 2).succAbove = fun _ => x 1 := by funext i; fin_cases i; rfl
  have e1 : x ∘ (1 : Fin 2).succAbove = fun _ => x 0 := by funext i; fin_cases i; rfl
  rw [e0, e1]
  simp [sub_eq_add_neg]

theorem diff1 {n : Nat} {R : Type*} [Ring R] (f : HomogCochain n 1 R) (x : Fin 3 → Fin n) :
    diff f x = f ![x 1, x 2] - f ![x 0, x 2] + f ![x 0, x 1] := by
  rw [diff_eq, Fin.sum_univ_three]
  have e0 : x ∘ (0 : Fin 3).succAbove = ![x 1, x 2] := by funext i; fin_cases i <;> rfl
  have e1 : x ∘ (1 : Fin 3).succAbove = ![x 0, x 2] := by funext i; fin_cases i <;> rfl
  have e2 : x ∘ (2 : Fin 3).succAbove = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [e0, e1, e2]
  simp only [show ((0 : Fin 3) : ℕ) = 0 from rfl, show ((1 : Fin 3) : ℕ) = 1 from rfl,
    show ((2 : Fin 3) : ℕ) = 2 from rfl, pow_zero, pow_one, neg_one_sq, one_smul, neg_smul]
  abel

theorem fin1_eq {n : Nat} (y : Fin 1 → Fin n) : y = fun _ => y 0 :=
  funext fun i => congrArg y (Subsingleton.elim i 0)

theorem h0_iff {n : Nat} {R : Type*} [Ring R] {G : FinGroup n} (act : GAction G R)
    (f : HomogCochain n 0 R) :
    (IsEquiv act f ∧ diff f = fun _ => 0) ↔
      ∃ r : R, (∀ g, act.smul g r = r) ∧ f = fun _ => r := by
  constructor
  · rintro ⟨hf, hd⟩
    have hc : ∀ y y' : Fin 1 → Fin n, f y = f y' := by
      intro y y'
      have h1 : f (fun _ => y' 0) - f (fun _ => y 0) = 0 := by
        have := congrFun hd ![y 0, y' 0]
        rw [diff0] at this
        exact this
      rw [fin1_eq y, fin1_eq y']
      exact (sub_eq_zero.mp h1).symm
    refine ⟨f (fun _ => G.one), fun g => ?_, funext fun y => hc _ _⟩
    rw [← hf g (fun _ => G.one)]
    exact hc _ _
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun g x => (hr g).symm, ?_⟩
    funext x
    rw [diff0]
    exact sub_self r

theorem reyn_inv {n : Nat} {R : Type*} [Ring R] {G : FinGroup n} (act : GAction G R)
    (invN : R) (hinv : ∀ g, act.smul g invN = invN) (r : R) (g : Fin n) :
    act.smul g (reynolds act invN r) = reynolds act invN r := by
  rw [reynolds, act.smul_ring_mul, hinv, finSum_eq, smul_sum']
  congr 1
  simp only [← act.smul_mul]
  exact (mul_left_bij G g).sum_comp (fun h => act.smul h r)

theorem reyn_fix {n : Nat} {R : Type*} [Ring R] {G : FinGroup n} (act : GAction G R)
    (invN : R) (hN : invN * (n : R) = 1) (r : R) (hr : ∀ g, act.smul g r = r) :
    reynolds act invN r = r := by
  rw [reynolds, finSum_eq]
  simp only [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, hN, one_mul]

theorem part2 {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R)
    (invN : R) (hN : invN * (n : R) = 1) (hinv : ∀ g, act.smul g invN = invN)
    (k : Nat) (f : HomogCochain n (k + 1) R) (hf : IsEquiv act f) (hd : diff f = fun _ => 0) :
    ∃ h : HomogCochain n k R, IsEquiv act h ∧ diff h = f := by
  refine ⟨fun y => invN * ∑ g : Fin n, f (Fin.cons g y : Fin (k + 2) → Fin n), ?_, ?_⟩
  · intro g' y
    show invN * ∑ g : Fin n, f (Fin.cons g (fun i => G.mul g' (y i)) : Fin (k + 2) → Fin n) =
      act.smul g' (invN * ∑ g : Fin n, f (Fin.cons g y : Fin (k + 2) → Fin n))
    rw [act.smul_ring_mul, hinv, smul_sum']
    congr 1
    refine Eq.trans ((mul_left_bij G g').sum_comp
      (fun g => f (Fin.cons g (fun i => G.mul g' (y i)) : Fin (k + 2) → Fin n))).symm ?_
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← hf g' (Fin.cons g y : Fin (k + 2) → Fin n)]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  · funext x
    have key : ∀ g : Fin n, ∑ j : Fin (k + 2),
        ((-1 : ℤ) ^ j.val) • f (Fin.cons g (x ∘ j.succAbove) : Fin (k + 2) → Fin n) = f x := by
      intro g
      have h0 := congrFun hd (Fin.cons g x : Fin (k + 3) → Fin n)
      rw [diff_eq, Fin.sum_univ_succ] at h0
      have e0 : (Fin.cons g x : Fin (k + 3) → Fin n) ∘ (0 : Fin (k + 3)).succAbove = x := by
        funext i; simp
      have e1 : ∀ j : Fin (k + 2), (Fin.cons g x : Fin (k + 3) → Fin n) ∘ (j.succ).succAbove =
          (Fin.cons g (x ∘ j.succAbove) : Fin (k + 2) → Fin n) := by
        intro j; funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
      simp only [e0, e1, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one,
        neg_smul, Finset.sum_neg_distrib] at h0
      exact (add_neg_eq_zero.mp h0).symm
    rw [diff_eq]
    simp only [← mul_smul_comm, ← Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, hN, one_mul]

theorem cc_eq {n : Nat} {R : Type*} [Ring R] {G : FinGroup n} (act : GAction G R) (r : R)
    (x : Fin 2 → Fin n) : connectingCocycle act r x = act.smul (x 1) r - act.smul (x 0) r := rfl

theorem part3 {n : Nat} {R : Type*} [Ring R] (G : FinGroup n) (act : GAction G R)
    (I : R → Prop) (hadd : ∀ a b, I a → I b → I (a + b)) (hneg : ∀ a, I a → I (-a))
    (hsm : ∀ g a, I a → I (act.smul g a)) (r : R) (hr : ∀ g, I (act.smul g r - r)) :
    IsEquiv act (connectingCocycle act r) ∧
    diff (connectingCocycle act r) = (fun _ => 0) ∧
    (∀ x, I (connectingCocycle act r x)) ∧
    ((∃ r' : R, I (r' - r) ∧ ∀ g, act.smul g r' = r') ↔
      ∃ b : HomogCochain n 0 R,
        IsEquiv act b ∧ (∀ x, I (b x)) ∧ diff b = connectingCocycle act r) := by
  have hsub : ∀ a b, I a → I b → I (a - b) := fun a b ha hb => by
    rw [sub_eq_add_neg]; exact hadd _ _ ha (hneg _ hb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g x
    simp only [cc_eq, act.smul_mul, smul_sub']
  · funext x
    rw [diff1]
    simp only [cc_eq, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
    abel
  · intro x
    rw [cc_eq]
    have := hsub _ _ (hr (x 1)) (hr (x 0))
    rwa [sub_sub_sub_cancel_right] at this
  · constructor
    · rintro ⟨r', hI, hinv⟩
      refine ⟨fun y => act.smul (y 0) (r - r'), fun g y => act.smul_mul _ _ _,
        fun y => hsm _ _ (by have := hneg _ hI; rwa [neg_sub] at this), ?_⟩
      funext x
      rw [diff0, cc_eq]
      simp only [smul_sub', hinv]
      abel
    · rintro ⟨b, hb, hbI, hdb⟩
      refine ⟨r - b (fun _ => G.one), ?_, fun g => ?_⟩
      · have e : r - b (fun _ => G.one) - r = -b (fun _ => G.one) := by abel
        rw [e]; exact hneg _ (hbI _)
      · have h1 : b (fun _ => G.mul g G.one) - b (fun _ => G.one) =
            act.smul (G.mul g G.one) r - act.smul G.one r := by
          have := congrFun hdb ![G.one, G.mul g G.one]
          rw [diff0, cc_eq] at this
          exact this
        have hb' : b (fun _ => G.mul g G.one) = act.smul g (b (fun _ => G.one)) :=
          hb g (fun _ => G.one)
        rw [hb', act.smul_mul, act.smul_one] at h1
        rw [smul_sub']
        calc act.smul g r - act.smul g (b fun _ => G.one)
            = (act.smul g r - r) - (act.smul g (b fun _ => G.one) - b fun _ => G.one) +
              (r - b fun _ => G.one) := by abel
          _ = r - b fun _ => G.one := by rw [h1]; abel

theorem part4 (p : Nat) (hp : 2 ≤ p) {R : Type*} [Ring R] (hpR : (p : R) = 0) (h1 : (1 : R) ≠ 0) :
    let G := cyclicGroup p hp
    let act := trivialAction G R
    ∃ c : HomogCochain p 1 R,
      IsEquiv act c ∧ diff c = (fun _ => 0) ∧
      ∀ b : HomogCochain p 0 R, IsEquiv act b → diff b ≠ c := by
  intro G act
  have hmod : ∀ a : ℕ, (((a % p : ℕ)) : R) = (a : R) := by
    intro a
    have h2 : (((a % p : ℕ)) : R) + (p : R) * ((a / p : ℕ) : R) = a := by
      exact_mod_cast congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div a p)
    rw [hpR, zero_mul, add_zero] at h2
    exact h2
  refine ⟨fun x => ((x 1).val : R) - ((x 0).val : R), ?_, ?_, ?_⟩
  · intro g x
    show ((((g.val + (x 1).val) % p : ℕ)) : R) - ((((g.val + (x 0).val) % p : ℕ)) : R) =
      ((x 1).val : R) - ((x 0).val : R)
    rw [hmod, hmod, Nat.cast_add, Nat.cast_add]
    abel
  · funext x
    rw [diff1]
    show (((x 2).val : R) - ((x 1).val : R)) - (((x 2).val : R) - ((x 0).val : R)) +
      (((x 1).val : R) - ((x 0).val : R)) = 0
    abel
  · intro b hb hdb
    have z0 : 0 < p := by omega
    have hc : ∀ y : Fin 1 → Fin p, b y = b (fun _ => ⟨0, z0⟩) := by
      intro y
      have e : (fun i => G.mul (y 0) ((fun _ => (⟨0, z0⟩ : Fin p)) i)) = y := by
        funext i
        apply Fin.ext
        show ((y 0).val + 0) % p = (y i).val
        rw [Subsingleton.elim i 0, add_zero, Nat.mod_eq_of_lt (y 0).isLt]
      rw [← e]
      exact hb (y 0) _
    have h3 := congrFun hdb ![⟨0, z0⟩, ⟨1, by omega⟩]
    rw [diff0, hc (fun _ => ![(⟨0, z0⟩ : Fin p), ⟨1, by omega⟩] 1),
      hc (fun _ => ![(⟨0, z0⟩ : Fin p), ⟨1, by omega⟩] 0), sub_self] at h3
    have h4 : (fun x : Fin 2 → Fin p => ((x 1).val : R) - ((x 0).val : R))
        ![⟨0, z0⟩, ⟨1, by omega⟩] = 1 := by
      show (((1 : ℕ)) : R) - (((0 : ℕ)) : R) = 1
      simp
    exact h1 (h3.trans h4).symm

end OMA.P_mo_290977

theorem OMA.solution : type_of% @OMA.S_mo_290977.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n R _ G act
    exact ⟨fun k f => ⟨OMA.P_mo_290977.part1_equiv act f, OMA.P_mo_290977.dd f⟩,
      fun f => OMA.P_mo_290977.h0_iff act f,
      fun invN hN hinv r => ⟨fun g => OMA.P_mo_290977.reyn_inv act invN hinv r g,
        OMA.P_mo_290977.reyn_fix act invN hN r⟩⟩
  · intro n R _ G act invN hN hinv k f hf hd
    exact OMA.P_mo_290977.part2 G act invN hN hinv k f hf hd
  · intro n R _ G act I _ hadd hneg hsm r hr
    exact OMA.P_mo_290977.part3 G act I hadd hneg hsm r hr
  · intro p hp R _ hpR h1
    exact OMA.P_mo_290977.part4 p hp hpR h1
