import OMAStatements.S_mo_373102
import Mathlib

open OMA.S_mo_373102

namespace OMA.P_mo_373102

instance instACM (N : ZModule) : AddCommMonoid N.Carrier where
  add := N.add
  zero := N.zero
  add_assoc := N.add_assoc
  zero_add := N.zero_add
  add_zero a := by
    show N.add a N.zero = a
    rw [N.add_comm]; exact N.zero_add a
  add_comm := N.add_comm
  nsmul n a := Nat.rec N.zero (fun _ acc => N.add acc a) n
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

theorem add_def (N : ZModule) (a b : N.Carrier) : N.add a b = a + b := rfl
theorem zero_def (N : ZModule) : N.zero = (0 : N.Carrier) := rfl

theorem map_sum' {A : Type} [AddCommMonoid A] (N : ZModule) (T : A → N.Carrier)
    (h0 : T 0 = 0) (hadd : ∀ a b, T (a + b) = T a + T b) {ι : Type} (s : Finset ι)
    (F : ι → A) : T (∑ i ∈ s, F i) = ∑ i ∈ s, T (F i) := by
  let T' : A →+ N.Carrier := ⟨⟨T, h0⟩, hadd⟩
  exact map_sum T' F s

theorem smul_sum' (N : ZModule) (c : Int) {ι : Type} (s : Finset ι) (F : ι → N.Carrier) :
    N.smul c (∑ i ∈ s, F i) = ∑ i ∈ s, N.smul c (F i) :=
  map_sum' N (N.smul c) (N.smul_zero c) (N.smul_add c) s F

theorem sumNat_eq : ∀ (n : Nat) (F : Fin n → Nat), sumNat n F = ∑ i : Fin n, F i
  | 0, _ => rfl
  | n + 1, F => by
    rw [sumNat, sumNat_eq n, Fin.sum_univ_castSucc]
    rfl

def dl {m : Nat} (x : Fin m) : H0 (Fin m) := fun x' => if x' = x then 1 else 0

def ps {m n k : Nat} (f : Fin m → Fin k) (g : Fin n → Fin k) (h : H0 (FiberProd f g))
    (x : Fin m) : H0 (Fin n) :=
  fun y => if hxy : f x = g y then h ⟨(x, y), hxy⟩ else 0

theorem decomp {m n k : Nat} (f : Fin m → Fin k) (g : Fin n → Fin k) (h : H0 (FiberProd f g)) :
    h = ∑ x : Fin m, kunnethMap f g (dl x) (ps f g h x) := by
  funext p
  rw [Finset.sum_apply]
  obtain ⟨⟨x', y⟩, hp⟩ := p
  simp only at hp
  rw [Finset.sum_eq_single x' (fun b _ hb => by simp [kunnethMap, dl, Ne.symm hb])
    (fun h' => absurd (Finset.mem_univ _) h')]
  simp [kunnethMap, dl, ps, hp]

theorem part1 (m n k : Nat) (f : Fin m → Fin k) (g : Fin n → Fin k) :
      (∀ (a : H0 (Fin k)) (φ : H0 (Fin m)) (ψ : H0 (Fin n)),
        kunnethMap f g (pullbackAct f a φ) ψ = kunnethMap f g φ (pullbackAct g a ψ)) ∧
      (∀ (N : ZModule) (β : H0 (Fin m) → H0 (Fin n) → N.Carrier),
        IsBalancedBilinear f g β →
        ∃ L : H0 (FiberProd f g) → N.Carrier,
          IsZLinear L ∧
          (∀ φ ψ, L (kunnethMap f g φ ψ) = β φ ψ) ∧
          (∀ L' : H0 (FiberProd f g) → N.Carrier,
            IsZLinear L' → (∀ φ ψ, L' (kunnethMap f g φ ψ) = β φ ψ) →
            ∀ h, L' h = L h)) := by
  refine ⟨?_, ?_⟩
  · intro a φ ψ
    funext p
    obtain ⟨⟨x, y⟩, hp⟩ := p
    simp only [kunnethMap, pullbackAct]
    simp only at hp
    rw [hp]; ring
  · intro N β hβ
    obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hβ
    refine ⟨fun h => ∑ x : Fin m, β (dl x) (ps f g h x), ⟨?_, ?_⟩, ?_, ?_⟩
    · intro h₁ h₂
      rw [add_def, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← add_def, ← hb2]
      congr 1
      funext y
      simp only [ps]
      split <;> simp
    · intro c h
      rw [smul_sum']
      apply Finset.sum_congr rfl
      intro x _
      rw [← hb4]
      congr 1
      funext y
      simp only [ps]
      split <;> simp
    · intro φ ψ
      have key : ∀ x : Fin m, β (dl x) (ps f g (kunnethMap f g φ ψ) x)
          = β (fun x' => if x' = x then φ x else 0) ψ := by
        intro x
        have e1 : ps f g (kunnethMap f g φ ψ) x
            = pullbackAct g (fun s => if s = f x then φ x else 0) ψ := by
          funext y
          simp only [ps, pullbackAct, kunnethMap]
          by_cases hxy : f x = g y
          · rw [dif_pos hxy, if_pos hxy.symm]
          · rw [dif_neg hxy, if_neg (fun e => hxy e.symm)]; simp
        rw [e1, ← hb5]
        congr 1
        funext x'
        simp only [pullbackAct, dl]
        by_cases hx : x' = x
        · subst hx; simp
        · rw [if_neg hx]; simp [hx]
      simp only [key]
      have hz : β 0 ψ = 0 := by
        have := hb3 0 0 ψ
        rw [N.zero_smul, zero_def] at this
        convert this using 2
        funext x; simp
      rw [← map_sum' N (fun φ' => β φ' ψ) hz (fun a b => hb1 a b ψ)]
      congr 1
      funext x'
      rw [Finset.sum_apply]
      simp
    · intro L' hL' hfac h
      have h0 : L' 0 = 0 := by
        have := hL'.2 0 0
        rw [N.zero_smul, zero_def] at this
        convert this using 2
        funext x; simp
      conv_lhs => rw [decomp f g h]
      rw [map_sum' N L' h0 (fun a b => hL'.1 a b)]
      apply Finset.sum_congr rfl
      intro x _
      exact hfac _ _

end OMA.P_mo_373102

open OMA.P_mo_373102 in
theorem OMA.solution : type_of% @OMA.S_mo_373102.main := by
  refine ⟨part1, ?_, ?_⟩
  · intro m n k f g
    simp only [countFin, sumNat_eq, decide_eq_true_eq]
    have pt : ∀ x y, (if f x = g y then 1 else 0 : Nat)
        = ∑ s, (if f x = s then 1 else 0) * (if g y = s then 1 else 0) := by
      intro x y
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      by_cases h : f x = g y
      · simp [h]
      · simp [h, Ne.symm h]
    calc (∑ x, ∑ y, if f x = g y then 1 else 0 : Nat)
        = ∑ x, ∑ y, ∑ s, (if f x = s then 1 else 0) * (if g y = s then 1 else 0) := by
          simp only [pt]
      _ = ∑ x, ∑ s, ∑ y, (if f x = s then 1 else 0) * (if g y = s then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_comm
      _ = ∑ s, ∑ x, ∑ y, (if f x = s then 1 else 0) * (if g y = s then 1 else 0) :=
          Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.sum_mul_sum]
  · refine ⟨fun _ => true, fun _ => true, fun _ => true, fun _ => false,
      ⟨⟨((), ()), rfl⟩⟩, fun p => ?_⟩
    exact Bool.noConfusion p.2
