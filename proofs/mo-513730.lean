import OMAStatements.S_mo_513730

open OMA.S_mo_513730

namespace OMA.P_mo_513730

section G
variable {G : Type} (M : CMGroup G)

theorem inv_eq_of_mul {a b : G} (h : M.mul a b = M.one) : M.inv a = b := by
  calc M.inv a = M.mul (M.inv a) M.one := (M.mul_one _).symm
    _ = M.mul (M.inv a) (M.mul a b) := by rw [h]
    _ = M.mul (M.mul (M.inv a) a) b := (M.mul_assoc _ _ _).symm
    _ = b := by rw [M.inv_mul_cancel, M.one_mul]

theorem inv_inv' (a : G) : M.inv (M.inv a) = a := inv_eq_of_mul M (M.inv_mul_cancel a)

theorem mul_inv_rev' (a b : G) : M.inv (M.mul a b) = M.mul (M.inv b) (M.inv a) :=
  inv_eq_of_mul M (by
    rw [M.mul_assoc, ← M.mul_assoc b, M.mul_inv_cancel, M.one_mul, M.mul_inv_cancel])

theorem inv_conj' : M.inv M.conj = M.conj := inv_eq_of_mul M M.conj_sq

theorem rs_inv (Φ : G → Prop) (g : G) (h : reflexSubgroup G M Φ g) :
    reflexSubgroup G M Φ (M.inv g) := by
  intro x
  have := h (M.mul (M.inv g) x)
  rw [← M.mul_assoc, M.mul_inv_cancel, M.one_mul] at this
  exact this.symm

theorem rs_inv_iff (Φ : G → Prop) (g : G) :
    reflexSubgroup G M Φ (M.inv g) ↔ reflexSubgroup G M Φ g := by
  constructor
  · intro h; have := rs_inv M Φ _ h; rwa [inv_inv'] at this
  · exact rs_inv M Φ g

theorem rst_inv (Φ : G → Prop) (g : G) (h : rightStab G M Φ g) :
    rightStab G M Φ (M.inv g) := by
  intro x
  have := h (M.mul x (M.inv g))
  rw [M.mul_assoc, M.inv_mul_cancel, M.mul_one] at this
  exact this.symm

theorem rst_inv_iff (Φ : G → Prop) (g : G) :
    rightStab G M Φ (M.inv g) ↔ rightStab G M Φ g := by
  constructor
  · intro h; have := rst_inv M Φ _ h; rwa [inv_inv'] at this
  · exact rst_inv M Φ g

theorem rstab_reflex (Φ : G → Prop) (g : G) :
    rightStab G M (reflexType G M Φ) g ↔ reflexSubgroup G M Φ g := by
  rw [← rs_inv_iff]
  unfold rightStab reflexType reflexSubgroup
  simp only [mul_inv_rev']
  constructor
  · intro h y
    have := h (M.inv y)
    rwa [inv_inv'] at this
  · intro h x
    exact h _

theorem rsub_reflex (Φ : G → Prop) (g : G) :
    reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g := by
  rw [← rst_inv_iff]
  unfold rightStab reflexType reflexSubgroup
  simp only [mul_inv_rev']
  constructor
  · intro h y
    have := h (M.inv y)
    rwa [inv_inv'] at this
  · intro h x
    exact h _

end G

theorem part1 : ∀ (G : Type) (M : CMGroup G) (H Φ : G → Prop),
      IsCMType G M H Φ →
      IsCMType G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
      IsPrimitive G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
      (∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g) ∧
      (∀ g, reflexType G M (reflexType G M Φ) g ↔ Φ g) ∧
      (IsPrimitive G M H Φ ↔ ∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ H g) := by
  intro G M H Φ hΦ
  obtain ⟨_, _, _, hpart⟩ := hΦ
  have hsub : IsSubgroup G M (reflexSubgroup G M Φ) := by
    refine ⟨fun x => by rw [M.one_mul], fun a b ha hb x => ?_, fun a ha => rs_inv M Φ a ha⟩
    rw [M.mul_assoc]
    exact (hb x).trans (ha _)
  have h3 : ∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g :=
    fun g => rsub_reflex M Φ g
  refine ⟨⟨hsub, ?_, ?_, ?_⟩, fun g => rstab_reflex M Φ g, h3, ?_, ?_⟩
  · intro h
    rcases hpart M.one with ⟨h1 | h1, h2⟩
    · exact h2 ⟨h1, (h _).1 h1⟩
    · exact h2 ⟨(h _).2 h1, h1⟩
  · intro g h hg hh
    unfold reflexType at *
    rw [mul_inv_rev']
    exact (hsub.2.2 h hh (M.inv g)).1 hg
  · intro g
    unfold reflexType
    rw [mul_inv_rev', inv_conj', ← M.conj_comm]
    exact hpart (M.inv g)
  · intro g
    unfold reflexType
    rw [inv_inv']
  · unfold IsPrimitive
    exact forall_congr' fun g => by rw [h3 g]

theorem part2 : ∀ (G : Type) (M : CMGroup G) (H Φ : G → Prop),
      (∀ a b, M.mul a b = M.mul b a) →
      IsCMType G M H Φ →
      IsPrimitive G M H Φ →
      ∀ g, reflexSubgroup G M Φ g ↔ H g := by
  intro G M H Φ hcomm _ hp g
  rw [← hp g]
  exact forall_congr' fun x => by rw [hcomm]

instance decFin4 (p : Fin 4 → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p 0 ∧ p 1 ∧ p 2 ∧ p 3) ⟨fun ⟨h0, h1, h2, h3⟩ x => by
    match x with
    | ⟨0, _⟩ => exact h0
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
    | ⟨3, _⟩ => exact h3
    | ⟨n + 4, h⟩ => exact absurd h (by omega), fun h => ⟨h 0, h 1, h 2, h 3⟩⟩

instance decBB (p : Bool × Bool → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p (false, false) ∧ p (false, true) ∧ p (true, false) ∧ p (true, true))
    ⟨fun ⟨h0, h1, h2, h3⟩ x => by
      rcases x with ⟨_ | _, _ | _⟩
      · exact h0
      · exact h1
      · exact h2
      · exact h3, fun h => ⟨h _, h _, h _, h _⟩⟩

instance decD4 (p : D4 → Prop) [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p .e ∧ p .r ∧ p .r2 ∧ p .r3 ∧ p .s ∧ p .rs ∧ p .r2s ∧ p .r3s)
    ⟨fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ x => by
      cases x
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
      · exact h6
      · exact h7, fun h => ⟨h _, h _, h _, h _, h _, h _, h _, h _⟩⟩

instance decExBB (p : Bool × Bool → Prop) [DecidablePred p] : Decidable (∃ x, p x) :=
  decidable_of_iff (p (false, false) ∨ p (false, true) ∨ p (true, false) ∨ p (true, true))
    ⟨fun h => by rcases h with h | h | h | h <;> exact ⟨_, h⟩, fun ⟨x, hx⟩ => by
      rcases x with ⟨_ | _, _ | _⟩
      · exact Or.inl hx
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr (Or.inl hx))
      · exact Or.inr (Or.inr (Or.inr hx))⟩

def mk4 (b0 b1 b2 b3 : Bool) : Fin 4 → Bool
  | ⟨0, _⟩ => b0
  | ⟨1, _⟩ => b1
  | ⟨2, _⟩ => b2
  | _ => b3

def mkBB (b0 b1 b2 b3 : Bool) : Bool × Bool → Bool
  | (false, false) => b0
  | (false, true) => b1
  | (true, false) => b2
  | (true, true) => b3

def mkD4 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : D4 → Bool
  | .e => b0
  | .r => b1
  | .r2 => b2
  | .r3 => b3
  | .s => b4
  | .rs => b5
  | .r2s => b6
  | .r3s => b7

theorem c4_bool : ∀ b0 b1 b2 b3 : Bool,
      IsCMType (Fin 4) c4Group (fun g => g = 0) (fun g => mk4 b0 b1 b2 b3 g = true) →
      IsPrimitive (Fin 4) c4Group (fun g => g = 0) (fun g => mk4 b0 b1 b2 b3 g = true) ∧
      (∀ g, reflexSubgroup (Fin 4) c4Group (fun g => mk4 b0 b1 b2 b3 g = true) g ↔ g = 0) := by
  unfold IsCMType IsSubgroup IsPrimitive reflexSubgroup rightStab
  decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 4000000 in
theorem v4_bool : ∀ b0 b1 b2 b3 : Bool,
      IsCMType (Bool × Bool) v4Group (fun g => g = (false, false))
        (fun g => mkBB b0 b1 b2 b3 g = true) →
      ¬ IsPrimitive (Bool × Bool) v4Group (fun g => g = (false, false))
        (fun g => mkBB b0 b1 b2 b3 g = true) ∧
      ∃ h : Bool × Bool, h ≠ (false, false) ∧
        reflexSubgroup (Bool × Bool) v4Group (fun g => mkBB b0 b1 b2 b3 g = true) h := by
  intro b0 b1 b2 b3
  revert b0 b1 b2 b3
  unfold IsCMType IsSubgroup IsPrimitive reflexSubgroup rightStab
  decide +kernel

set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 4000000 in
theorem d4_bool : ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      IsCMType D4 d4Group (fun g => g = .e ∨ g = .s)
        (fun g => mkD4 b0 b1 b2 b3 b4 b5 b6 b7 g = true) →
      IsPrimitive D4 d4Group (fun g => g = .e ∨ g = .s)
        (fun g => mkD4 b0 b1 b2 b3 b4 b5 b6 b7 g = true) ∧
      ((∀ g, reflexSubgroup D4 d4Group (fun g => mkD4 b0 b1 b2 b3 b4 b5 b6 b7 g = true) g ↔
          (g = .e ∨ g = .rs)) ∨
       (∀ g, reflexSubgroup D4 d4Group (fun g => mkD4 b0 b1 b2 b3 b4 b5 b6 b7 g = true) g ↔
          (g = .e ∨ g = .r3s))) ∧
      (∀ x : D4, ¬(∀ g, reflexSubgroup D4 d4Group
          (fun g => mkD4 b0 b1 b2 b3 b4 b5 b6 b7 g = true) g ↔
        (d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .e ∨
         d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .s))) ∧
      (∀ g, reflexSubgroup D4 d4Group
          (reflexType D4 d4Group (fun g => mkD4 b0 b1 b2 b3 b4 b5 b6 b7 g = true)) g ↔
          (g = .e ∨ g = .s)) := by
  unfold IsCMType IsSubgroup IsPrimitive reflexSubgroup rightStab reflexType
  decide +kernel

theorem boolify {α : Type} (Φ : α → Prop) : ∃ f : α → Bool, Φ = fun g => f g = true :=
  ⟨fun g => @decide (Φ g) (Classical.propDecidable _), funext fun g => by simp⟩

end OMA.P_mo_513730

open OMA.P_mo_513730 in
theorem OMA.solution : type_of% @OMA.S_mo_513730.main := by
  refine ⟨part1, part2, ?_, ?_, ?_⟩
  · intro Φ
    obtain ⟨f, rfl⟩ := boolify Φ
    have hf : f = mk4 (f 0) (f 1) (f 2) (f 3) := by
      funext g
      match g with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl
      | ⟨3, _⟩ => rfl
      | ⟨n + 4, h⟩ => exact absurd h (by omega)
    rw [hf]
    exact c4_bool _ _ _ _
  · intro Φ
    obtain ⟨f, rfl⟩ := boolify Φ
    have hf : f = mkBB (f (false, false)) (f (false, true)) (f (true, false)) (f (true, true)) := by
      funext g
      rcases g with ⟨_ | _, _ | _⟩ <;> rfl
    rw [hf]
    exact v4_bool _ _ _ _
  · intro Φ
    obtain ⟨f, rfl⟩ := boolify Φ
    have hf : f = mkD4 (f .e) (f .r) (f .r2) (f .r3) (f .s) (f .rs) (f .r2s) (f .r3s) := by
      funext g
      cases g <;> rfl
    rw [hf]
    exact d4_bool _ _ _ _ _ _ _ _
