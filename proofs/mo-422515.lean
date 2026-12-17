import OMAStatements.S_mo_422515

open OMA.S_mo_422515

namespace OMA.P_mo_422515

theorem num_add {D : Type} (M : Arithmetic D) (hM : Peano M) (a : ℕ) :
    ∀ b, M.add (numeral M a) (numeral M b) = numeral M (a + b) := by
  intro b
  induction b with
  | zero => exact hM.2.2.1 _
  | succ b ih =>
    show M.add _ (M.succ _) = M.succ (numeral M (a + b))
    rw [hM.2.2.2.1, ih]

theorem num_mul {D : Type} (M : Arithmetic D) (hM : Peano M) (a : ℕ) :
    ∀ b, M.mul (numeral M a) (numeral M b) = numeral M (a * b) := by
  intro b
  induction b with
  | zero => exact hM.2.2.2.2.1 _
  | succ b ih =>
    rw [Nat.mul_succ]
    show M.mul _ (M.succ _) = _
    rw [hM.2.2.2.2.2.1, ih, num_add M hM]

theorem num_inj {D : Type} (M : Arithmetic D) (hM : Peano M) :
    ∀ m n, numeral M m = numeral M n → m = n := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n => exact absurd h.symm (hM.2.1 _)
  | succ m ih =>
    intro n h
    cases n with
    | zero => exact absurd h (hM.2.1 _)
    | succ n => rw [ih n (hM.1 h)]

theorem num_surj {D : Type} (M : Arithmetic D) (hM : Peano M) :
    ∀ d, ∃ n, numeral M n = d :=
  hM.2.2.2.2.2.2 (fun d => ∃ n, numeral M n = d) ⟨0, rfl⟩
    (fun _ ⟨n, hn⟩ => ⟨n + 1, by rw [← hn]; rfl⟩)

theorem transfer {D : Type} (M : Arithmetic D) (hM : Peano M) :
    ∀ (p : Formula) (x : ℕ → ℕ) (y : ℕ → D) (X : ℕ → ℕ → Prop) (Y : ℕ → D → Prop),
      (∀ i, y i = numeral M (x i)) → (∀ i a, Y i (numeral M a) ↔ X i a) →
      (holds M p y Y ↔ holds standard p x X) := by
  intro p
  induction p with
  | falsum => intro x y X Y _ _; exact Iff.rfl
  | eq i j =>
    intro x y X Y hy _
    show y i = y j ↔ x i = x j
    rw [hy, hy]
    exact ⟨fun h => num_inj M hM _ _ h, fun h => by rw [h]⟩
  | zero i =>
    intro x y X Y hy _
    show y i = numeral M 0 ↔ x i = 0
    rw [hy]
    exact ⟨fun h => num_inj M hM _ _ h, fun h => by rw [h]⟩
  | succ i j =>
    intro x y X Y hy _
    show M.succ (y i) = y j ↔ x i + 1 = x j
    rw [hy, hy]
    exact ⟨fun h => num_inj M hM (x i + 1) _ h, fun h => by rw [← h]; rfl⟩
  | add i j k =>
    intro x y X Y hy _
    show M.add (y i) (y j) = y k ↔ x i + x j = x k
    rw [hy, hy, hy, num_add M hM]
    exact ⟨fun h => num_inj M hM _ _ h, fun h => by rw [h]⟩
  | mul i j k =>
    intro x y X Y hy _
    show M.mul (y i) (y j) = y k ↔ x i * x j = x k
    rw [hy, hy, hy, num_mul M hM]
    exact ⟨fun h => num_inj M hM _ _ h, fun h => by rw [h]⟩
  | mem i j =>
    intro x y X Y hy hY
    show Y j (y i) ↔ X j (x i)
    rw [hy]
    exact hY j (x i)
  | imp p q ihp ihq =>
    intro x y X Y hy hY
    exact imp_congr (ihp x y X Y hy hY) (ihq x y X Y hy hY)
  | allNum i p ih =>
    intro x y X Y hy hY
    have hupd : ∀ b k, Function.update y i (numeral M b) k
        = numeral M (Function.update x i b k) := by
      intro b k
      by_cases hk : k = i
      · subst hk; simp only [Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hy]
    show (∀ a : D, holds M p (Function.update y i a) Y) ↔
      ∀ b : ℕ, holds standard p (Function.update x i b) X
    constructor
    · intro h b
      exact (ih (Function.update x i b) (Function.update y i (numeral M b)) X Y
        (hupd b) hY).1 (h _)
    · intro h a
      obtain ⟨b, rfl⟩ := num_surj M hM a
      exact (ih (Function.update x i b) (Function.update y i (numeral M b)) X Y
        (hupd b) hY).2 (h b)
  | allSet i p ih =>
    intro x y X Y hy hY
    show (∀ P : D → Prop, holds M p y (Function.update Y i P)) ↔
      ∀ Q : ℕ → Prop, holds standard p x (Function.update X i Q)
    constructor
    · intro h Q
      refine (ih x y (Function.update X i Q)
        (Function.update Y i (fun d => ∃ b, numeral M b = d ∧ Q b)) hy ?_).1 (h _)
      intro k a
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self]
        exact ⟨fun ⟨b, hb, hq⟩ => (num_inj M hM _ _ hb) ▸ hq, fun h => ⟨a, rfl, h⟩⟩
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
        exact hY k a
    · intro h P
      refine (ih x y (Function.update X i (fun a => P (numeral M a)))
        (Function.update Y i P) hy ?_).2 (h _)
      intro k a
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
        exact hY k a

theorem peano_standard : Peano standard :=
  ⟨Nat.succ_injective, fun x => Nat.succ_ne_zero x, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl,
    fun P h0 hs x => Nat.rec h0 (fun n ih => hs n ih) x⟩

theorem numeral_standard : ∀ n, numeral standard n = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => show Nat.succ (numeral standard n) = n + 1; rw [ih]

end OMA.P_mo_422515

theorem OMA.solution : type_of% @OMA.S_mo_422515.main := by
  intro p n
  constructor
  · intro h
    have h1 := h ℕ standard OMA.P_mo_422515.peano_standard
    simp only [OMA.P_mo_422515.numeral_standard] at h1
    exact h1
  · intro h D M hM
    exact (OMA.P_mo_422515.transfer M hM p (fun _ => n) (fun _ => numeral M n)
      (fun _ _ => False) (fun _ _ => False) (fun _ => rfl) (fun _ _ => Iff.rfl)).2 h
