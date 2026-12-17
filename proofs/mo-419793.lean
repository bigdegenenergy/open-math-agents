import OMAStatements.S_mo_419793

open OMA.S_mo_419793

namespace OMA.P_mo_419793

/-! ## Section A: Basic Group, Ring, Module, and Sum Lemmas -/

lemma ab_add_cancel_right (G : AbGroup) {x y z : G.Carrier} (h : G.add x z = G.add y z) : x = y := by
  have h1 := congrArg (fun w => G.add w (G.neg z)) h
  rw [G.add_assoc, G.add_assoc, G.add_comm z (G.neg z), G.add_left_neg, G.add_zero, G.add_zero] at h1
  exact h1

lemma ab_sub_self (G : AbGroup) (x : G.Carrier) : G.add x (G.neg x) = G.zero := by
  rw [G.add_comm]; exact G.add_left_neg x

lemma ab_eq_of_sub_eq_zero (G : AbGroup) {x y : G.Carrier} (h : G.add x (G.neg y) = G.zero) : x = y := by
  have h1 := congrArg (fun w => G.add w y) h
  rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h1
  exact h1

lemma ab_neg_zero (G : AbGroup) : G.neg G.zero = G.zero := by
  have h1 := G.zero_add (G.neg G.zero)
  have h2 : G.add G.zero (G.neg G.zero) = G.zero := ab_sub_self G G.zero
  exact h1.symm.trans h2

lemma ab_neg_neg (G : AbGroup) (x : G.Carrier) : G.neg (G.neg x) = x := by
  apply ab_add_cancel_right G (z := G.neg x)
  rw [G.add_left_neg, ab_sub_self]

lemma ab_neg_add (G : AbGroup) (x y : G.Carrier) : G.neg (G.add x y) = G.add (G.neg x) (G.neg y) := by
  apply ab_add_cancel_right G (z := G.add x y)
  rw [G.add_left_neg, G.add_assoc, ← G.add_assoc (G.neg y), G.add_comm (G.neg y) x, G.add_assoc x,
      G.add_left_neg, G.add_zero, G.add_left_neg]

lemma ab_add_rearr4 (G : AbGroup) (a b c d : G.Carrier) :
    G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
  rw [G.add_assoc, ← G.add_assoc b, G.add_comm b c, G.add_assoc c, ← G.add_assoc]

lemma mod_act_zero {A : CommRing} (M : Mod A) (r : A.Carrier) : M.act r M.zero = M.zero := by
  apply ab_add_cancel_right M.toAbGroup (z := M.act r M.zero)
  rw [← M.act_add, M.zero_add, M.zero_add]

lemma mod_zero_act {A : CommRing} (M : Mod A) (x : M.Carrier) : M.act A.zero x = M.zero := by
  apply ab_add_cancel_right M.toAbGroup (z := M.act A.zero x)
  rw [← M.add_act, A.zero_add, M.zero_add]

lemma mod_act_neg {A : CommRing} (M : Mod A) (r : A.Carrier) (x : M.Carrier) :
    M.act r (M.neg x) = M.neg (M.act r x) := by
  apply ab_add_cancel_right M.toAbGroup (z := M.act r x)
  rw [← M.act_add, M.add_left_neg, mod_act_zero, M.add_left_neg]

lemma mod_neg_act {A : CommRing} (M : Mod A) (r : A.Carrier) (x : M.Carrier) :
    M.act (A.neg r) x = M.neg (M.act r x) := by
  apply ab_add_cancel_right M.toAbGroup (z := M.act r x)
  rw [← M.add_act, A.add_left_neg, mod_zero_act, M.add_left_neg]

lemma mod_sub_act {A : CommRing} (M : Mod A) (r₁ r₂ : A.Carrier) (x : M.Carrier) :
    M.act (A.add r₁ (A.neg r₂)) x = M.add (M.act r₁ x) (M.neg (M.act r₂ x)) := by
  rw [M.add_act, mod_neg_act]

lemma ring_mul_zero (A : CommRing) (r : A.Carrier) : A.mul r A.zero = A.zero :=
  mod_act_zero (selfMod A) r

lemma ring_zero_mul (A : CommRing) (r : A.Carrier) : A.mul A.zero r = A.zero :=
  mod_zero_act (selfMod A) r

lemma ring_mul_neg (A : CommRing) (r x : A.Carrier) : A.mul r (A.neg x) = A.neg (A.mul r x) :=
  mod_act_neg (selfMod A) r x

lemma ring_neg_mul (A : CommRing) (r x : A.Carrier) : A.mul (A.neg r) x = A.neg (A.mul r x) :=
  mod_neg_act (selfMod A) r x

lemma ringPow_add (A : CommRing) (f : A.Carrier) (m n : Nat) :
    ringPow A f (m + n) = A.mul (ringPow A f m) (ringPow A f n) := by
  induction n with
  | zero => exact (A.mul_one _).symm
  | succ k ih =>
    change A.mul (ringPow A f (m + k)) f = A.mul (ringPow A f m) (A.mul (ringPow A f k) f)
    rw [ih, A.mul_assoc]

lemma ringPow_mul (A : CommRing) (g h : A.Carrier) (n : Nat) :
    ringPow A (A.mul g h) n = A.mul (ringPow A g n) (ringPow A h n) := by
  induction n with
  | zero => exact (A.one_mul A.one).symm
  | succ k ih =>
    change A.mul (ringPow A (A.mul g h) k) (A.mul g h) =
      A.mul (A.mul (ringPow A g k) g) (A.mul (ringPow A h k) h)
    rw [ih, A.mul_assoc, ← A.mul_assoc (ringPow A h k) g, A.mul_comm (ringPow A h k) g,
        A.mul_assoc g, ← A.mul_assoc]

lemma applySign_zero (G : AbGroup) (i : Nat) : applySign G i G.zero = G.zero := by
  dsimp only [applySign]
  cases i % 2 == 0 with
  | true => rfl
  | false => exact ab_neg_zero G

lemma applySign_add (G : AbGroup) (i : Nat) (x y : G.Carrier) :
    applySign G i (G.add x y) = G.add (applySign G i x) (applySign G i y) := by
  dsimp only [applySign]
  cases i % 2 == 0 with
  | true => rfl
  | false => exact ab_neg_add G x y

lemma applySign_neg (G : AbGroup) (i : Nat) (x : G.Carrier) :
    applySign G i (G.neg x) = G.neg (applySign G i x) := by
  dsimp only [applySign]
  cases i % 2 == 0 <;> rfl

lemma applySign_succ (G : AbGroup) (i : Nat) (x : G.Carrier) :
    applySign G (i + 1) x = G.neg (applySign G i x) := by
  dsimp only [applySign]
  have hmod : i % 2 = 0 ∨ i % 2 = 1 := by omega
  rcases hmod with h | h
  · have h1 : (i + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (i + 1) % 2 = 0 := by omega
    simp [h, h1, ab_neg_neg]

lemma applySign_self (G : AbGroup) (i : Nat) (x : G.Carrier) :
    applySign G i (applySign G i x) = x := by
  dsimp only [applySign]
  cases i % 2 == 0 with
  | true => rfl
  | false => exact ab_neg_neg G x

lemma applySign_add_idx (G : AbGroup) (i j : Nat) (x : G.Carrier) :
    applySign G (i + j) x = applySign G i (applySign G j x) := by
  induction i with
  | zero =>
    have h : 0 + j = j := by omega
    rw [h]; rfl
  | succ k ih =>
    have h : k + 1 + j = (k + j) + 1 := by omega
    rw [h, applySign_succ, ih, applySign_succ]

lemma applySign_act {A : CommRing} (M : Mod A) (i : Nat) (a : A.Carrier) (x : M.Carrier) :
    applySign M.toAbGroup i (M.act a x) = M.act a (applySign M.toAbGroup i x) := by
  dsimp only [applySign]
  cases i % 2 == 0 with
  | true => rfl
  | false => exact (mod_act_neg M a x).symm

lemma abFinSum_congr (G : AbGroup) (k : Nat) {f g : Fin k → G.Carrier} (h : ∀ i, f i = g i) :
    abFinSum G k f = abFinSum G k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)) =
      G.add (abFinSum G m (fun i => g i.castSucc)) (g (Fin.last m))
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

lemma abFinSum_eq_zero (G : AbGroup) (k : Nat) (f : Fin k → G.Carrier) (h : ∀ i, f i = G.zero) :
    abFinSum G k f = G.zero := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)) = G.zero
    rw [ih _ (fun i => h i.castSucc), h (Fin.last m), G.zero_add]

lemma abFinSum_add (G : AbGroup) (k : Nat) (f g : Fin k → G.Carrier) :
    abFinSum G k (fun i => G.add (f i) (g i)) = G.add (abFinSum G k f) (abFinSum G k g) := by
  induction k with
  | zero => exact (G.zero_add G.zero).symm
  | succ m ih =>
    change G.add (abFinSum G m (fun i => G.add (f i.castSucc) (g i.castSucc)))
        (G.add (f (Fin.last m)) (g (Fin.last m))) =
      G.add (G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)))
        (G.add (abFinSum G m (fun i => g i.castSucc)) (g (Fin.last m)))
    rw [ih, ab_add_rearr4]

lemma abFinSum_neg (G : AbGroup) (k : Nat) (f : Fin k → G.Carrier) :
    abFinSum G k (fun i => G.neg (f i)) = G.neg (abFinSum G k f) := by
  induction k with
  | zero => exact (ab_neg_zero G).symm
  | succ m ih =>
    change G.add (abFinSum G m (fun i => G.neg (f i.castSucc))) (G.neg (f (Fin.last m))) =
      G.neg (G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)))
    rw [ih, ← ab_neg_add]

lemma abFinSum_applySign (G : AbGroup) (k : Nat) (r : Nat) (f : Fin k → G.Carrier) :
    abFinSum G k (fun i => applySign G r (f i)) = applySign G r (abFinSum G k f) := by
  dsimp only [applySign]
  cases r % 2 == 0 with
  | true => rfl
  | false => exact abFinSum_neg G k f

lemma abFinSum_act {A : CommRing} (M : Mod A) (k : Nat) (a : A.Carrier) (f : Fin k → M.Carrier) :
    M.act a (abFinSum M.toAbGroup k f) = abFinSum M.toAbGroup k (fun i => M.act a (f i)) := by
  induction k with
  | zero => exact mod_act_zero M a
  | succ m ih =>
    change M.act a (M.add (abFinSum M.toAbGroup m (fun i => f i.castSucc)) (f (Fin.last m))) =
      M.add (abFinSum M.toAbGroup m (fun i => M.act a (f i.castSucc))) (M.act a (f (Fin.last m)))
    rw [M.act_add, ih]

lemma abFinSum_succ_head (G : AbGroup) (k : Nat) (f : Fin (k + 1) → G.Carrier) :
    abFinSum G (k + 1) f = G.add (f ⟨0, by omega⟩) (abFinSum G k (fun i => f i.succ)) := by
  induction k with
  | zero =>
    change G.add G.zero (f (Fin.last 0)) = G.add (f ⟨0, by omega⟩) G.zero
    have h0 : Fin.last 0 = (⟨0, by omega⟩ : Fin 1) := Fin.ext rfl
    rw [h0, G.zero_add, G.add_zero]
  | succ m ih =>
    change G.add (abFinSum G (m + 1) (fun i => f i.castSucc)) (f (Fin.last (m + 1))) =
      G.add (f ⟨0, by omega⟩) (G.add (abFinSum G m (fun i => f i.castSucc.succ)) (f (Fin.last m).succ))
    rw [ih (fun i => f i.castSucc)]
    have h0 : ((⟨0, by omega⟩ : Fin (m + 1)).castSucc) = (⟨0, by omega⟩ : Fin (m + 2)) := Fin.ext rfl
    have h1 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
    have h2 : (fun i : Fin m => f i.succ.castSucc) = (fun i : Fin m => f i.castSucc.succ) := by
      funext i; congr 1
    rw [h0, h1, h2, G.add_assoc]

lemma abFinSum_swap (G : AbGroup) (m n : Nat) (F : Fin m → Fin n → G.Carrier) :
    abFinSum G m (fun i => abFinSum G n (fun j => F i j)) =
    abFinSum G n (fun j => abFinSum G m (fun i => F i j)) := by
  induction m with
  | zero =>
    change G.zero = abFinSum G n (fun _ => G.zero)
    exact (abFinSum_eq_zero G n _ (fun _ => rfl)).symm
  | succ k ih =>
    change G.add (abFinSum G k (fun i => abFinSum G n (fun j => F i.castSucc j)))
        (abFinSum G n (fun j => F (Fin.last k) j)) =
      abFinSum G n (fun j => G.add (abFinSum G k (fun i => F i.castSucc j)) (F (Fin.last k) j))
    rw [ih, ← abFinSum_add]

lemma abFinSum_single (G : AbGroup) (k : Nat) (i₀ : Fin k) (f : Fin k → G.Carrier)
    (h : ∀ i, i ≠ i₀ → f i = G.zero) :
    abFinSum G k f = f i₀ := by
  induction k with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    change G.add (abFinSum G m (fun i => f i.castSucc)) (f (Fin.last m)) = f i₀
    by_cases hlast : i₀ = Fin.last m
    · subst hlast
      have h0 : abFinSum G m (fun i => f i.castSucc) = G.zero :=
        abFinSum_eq_zero G m _ (fun i => h i.castSucc (fun heq => by
          have hv := congrArg Fin.val heq
          have hi := i.isLt
          change i.val = m at hv
          omega))
      rw [h0, G.zero_add]
    · have hlt : i₀.val < m := by
        have h1 := i₀.isLt
        have h2 : i₀.val ≠ m := fun heq => hlast (Fin.ext heq)
        omega
      have hlast0 : f (Fin.last m) = G.zero := h (Fin.last m) (Ne.symm hlast)
      have heq0 : i₀ = (⟨i₀.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
      rw [hlast0, G.add_zero]
      have hrec := ih ⟨i₀.val, hlt⟩ (fun i => f i.castSucc) (fun i hi =>
        h i.castSucc (fun hc => hi (Fin.ext (by
          have hv := congrArg Fin.val hc
          exact hv))))
      rw [hrec]
      exact congrArg f heq0.symm

lemma abFinSum_double_cancel (G : AbGroup) (n : Nat) (F : Fin (n + 2) → Fin (n + 1) → G.Carrier)
    (h : ∀ (i j : Fin (n + 1)), i.val ≤ j.val → F j.succ i = G.neg (F i.castSucc j)) :
    abFinSum G (n + 2) (fun a => abFinSum G (n + 1) (fun b => F a b)) = G.zero := by
  let L : Fin (n + 2) → Fin (n + 1) → G.Carrier :=
    fun a b => if b.val < a.val then F a b else G.zero
  let U : Fin (n + 2) → Fin (n + 1) → G.Carrier :=
    fun a b => if a.val ≤ b.val then F a b else G.zero
  have hsplit : ∀ a b, F a b = G.add (L a b) (U a b) := fun a b => by
    dsimp only [L, U]
    by_cases hba : b.val < a.val
    · have hnot : ¬ (a.val ≤ b.val) := by omega
      rw [if_pos hba, if_neg hnot, G.add_zero]
    · have hle : a.val ≤ b.val := by omega
      rw [if_neg hba, if_pos hle, G.zero_add]
  have hsum : abFinSum G (n + 2) (fun a => abFinSum G (n + 1) (fun b => F a b)) =
      G.add (abFinSum G (n + 2) (fun a => abFinSum G (n + 1) (fun b => L a b)))
            (abFinSum G (n + 2) (fun a => abFinSum G (n + 1) (fun b => U a b))) := by
    rw [← abFinSum_add]
    apply abFinSum_congr; intro a
    rw [← abFinSum_add]
    apply abFinSum_congr; intro b
    exact hsplit a b
  have hL : abFinSum G (n + 2) (fun a => abFinSum G (n + 1) (fun b => L a b)) =
      abFinSum G (n + 1) (fun i => abFinSum G (n + 1) (fun j => L j.succ i)) := by
    rw [abFinSum_succ_head]
    have hL0 : abFinSum G (n + 1) (fun b => L ⟨0, by omega⟩ b) = G.zero :=
      abFinSum_eq_zero G (n + 1) _ (fun b => by
        dsimp only [L]
        have hnot : ¬ (b.val < 0) := by omega
        exact if_neg hnot)
    rw [hL0, G.zero_add, abFinSum_swap]
  have hU : abFinSum G (n + 2) (fun a => abFinSum G (n + 1) (fun b => U a b)) =
      abFinSum G (n + 1) (fun i => abFinSum G (n + 1) (fun j => U i.castSucc j)) := by
    change G.add (abFinSum G (n + 1) (fun i => abFinSum G (n + 1) (fun j => U i.castSucc j)))
        (abFinSum G (n + 1) (fun b => U (Fin.last (n + 1)) b)) =
      abFinSum G (n + 1) (fun i => abFinSum G (n + 1) (fun j => U i.castSucc j))
    have hUlast : abFinSum G (n + 1) (fun b => U (Fin.last (n + 1)) b) = G.zero :=
      abFinSum_eq_zero G (n + 1) _ (fun b => by
        dsimp only [U]
        have hb := b.isLt
        have hnot : ¬ ((Fin.last (n + 1)).val ≤ b.val) := by
          change ¬ (n + 1 ≤ b.val); omega
        exact if_neg hnot)
    rw [hUlast, G.add_zero]
  rw [hsum, hL, hU, ← abFinSum_add]
  apply abFinSum_eq_zero; intro i
  rw [← abFinSum_add]
  apply abFinSum_eq_zero; intro j
  dsimp only [L, U]
  by_cases hij : i.val ≤ j.val
  · have hlt : i.val < j.succ.val := by
      change i.val < j.val + 1; omega
    have hle : i.castSucc.val ≤ j.val := hij
    rw [if_pos hlt, if_pos hle, h i j hij, G.add_left_neg]
  · have hnot1 : ¬ (i.val < j.succ.val) := by
      change ¬ (i.val < j.val + 1); omega
    have hnot2 : ¬ (i.castSucc.val ≤ j.val) := hij
    rw [if_neg hnot1, if_neg hnot2, G.zero_add]

/-! ## Section B: ModHom, SubMod, QuotMod, ModTensor, and ProdMod Helpers -/

lemma abHom_ext {A B : AbGroup} {f g : AbHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g
  have hf : _ = _ := funext h
  subst hf
  rfl

lemma modHom_ext {A : CommRing} {M N : Mod A} {f g : ModHom M N} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f with | mk fAb fAct =>
  cases g with | mk gAb gAct =>
  have hAb : fAb = gAb := abHom_ext h
  subst hAb
  rfl

def modHomComp {A : CommRing} {L M N : Mod A} (g : ModHom M N) (f : ModHom L M) : ModHom L N where
  toFun := fun x => g.toFun (f.toFun x)
  map_zero := by rw [f.map_zero, g.map_zero]
  map_add := fun x y => by rw [f.map_add, g.map_add]
  map_neg := fun x => by rw [f.map_neg, g.map_neg]
  map_act := fun a x => by rw [f.map_act, g.map_act]

def modHomZero {A : CommRing} (M N : Mod A) : ModHom M N where
  toFun := fun _ => N.zero
  map_zero := rfl
  map_add := fun _ _ => (N.zero_add N.zero).symm
  map_neg := fun _ => (ab_neg_zero N.toAbGroup).symm
  map_act := fun a _ => (mod_act_zero N a).symm

def modHomSign {A : CommRing} {M N : Mod A} (i : Nat) (f : ModHom M N) : ModHom M N where
  toFun := fun x => applySign N.toAbGroup i (f.toFun x)
  map_zero := by rw [f.map_zero, applySign_zero]
  map_add := fun x y => by rw [f.map_add, applySign_add]
  map_neg := fun x => by rw [f.map_neg, applySign_neg]
  map_act := fun a x => by rw [f.map_act, applySign_act]

lemma abFinSum_modHom {A : CommRing} {M N : Mod A} (f : ModHom M N) (k : Nat) (g : Fin k → M.Carrier) :
    f.toFun (abFinSum M.toAbGroup k g) = abFinSum N.toAbGroup k (fun i => f.toFun (g i)) := by
  induction k with
  | zero => exact f.map_zero
  | succ m ih =>
    change f.toFun (M.add (abFinSum M.toAbGroup m (fun i => g i.castSucc)) (g (Fin.last m))) =
      N.add (abFinSum N.toAbGroup m (fun i => f.toFun (g i.castSucc))) (f.toFun (g (Fin.last m)))
    rw [f.map_add, ih]

lemma applySign_modHom {A : CommRing} {M N : Mod A} (f : ModHom M N) (i : Nat) (x : M.Carrier) :
    f.toFun (applySign M.toAbGroup i x) = applySign N.toAbGroup i (f.toFun x) := by
  dsimp only [applySign]
  cases i % 2 == 0 with
  | true => rfl
  | false => exact f.map_neg x

lemma modHom_inj_of_ker {A : CommRing} {M N : Mod A} (f : ModHom M N)
    (hker : ∀ x, f.toFun x = N.zero → x = M.zero) (x y : M.Carrier)
    (h : f.toFun x = f.toFun y) : x = y := by
  apply ab_eq_of_sub_eq_zero M.toAbGroup
  apply hker
  rw [f.map_add, f.map_neg, h, ab_sub_self]

def zeroMod (A : CommRing) : Mod A where
  Carrier := PUnit
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  act := fun _ _ => PUnit.unit
  act_add := fun _ _ _ => rfl
  add_act := fun _ _ _ => rfl
  mul_act := fun _ _ _ => rfl
  one_act := fun _ => rfl

structure SubModProp {A : CommRing} (M : Mod A) (P : M.Carrier → Prop) : Prop where
  zero_mem : P M.zero
  add_mem : ∀ {x y}, P x → P y → P (M.add x y)
  neg_mem : ∀ {x}, P x → P (M.neg x)
  act_mem : ∀ (a : A.Carrier) {x}, P x → P (M.act a x)

def SubMod {A : CommRing} (M : Mod A) (P : M.Carrier → Prop) (hP : SubModProp M P) : Mod A where
  Carrier := Subtype P
  zero := ⟨M.zero, hP.zero_mem⟩
  add := fun x y => ⟨M.add x.1 y.1, hP.add_mem x.2 y.2⟩
  neg := fun x => ⟨M.neg x.1, hP.neg_mem x.2⟩
  add_assoc := fun x y z => Subtype.ext (M.add_assoc x.1 y.1 z.1)
  zero_add := fun x => Subtype.ext (M.zero_add x.1)
  add_zero := fun x => Subtype.ext (M.add_zero x.1)
  add_left_neg := fun x => Subtype.ext (M.add_left_neg x.1)
  add_comm := fun x y => Subtype.ext (M.add_comm x.1 y.1)
  act := fun a x => ⟨M.act a x.1, hP.act_mem a x.2⟩
  act_add := fun a x y => Subtype.ext (M.act_add a x.1 y.1)
  add_act := fun a b x => Subtype.ext (M.add_act a b x.1)
  mul_act := fun a b x => Subtype.ext (M.mul_act a b x.1)
  one_act := fun x => Subtype.ext (M.one_act x.1)

def subModIncl {A : CommRing} (M : Mod A) (P : M.Carrier → Prop) (hP : SubModProp M P) :
    ModHom (SubMod M P hP) M where
  toFun := Subtype.val
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

def quotModSetoid {A : CommRing} (M : Mod A) (P : M.Carrier → Prop) (hP : SubModProp M P) :
    Setoid M.Carrier where
  r := fun x y => P (M.add x (M.neg y))
  iseqv :=
    { refl := fun x => by rw [ab_sub_self M.toAbGroup]; exact hP.zero_mem
      symm := fun {x y} h => by
        have h1 := hP.neg_mem h
        rw [ab_neg_add M.toAbGroup, ab_neg_neg M.toAbGroup, M.add_comm] at h1
        exact h1
      trans := fun {x y z} hxy hyz => by
        have h1 := hP.add_mem hxy hyz
        have heq : M.add (M.add x (M.neg y)) (M.add y (M.neg z)) = M.add x (M.neg z) := by
          rw [M.add_assoc, ← M.add_assoc (M.neg y), M.add_left_neg, M.zero_add]
        rw [heq] at h1
        exact h1 }

def QuotMod {A : CommRing} (M : Mod A) (P : M.Carrier → Prop) (hP : SubModProp M P) : Mod A where
  Carrier := Quotient (quotModSetoid M P hP)
  zero := Quotient.mk _ M.zero
  add := Quotient.lift₂ (fun x y => Quotient.mk _ (M.add x y)) (fun x₁ y₁ x₂ y₂ hx hy => by
    apply Quotient.sound
    change P (M.add (M.add x₁ y₁) (M.neg (M.add x₂ y₂)))
    have heq : M.add (M.add x₁ y₁) (M.neg (M.add x₂ y₂)) =
        M.add (M.add x₁ (M.neg x₂)) (M.add y₁ (M.neg y₂)) := by
      rw [ab_neg_add M.toAbGroup, ab_add_rearr4]
    rw [heq]
    exact hP.add_mem hx hy)
  neg := Quotient.lift (fun x => Quotient.mk _ (M.neg x)) (fun x₁ x₂ hx => by
    apply Quotient.sound
    change P (M.add (M.neg x₁) (M.neg (M.neg x₂)))
    have heq : M.add (M.neg x₁) (M.neg (M.neg x₂)) = M.neg (M.add x₁ (M.neg x₂)) := by
      rw [ab_neg_add M.toAbGroup]
    rw [heq]
    exact hP.neg_mem hx)
  add_assoc := fun a b c => by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    exact congrArg (Quotient.mk _) (M.add_assoc x y z)
  zero_add := Quotient.ind (fun x => congrArg (Quotient.mk _) (M.zero_add x))
  add_zero := Quotient.ind (fun x => congrArg (Quotient.mk _) (M.add_zero x))
  add_left_neg := Quotient.ind (fun x => congrArg (Quotient.mk _) (M.add_left_neg x))
  add_comm := fun a b => by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    exact congrArg (Quotient.mk _) (M.add_comm x y)
  act := fun r => Quotient.lift (fun x => Quotient.mk _ (M.act r x)) (fun x₁ x₂ hx => by
    apply Quotient.sound
    change P (M.add (M.act r x₁) (M.neg (M.act r x₂)))
    rw [← mod_act_neg, ← M.act_add]
    exact hP.act_mem r hx)
  act_add := fun r a b => by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    exact congrArg (Quotient.mk _) (M.act_add r x y)
  add_act := fun r s a => by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk _) (M.add_act r s x)
  mul_act := fun r s a => by
    induction a using Quotient.ind with | _ x =>
    exact congrArg (Quotient.mk _) (M.mul_act r s x)
  one_act := Quotient.ind (fun x => congrArg (Quotient.mk _) (M.one_act x))

def quotModProj {A : CommRing} (M : Mod A) (P : M.Carrier → Prop) (hP : SubModProp M P) :
    ModHom M (QuotMod M P hP) where
  toFun := Quotient.mk _
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

lemma quotModProj_eq_zero_iff {A : CommRing} (M : Mod A) (P : M.Carrier → Prop) (hP : SubModProp M P)
    (x : M.Carrier) :
    (quotModProj M P hP).toFun x = (QuotMod M P hP).zero ↔ P x := by
  constructor
  · intro h
    have hx := Quotient.exact h
    change P (M.add x (M.neg M.zero)) at hx
    rw [ab_neg_zero M.toAbGroup, M.add_zero] at hx
    exact hx
  · intro hx
    apply Quotient.sound
    change P (M.add x (M.neg M.zero))
    rw [ab_neg_zero M.toAbGroup, M.add_zero]
    exact hx

lemma tensorPure_zero_left {A : CommRing} (M N : Mod A) (n : N.Carrier) :
    @tensorPure A M N M.zero n = (ModTensor A M N).zero := by
  let T := TensorAb A M N
  have h1 : @tensorPure A M N M.zero n =
      T.add (@tensorPure A M N M.zero n) (@tensorPure A M N M.zero n) := by
    have hr := Quot.sound (AbCong.rel (@TensorRel.add_left A M N M.zero M.zero n))
    rw [M.zero_add] at hr; exact hr
  exact (ab_add_cancel_right T (x := T.zero) (y := @tensorPure A M N M.zero n)
    (z := @tensorPure A M N M.zero n) (by rw [T.zero_add]; exact h1)).symm

lemma tensorPure_zero_right {A : CommRing} (M N : Mod A) (m : M.Carrier) :
    @tensorPure A M N m N.zero = (ModTensor A M N).zero := by
  let T := TensorAb A M N
  have h1 : @tensorPure A M N m N.zero =
      T.add (@tensorPure A M N m N.zero) (@tensorPure A M N m N.zero) := by
    have hr := Quot.sound (AbCong.rel (@TensorRel.add_right A M N m N.zero N.zero))
    rw [N.zero_add] at hr; exact hr
  exact (ab_add_cancel_right T (x := T.zero) (y := @tensorPure A M N m N.zero)
    (z := @tensorPure A M N m N.zero) (by rw [T.zero_add]; exact h1)).symm

lemma tensorPure_add_left {A : CommRing} (M N : Mod A) (m₁ m₂ : M.Carrier) (n : N.Carrier) :
    @tensorPure A M N (M.add m₁ m₂) n =
      (ModTensor A M N).add (@tensorPure A M N m₁ n) (@tensorPure A M N m₂ n) :=
  Quot.sound (AbCong.rel (@TensorRel.add_left A M N m₁ m₂ n))

lemma tensorPure_add_right {A : CommRing} (M N : Mod A) (m : M.Carrier) (n₁ n₂ : N.Carrier) :
    @tensorPure A M N m (N.add n₁ n₂) =
      (ModTensor A M N).add (@tensorPure A M N m n₁) (@tensorPure A M N m n₂) :=
  Quot.sound (AbCong.rel (@TensorRel.add_right A M N m n₁ n₂))

lemma tensorPure_neg_left {A : CommRing} (M N : Mod A) (m : M.Carrier) (n : N.Carrier) :
    @tensorPure A M N (M.neg m) n = (ModTensor A M N).neg (@tensorPure A M N m n) := by
  apply ab_add_cancel_right (TensorAb A M N) (z := @tensorPure A M N m n)
  have hadd : (TensorAb A M N).add (@tensorPure A M N (M.neg m) n) (@tensorPure A M N m n) =
      @tensorPure A M N (M.add (M.neg m) m) n :=
    (tensorPure_add_left M N (M.neg m) m n).symm
  exact hadd.trans ((congrArg (fun a => @tensorPure A M N a n) (M.add_left_neg m)).trans
    ((tensorPure_zero_left M N n).trans ((TensorAb A M N).add_left_neg _).symm))

lemma tensorPure_neg_right {A : CommRing} (M N : Mod A) (m : M.Carrier) (n : N.Carrier) :
    @tensorPure A M N m (N.neg n) = (ModTensor A M N).neg (@tensorPure A M N m n) := by
  apply ab_add_cancel_right (TensorAb A M N) (z := @tensorPure A M N m n)
  have hadd : (TensorAb A M N).add (@tensorPure A M N m (N.neg n)) (@tensorPure A M N m n) =
      @tensorPure A M N m (N.add (N.neg n) n) :=
    (tensorPure_add_right M N m (N.neg n) n).symm
  exact hadd.trans ((congrArg (@tensorPure A M N m) (N.add_left_neg n)).trans
    ((tensorPure_zero_right M N m).trans ((TensorAb A M N).add_left_neg _).symm))

lemma tensorPure_act_mid {A : CommRing} (M N : Mod A) (a : A.Carrier) (m : M.Carrier) (n : N.Carrier) :
    @tensorPure A M N (M.act a m) n = @tensorPure A M N m (N.act a n) :=
  Quot.sound (AbCong.rel (@TensorRel.act_mid A M N a m n))

lemma tensorPure_abFinSum_left {A : CommRing} (M N : Mod A) (k : Nat) (f : Fin k → M.Carrier)
    (n : N.Carrier) :
    @tensorPure A M N (abFinSum M.toAbGroup k f) n =
      abFinSum (TensorAb A M N) k (fun i => @tensorPure A M N (f i) n) := by
  induction k with
  | zero => exact tensorPure_zero_left M N n
  | succ m ih =>
    change @tensorPure A M N (M.add (abFinSum M.toAbGroup m (fun i => f i.castSucc)) (f (Fin.last m))) n =
      (TensorAb A M N).add (abFinSum (TensorAb A M N) m (fun i => @tensorPure A M N (f i.castSucc) n))
        (@tensorPure A M N (f (Fin.last m)) n)
    rw [tensorPure_add_left, ih]; rfl

lemma tensorPure_abFinSum_right {A : CommRing} (M N : Mod A) (k : Nat) (m : M.Carrier)
    (g : Fin k → N.Carrier) :
    @tensorPure A M N m (abFinSum N.toAbGroup k g) =
      abFinSum (TensorAb A M N) k (fun i => @tensorPure A M N m (g i)) := by
  induction k with
  | zero => exact tensorPure_zero_right M N m
  | succ l ih =>
    change @tensorPure A M N m (N.add (abFinSum N.toAbGroup l (fun i => g i.castSucc)) (g (Fin.last l))) =
      (TensorAb A M N).add (abFinSum (TensorAb A M N) l (fun i => @tensorPure A M N m (g i.castSucc)))
        (@tensorPure A M N m (g (Fin.last l)))
    rw [tensorPure_add_right, ih]; rfl

def tensorLiftMod {A : CommRing} (M N P : Mod A)
    (f : M.Carrier → N.Carrier → P.Carrier)
    (hl : ∀ m₁ m₂ n, f (M.add m₁ m₂) n = P.add (f m₁ n) (f m₂ n))
    (hr : ∀ m n₁ n₂, f m (N.add n₁ n₂) = P.add (f m n₁) (f m n₂))
    (ha : ∀ a m n, f (M.act a m) n = f m (N.act a n))
    (hact : ∀ a m n, f (M.act a m) n = P.act a (f m n)) :
    ModHom (ModTensor A M N) P where
  toAbHom := tensorLift f hl hr ha
  map_act := fun a x =>
    (tensor_eq_of_pure
      { toFun := fun z => (tensorLift f hl hr ha).toFun ((tensorActHom M N a).toFun z)
        map_zero := by rw [(tensorActHom M N a).map_zero, (tensorLift f hl hr ha).map_zero]
        map_add := fun u v => by rw [(tensorActHom M N a).map_add, (tensorLift f hl hr ha).map_add]
        map_neg := fun u => by rw [(tensorActHom M N a).map_neg, (tensorLift f hl hr ha).map_neg] }
      { toFun := fun z => P.act a ((tensorLift f hl hr ha).toFun z)
        map_zero := by rw [(tensorLift f hl hr ha).map_zero, mod_act_zero]
        map_add := fun u v => by rw [(tensorLift f hl hr ha).map_add, P.act_add]
        map_neg := fun u => by rw [(tensorLift f hl hr ha).map_neg, mod_act_neg] }
      (fun m n => hact a m n)).down x

lemma modHom_tensor_ext {A : CommRing} {M N P : Mod A}
    {f g : ModHom (ModTensor A M N) P}
    (h : ∀ m n, f.toFun (@tensorPure A M N m n) = g.toFun (@tensorPure A M N m n)) :
    f = g :=
  modHom_ext (tensor_eq_of_pure f.toAbHom g.toAbHom h).down

lemma modTensorMap_comp {A : CommRing} {M₁ M₂ M₃ N₁ N₂ N₃ : Mod A}
    (f₂ : ModHom M₂ M₃) (f₁ : ModHom M₁ M₂) (g₂ : ModHom N₂ N₃) (g₁ : ModHom N₁ N₂) :
    modTensorMap (modHomComp f₂ f₁) (modHomComp g₂ g₁) =
      modHomComp (modTensorMap f₂ g₂) (modTensorMap f₁ g₁) := by
  apply modHom_tensor_ext; intro m n; rfl

lemma isZeroMod_tensor_zeroMod {A : CommRing} (B : Mod A) :
    IsZeroMod (ModTensor A (zeroMod A) B) := by
  intro x
  have h : ModHom.id (ModTensor A (zeroMod A) B) = modHomZero _ _ := by
    apply modHom_tensor_ext; intro m n
    cases m
    exact tensorPure_zero_left (zeroMod A) B n
  exact congrArg (fun f => f.toFun x) h

lemma isModExactAt_comp_iso {A : CommRing} {L M N L' M' N' : Mod A}
    (f : ModHom L M) (g : ModHom M N)
    (f' : ModHom L' M') (g' : ModHom M' N')
    (eL : ModHom L L') (eM : ModHom M M') (eN : ModHom N N')
    (heL : IsModIso eL) (heM : IsModIso eM) (heN : IsModIso eN)
    (hf : ∀ l, eM.toFun (f.toFun l) = f'.toFun (eL.toFun l))
    (hg : ∀ m, eN.toFun (g.toFun m) = g'.toFun (eM.toFun m))
    (hex : IsModExactAt f g) :
    IsModExactAt f' g' := by
  rcases heL with ⟨eL', _, hL2⟩
  rcases heM with ⟨eM', _, hM2⟩
  rcases heN with ⟨eN', hN1, _⟩
  intro m'
  constructor
  · intro hm'
    have hm : g.toFun (eM'.toFun m') = N.zero := by
      have := congrArg eN'.toFun (hg (eM'.toFun m'))
      rw [hM2, hm', eN'.map_zero, hN1] at this
      exact this
    rcases (hex (eM'.toFun m')).mp hm with ⟨l, hl⟩
    refine ⟨eL.toFun l, ?_⟩
    rw [← hf l, hl, hM2]
  · rintro ⟨l', rfl⟩
    have hl : g.toFun (f.toFun (eL'.toFun l')) = N.zero :=
      (hex (f.toFun (eL'.toFun l'))).mpr ⟨eL'.toFun l', rfl⟩
    have := congrArg eN.toFun hl
    rw [hg, hf, hL2, eN.map_zero] at this
    exact this

def ProdMod (A : CommRing) (k : Nat) (N : Fin k → Mod A) : Mod A where
  Carrier := ∀ i : Fin k, (N i).Carrier
  zero := fun i => (N i).zero
  add := fun x y i => (N i).add (x i) (y i)
  neg := fun x i => (N i).neg (x i)
  add_assoc := fun x y z => funext fun i => (N i).add_assoc (x i) (y i) (z i)
  zero_add := fun x => funext fun i => (N i).zero_add (x i)
  add_zero := fun x => funext fun i => (N i).add_zero (x i)
  add_left_neg := fun x => funext fun i => (N i).add_left_neg (x i)
  add_comm := fun x y => funext fun i => (N i).add_comm (x i) (y i)
  act := fun a x i => (N i).act a (x i)
  act_add := fun a x y => funext fun i => (N i).act_add a (x i) (y i)
  add_act := fun a b x => funext fun i => (N i).add_act a b (x i)
  mul_act := fun a b x => funext fun i => (N i).mul_act a b (x i)
  one_act := fun x => funext fun i => (N i).one_act (x i)

def prodModProj {A : CommRing} {k : Nat} (N : Fin k → Mod A) (i : Fin k) :
    ModHom (ProdMod A k N) (N i) where
  toFun := fun x => x i
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl
  map_act := fun _ _ => rfl

def prodModInj {A : CommRing} {k : Nat} (N : Fin k → Mod A) (i : Fin k) :
    ModHom (N i) (ProdMod A k N) where
  toFun := fun x j => if h : i = j then h ▸ x else (N j).zero
  map_zero := funext fun j => by
    by_cases h : i = j
    · subst h
      change (if h : i = i then h ▸ (N i).zero else (N i).zero) = (N i).zero
      rw [dif_pos rfl]
    · change (if h : i = j then h ▸ (N i).zero else (N j).zero) = (N j).zero
      rw [dif_neg h]
  map_add := fun x y => funext fun j => by
    by_cases h : i = j
    · subst h
      change (if h : i = i then h ▸ (N i).add x y else (N i).zero) =
        (N i).add (if h : i = i then h ▸ x else (N i).zero) (if h : i = i then h ▸ y else (N i).zero)
      simp
    · change (if h : i = j then h ▸ (N i).add x y else (N j).zero) =
        (N j).add (if h : i = j then h ▸ x else (N j).zero) (if h : i = j then h ▸ y else (N j).zero)
      simp [h, (N j).zero_add]
  map_neg := fun x => funext fun j => by
    by_cases h : i = j
    · subst h
      change (if h : i = i then h ▸ (N i).neg x else (N i).zero) =
        (N i).neg (if h : i = i then h ▸ x else (N i).zero)
      simp
    · change (if h : i = j then h ▸ (N i).neg x else (N j).zero) =
        (N j).neg (if h : i = j then h ▸ x else (N j).zero)
      simp [h, ab_neg_zero (N j).toAbGroup]
  map_act := fun a x => funext fun j => by
    by_cases h : i = j
    · subst h
      change (if h : i = i then h ▸ (N i).act a x else (N i).zero) =
        (N i).act a (if h : i = i then h ▸ x else (N i).zero)
      simp
    · change (if h : i = j then h ▸ (N i).act a x else (N j).zero) =
        (N j).act a (if h : i = j then h ▸ x else (N j).zero)
      simp [h, mod_act_zero]

lemma abFinSum_prodMod {A : CommRing} {k : Nat} (N : Fin k → Mod A) (m : Nat)
    (g : Fin m → (ProdMod A k N).Carrier) (j : Fin k) :
    abFinSum (ProdMod A k N).toAbGroup m g j =
      abFinSum (N j).toAbGroup m (fun i => g i j) := by
  induction m with
  | zero => rfl
  | succ l ih =>
    change (N j).add (abFinSum (ProdMod A k N).toAbGroup l (fun i => g i.castSucc) j) (g (Fin.last l) j) =
      (N j).add (abFinSum (N j).toAbGroup l (fun i => g i.castSucc j)) (g (Fin.last l) j)
    rw [ih]

lemma prodMod_sum_inj {A : CommRing} {k : Nat} (N : Fin k → Mod A) (v : (ProdMod A k N).Carrier) :
    abFinSum (ProdMod A k N).toAbGroup k (fun i => (prodModInj N i).toFun (v i)) = v := by
  funext j
  rw [abFinSum_prodMod]
  have hsingle := abFinSum_single (N j).toAbGroup k j (fun i => (prodModInj N i).toFun (v i) j)
    (fun i hi => by
      change (if h : i = j then h ▸ v i else (N j).zero) = (N j).zero
      rw [dif_neg hi])
  rw [hsingle]
  change (if h : j = j then h ▸ v j else (N j).zero) = v j
  rw [dif_pos rfl]

def tensorProdModFwd {A : CommRing} (M : Mod A) (k : Nat) (N : Fin k → Mod A) :
    ModHom (ModTensor A M (ProdMod A k N)) (ProdMod A k (fun i => ModTensor A M (N i))) :=
  tensorLiftMod M (ProdMod A k N) (ProdMod A k (fun i => ModTensor A M (N i)))
    (fun m v i => @tensorPure A M (N i) m (v i))
    (fun m₁ m₂ v => funext fun i => tensorPure_add_left M (N i) m₁ m₂ (v i))
    (fun m v₁ v₂ => funext fun i => tensorPure_add_right M (N i) m (v₁ i) (v₂ i))
    (fun a m v => funext fun i => tensorPure_act_mid M (N i) a m (v i))
    (fun a m v => funext fun i => rfl)

def tensorProdModBwd {A : CommRing} (M : Mod A) (k : Nat) (N : Fin k → Mod A) :
    ModHom (ProdMod A k (fun i => ModTensor A M (N i))) (ModTensor A M (ProdMod A k N)) where
  toFun := fun w =>
    abFinSum (ModTensor A M (ProdMod A k N)).toAbGroup k
      (fun i => (modTensorMap (ModHom.id M) (prodModInj N i)).toFun (w i))
  map_zero := by
    apply abFinSum_eq_zero; intro i
    exact (modTensorMap (ModHom.id M) (prodModInj N i)).map_zero
  map_add := fun w₁ w₂ => by
    rw [← abFinSum_add]
    apply abFinSum_congr; intro i
    exact (modTensorMap (ModHom.id M) (prodModInj N i)).map_add (w₁ i) (w₂ i)
  map_neg := fun w => by
    rw [← abFinSum_neg]
    apply abFinSum_congr; intro i
    exact (modTensorMap (ModHom.id M) (prodModInj N i)).map_neg (w i)
  map_act := fun a w => by
    rw [abFinSum_act]
    apply abFinSum_congr; intro i
    exact (modTensorMap (ModHom.id M) (prodModInj N i)).map_act a (w i)

lemma tensorProdMod_iso {A : CommRing} (M : Mod A) (k : Nat) (N : Fin k → Mod A) :
    (∀ x, (tensorProdModBwd M k N).toFun ((tensorProdModFwd M k N).toFun x) = x) ∧
    (∀ y, (tensorProdModFwd M k N).toFun ((tensorProdModBwd M k N).toFun y) = y) := by
  constructor
  · have hcomp : modHomComp (tensorProdModBwd M k N) (tensorProdModFwd M k N) =
        ModHom.id (ModTensor A M (ProdMod A k N)) := by
      apply modHom_tensor_ext; intro m v
      change abFinSum (TensorAb A M (ProdMod A k N)) k
          (fun i => @tensorPure A M (ProdMod A k N) m ((prodModInj N i).toFun (v i))) =
        @tensorPure A M (ProdMod A k N) m v
      rw [← tensorPure_abFinSum_right, prodMod_sum_inj]
    intro x; exact congrArg (fun f => f.toFun x) hcomp
  · intro y
    funext j
    have hcomp_eq : (fun i => (tensorProdModFwd M k N).toFun
        ((modTensorMap (ModHom.id M) (prodModInj N i)).toFun (y i)) j) =
        (fun i => if h : i = j then h ▸ y i else (ModTensor A M (N j)).zero) := by
      funext i
      have hmap : modHomComp (prodModProj (fun l => ModTensor A M (N l)) j)
          (modHomComp (tensorProdModFwd M k N) (modTensorMap (ModHom.id M) (prodModInj N i))) =
          if h : i = j then
            (by subst h; exact ModHom.id (ModTensor A M (N i)))
          else
            modHomZero (ModTensor A M (N i)) (ModTensor A M (N j)) := by
        by_cases h : i = j
        · subst h
          rw [dif_pos rfl]
          apply modHom_tensor_ext; intro m x
          change @tensorPure A M (N i) m ((prodModInj N i).toFun x i) = @tensorPure A M (N i) m x
          dsimp only [prodModInj]
          rw [dif_pos rfl]
        · rw [dif_neg h]
          apply modHom_tensor_ext; intro m x
          change @tensorPure A M (N j) m ((prodModInj N i).toFun x j) = (ModTensor A M (N j)).zero
          dsimp only [prodModInj]
          rw [dif_neg h, tensorPure_zero_right]
      have hres := congrArg (fun f => f.toFun (y i)) hmap
      by_cases h : i = j
      · rw [dif_pos h] at hres ⊢
        subst h
        exact hres
      · rw [dif_neg h] at hres ⊢
        exact hres
    change (tensorProdModFwd M k N).toFun
      (abFinSum (ModTensor A M (ProdMod A k N)).toAbGroup k
        (fun i => (modTensorMap (ModHom.id M) (prodModInj N i)).toFun (y i))) j = y j
    rw [abFinSum_modHom (tensorProdModFwd M k N), abFinSum_prodMod, hcomp_eq]
    have hsingle := abFinSum_single (ModTensor A M (N j)).toAbGroup k j
      (fun i => if h : i = j then h ▸ y i else (ModTensor A M (N j)).zero)
      (fun i hi => dif_neg hi)
    rw [hsingle, dif_pos rfl]

lemma tensorProdMod_nat {A : CommRing} {M₁ M₂ : Mod A} (f : ModHom M₁ M₂)
    (k : Nat) (N : Fin k → Mod A) (x : (ModTensor A M₁ (ProdMod A k N)).Carrier) :
    (tensorProdModFwd M₂ k N).toFun ((modTensorMap f (ModHom.id (ProdMod A k N))).toFun x) =
      (fun i => (modTensorMap f (ModHom.id (N i))).toFun ((tensorProdModFwd M₁ k N).toFun x i)) := by
  have hcomp : modHomComp (tensorProdModFwd M₂ k N) (modTensorMap f (ModHom.id (ProdMod A k N))) =
      { toFun := fun z i => (modTensorMap f (ModHom.id (N i))).toFun ((tensorProdModFwd M₁ k N).toFun z i)
        map_zero := funext fun i => by
          rw [(tensorProdModFwd M₁ k N).map_zero]
          exact (modTensorMap f (ModHom.id (N i))).map_zero
        map_add := fun u v => funext fun i => by
          rw [(tensorProdModFwd M₁ k N).map_add]
          exact (modTensorMap f (ModHom.id (N i))).map_add _ _
        map_neg := fun u => funext fun i => by
          rw [(tensorProdModFwd M₁ k N).map_neg]
          exact (modTensorMap f (ModHom.id (N i))).map_neg _
        map_act := fun a u => funext fun i => by
          rw [(tensorProdModFwd M₁ k N).map_act]
          exact (modTensorMap f (ModHom.id (N i))).map_act a _ } := by
    apply modHom_tensor_ext; intro m v
    funext i; rfl
  exact congrArg (fun g => g.toFun x) hcomp

/-! ## Section C: Amitsur Complex Identities and Split Acyclicity (Part 1) -/

lemma amitsurCoface_cosimplicial {A : CommRing} (B : Alg A) (M : Mod A) :
    ∀ (n : Nat) (i j : Fin (n + 1)), i.val ≤ j.val →
      modHomComp (amitsurCoface B M (n + 1) j.succ) (amitsurCoface B M n i) =
      modHomComp (amitsurCoface B M (n + 1) i.castSucc) (amitsurCoface B M n j)
  | 0, i, j, _ => by
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi; subst hj
    rfl
  | n + 1, i, j, hij => by
    have hlt_i : i.castSucc.val < n + 2 := i.isLt
    have hco_ic : amitsurCoface B M (n + 2) i.castSucc =
        modTensorMap (amitsurCoface B M (n + 1) i) (ModHom.id B.toMod) := by
      dsimp only [amitsurCoface]; exact dif_pos hlt_i
    rw [hco_ic]
    by_cases hj : j.val < n + 1
    · have hj_succ : j.succ.val < n + 2 := by change j.val + 1 < n + 2; omega
      have hi_lt : i.val < n + 1 := by omega
      have hco_js : amitsurCoface B M (n + 2) j.succ =
          modTensorMap (amitsurCoface B M (n + 1) ⟨j.succ.val, hj_succ⟩) (ModHom.id B.toMod) := by
        dsimp only [amitsurCoface]; exact dif_pos hj_succ
      have hco_i : amitsurCoface B M (n + 1) i =
          modTensorMap (amitsurCoface B M n ⟨i.val, hi_lt⟩) (ModHom.id B.toMod) := by
        dsimp only [amitsurCoface]; exact dif_pos hi_lt
      have hco_j : amitsurCoface B M (n + 1) j =
          modTensorMap (amitsurCoface B M n ⟨j.val, hj⟩) (ModHom.id B.toMod) := by
        dsimp only [amitsurCoface]; exact dif_pos hj
      have hsucc : (⟨j.succ.val, hj_succ⟩ : Fin (n + 2)) = (⟨j.val, hj⟩ : Fin (n + 1)).succ :=
        Fin.ext rfl
      have ih := amitsurCoface_cosimplicial B M n ⟨i.val, hi_lt⟩ ⟨j.val, hj⟩ hij
      have hi_cast : i = (⟨i.val, hi_lt⟩ : Fin (n + 1)).castSucc := Fin.ext rfl
      have ih_rw : modHomComp (amitsurCoface B M (n + 1) ⟨j.succ.val, hj_succ⟩)
            (amitsurCoface B M n ⟨i.val, hi_lt⟩) =
          modHomComp (amitsurCoface B M (n + 1) i) (amitsurCoface B M n ⟨j.val, hj⟩) := by
        rw [hsucc]
        exact ih.trans (congrArg (fun x => modHomComp (amitsurCoface B M (n + 1) x) (amitsurCoface B M n ⟨j.val, hj⟩)) hi_cast.symm)
      apply modHom_tensor_ext; intro x b
      change (amitsurCoface B M (n + 2) j.succ).toFun ((amitsurCoface B M (n + 1) i).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b)) =
        (modTensorMap (amitsurCoface B M (n + 1) i) (ModHom.id B.toMod)).toFun ((amitsurCoface B M (n + 1) j).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b))
      have hLHS : (amitsurCoface B M (n + 2) j.succ).toFun ((amitsurCoface B M (n + 1) i).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b)) =
          @tensorPure A (amitsurObj B M (n + 2)) B.toMod ((amitsurCoface B M (n + 1) ⟨j.succ.val, hj_succ⟩).toFun ((amitsurCoface B M n ⟨i.val, hi_lt⟩).toFun x)) b := by
        rw [hco_js, hco_i]; rfl
      have hRHS : (modTensorMap (amitsurCoface B M (n + 1) i) (ModHom.id B.toMod)).toFun ((amitsurCoface B M (n + 1) j).toFun (@tensorPure A (amitsurObj B M n) B.toMod x b)) =
          @tensorPure A (amitsurObj B M (n + 2)) B.toMod ((amitsurCoface B M (n + 1) i).toFun ((amitsurCoface B M n ⟨j.val, hj⟩).toFun x)) b := by
        rw [hco_j]; rfl
      exact hLHS.trans ((congrArg (fun u => @tensorPure A (amitsurObj B M (n + 2)) B.toMod u b)
        (congrArg (fun f => f.toFun x) ih_rw)).trans hRHS.symm)
    · have hj_val : j.val = n + 1 := by have := j.isLt; omega
      have hnot_jsucc : ¬ (j.succ.val < n + 2) := by
        change ¬ (j.val + 1 < n + 2); omega
      have hnot_j : ¬ (j.val < n + 1) := hj
      have hco_js : amitsurCoface B M (n + 2) j.succ = insertOneRight B (amitsurObj B M (n + 2)) := by
        dsimp only [amitsurCoface]; exact dif_neg hnot_jsucc
      have hco_j : amitsurCoface B M (n + 1) j = insertOneRight B (amitsurObj B M (n + 1)) := by
        dsimp only [amitsurCoface]; exact dif_neg hnot_j
      rw [hco_js, hco_j]
      apply modHom_ext; intro x
      rfl

lemma amitsurDiff_comp_eq_zero {A : CommRing} (B : Alg A) (M : Mod A) (n : Nat)
    (x : (amitsurObj B M n).Carrier) :
    (amitsurDiff B M (n + 1)).toFun ((amitsurDiff B M n).toFun x) =
      (amitsurObj B M (n + 2)).zero := by
  let G := (amitsurObj B M (n + 2)).toAbGroup
  change abFinSum G (n + 2) (fun a => applySign G a.val
    ((amitsurCoface B M (n + 1) a).toFun
      (abFinSum (amitsurObj B M (n + 1)).toAbGroup (n + 1)
        (fun b => applySign (amitsurObj B M (n + 1)).toAbGroup b.val ((amitsurCoface B M n b).toFun x))))) = G.zero
  have h1 : (fun a : Fin (n + 2) => applySign G a.val
      ((amitsurCoface B M (n + 1) a).toFun
        (abFinSum (amitsurObj B M (n + 1)).toAbGroup (n + 1)
          (fun b => applySign (amitsurObj B M (n + 1)).toAbGroup b.val ((amitsurCoface B M n b).toFun x))))) =
      (fun a : Fin (n + 2) => abFinSum G (n + 1) (fun b =>
        applySign G (a.val + b.val) ((amitsurCoface B M (n + 1) a).toFun ((amitsurCoface B M n b).toFun x)))) := by
    funext a
    rw [abFinSum_modHom (amitsurCoface B M (n + 1) a), ← abFinSum_applySign]
    apply abFinSum_congr; intro b
    rw [applySign_modHom, applySign_add_idx]
  rw [h1]
  apply abFinSum_double_cancel G n
  intro i j hij
  have hco := amitsurCoface_cosimplicial B M n i j hij
  have hpt : (amitsurCoface B M (n + 1) j.succ).toFun ((amitsurCoface B M n i).toFun x) =
      (amitsurCoface B M (n + 1) i.castSucc).toFun ((amitsurCoface B M n j).toFun x) :=
    congrArg (fun f => f.toFun x) hco
  rw [hpt]
  have hidx : j.succ.val + i.val = (i.castSucc.val + j.val) + 1 := by
    change (j.val + 1) + i.val = (i.val + j.val) + 1; omega
  rw [hidx, applySign_succ]

def sectionContractStep {A : CommRing} (B : Alg A) (s : B.Carrier → A.Carrier)
    (hs1 : s B.one = A.one)
    (hsadd : ∀ b₁ b₂, s (B.add b₁ b₂) = A.add (s b₁) (s b₂))
    (hsact : ∀ a b, s (B.mul (B.algMap a) b) = A.mul a (s b))
    (N : Mod A) : ModHom (ModTensor A N B.toMod) N :=
  tensorLiftMod N B.toMod N (fun n b => N.act (s b) n)
    (fun n₁ n₂ b => N.act_add (s b) n₁ n₂)
    (fun n b₁ b₂ => by rw [hsadd, N.add_act])
    (fun a n b => by
      change N.act (s b) (N.act a n) = N.act (s (B.mul (B.algMap a) b)) n
      rw [hsact, ← N.mul_act, A.mul_comm a (s b), N.mul_act])
    (fun a n b => by
      rw [← N.mul_act, A.mul_comm (s b) a, N.mul_act])

lemma split_amitsur_acyclicity (A : CommRing) (B : Alg A) (M : Mod A) (hs : HasAlgSection B) :
    (∃ h : ∀ n : Nat, ModHom (amitsurObj B M (n + 1)) (amitsurObj B M n),
      (∀ m, (h 0).toFun ((amitsurDiff B M 0).toFun m) = m) ∧
      (∀ n x,
        (amitsurObj B M (n + 1)).add
          ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun x))
          ((amitsurDiff B M n).toFun ((h n).toFun x)) = x)) ∧
    (∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂) ∧
    (∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1))) := by
  rcases hs with ⟨s, hs1, hsadd, hsact⟩
  let step : ∀ N : Mod A, ModHom (ModTensor A N B.toMod) N :=
    sectionContractStep B s hs1 hsadd hsact
  let h : ∀ n : Nat, ModHom (amitsurObj B M (n + 1)) (amitsurObj B M n) :=
    fun n => modHomSign n (step (amitsurObj B M n))
  have h0 : ∀ m, (h 0).toFun ((amitsurDiff B M 0).toFun m) = m := fun m => by
    have hd0 : (amitsurDiff B M 0).toFun m = @tensorPure A M B.toMod m B.one := by
      change (amitsurObj B M 1).add (amitsurObj B M 1).zero (@tensorPure A M B.toMod m B.one) = _
      exact (amitsurObj B M 1).zero_add _
    change applySign M.toAbGroup 0 ((step M).toFun ((amitsurDiff B M 0).toFun m)) = m
    rw [hd0]
    change M.act (s B.one) m = m
    exact (congrArg (fun a => M.act a m) hs1).trans (M.one_act m)
  have hh : ∀ n x,
      (amitsurObj B M (n + 1)).add
        ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun x))
        ((amitsurDiff B M n).toFun ((h n).toFun x)) = x := by
    intro n x
    let lhsHom : ModHom (amitsurObj B M (n + 1)) (amitsurObj B M (n + 1)) :=
      { toFun := fun z => (amitsurObj B M (n + 1)).add
          ((h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun z))
          ((amitsurDiff B M n).toFun ((h n).toFun z))
        map_zero := by
          rw [(h n).map_zero, (amitsurDiff B M n).map_zero,
              (amitsurDiff B M (n + 1)).map_zero, (h (n + 1)).map_zero,
              (amitsurObj B M (n + 1)).zero_add]
        map_add := fun u v => by
          rw [(amitsurDiff B M (n + 1)).map_add, (h (n + 1)).map_add,
              (h n).map_add, (amitsurDiff B M n).map_add, ab_add_rearr4]
        map_neg := fun u => by
          rw [(amitsurDiff B M (n + 1)).map_neg, (h (n + 1)).map_neg,
              (h n).map_neg, (amitsurDiff B M n).map_neg, ab_neg_add]
        map_act := fun a u => by
          rw [(amitsurDiff B M (n + 1)).map_act, (h (n + 1)).map_act,
              (h n).map_act, (amitsurDiff B M n).map_act, (amitsurObj B M (n + 1)).act_add] }
    have heq : lhsHom = ModHom.id (amitsurObj B M (n + 1)) := by
      apply modHom_tensor_ext; intro y b
      let G := (amitsurObj B M (n + 1)).toAbGroup
      have hterm : (h (n + 1)).toFun ((amitsurDiff B M (n + 1)).toFun (@tensorPure A (amitsurObj B M n) B.toMod y b)) =
          G.add (G.neg ((amitsurDiff B M n).toFun ((h n).toFun (@tensorPure A (amitsurObj B M n) B.toMod y b))))
            (@tensorPure A (amitsurObj B M n) B.toMod y b) := by
        change applySign G (n + 1) ((step (amitsurObj B M (n + 1))).toFun
          (abFinSum (amitsurObj B M (n + 2)).toAbGroup (n + 2)
            (fun i => applySign (amitsurObj B M (n + 2)).toAbGroup i.val
              ((amitsurCoface B M (n + 1) i).toFun (@tensorPure A (amitsurObj B M n) B.toMod y b))))) = _
        have hsum_step := abFinSum_modHom (step (amitsurObj B M (n + 1))) (n + 2)
          (fun i => applySign (amitsurObj B M (n + 2)).toAbGroup i.val
            ((amitsurCoface B M (n + 1) i).toFun (@tensorPure A (amitsurObj B M n) B.toMod y b)))
        refine (congrArg (applySign G (n + 1)) hsum_step).trans ?_
        have hstep_cast : ∀ i : Fin (n + 1),
            (step (amitsurObj B M (n + 1))).toFun
              (applySign (amitsurObj B M (n + 2)).toAbGroup i.castSucc.val
                ((amitsurCoface B M (n + 1) i.castSucc).toFun (@tensorPure A (amitsurObj B M n) B.toMod y b))) =
              applySign G i.val ((amitsurCoface B M n i).toFun ((amitsurObj B M n).act (s b) y)) := by
          intro i
          refine (applySign_modHom (step (amitsurObj B M (n + 1))) i.castSucc.val _).trans ?_
          have hlt : i.castSucc.val < n + 1 := i.isLt
          have hco : amitsurCoface B M (n + 1) i.castSucc =
              modTensorMap (amitsurCoface B M n i) (ModHom.id B.toMod) := by
            dsimp only [amitsurCoface]; exact dif_pos hlt
          rw [hco]
          change applySign G i.val ((amitsurObj B M (n + 1)).act (s b) ((amitsurCoface B M n i).toFun y)) = _
          rw [(amitsurCoface B M n i).map_act]
        have hstep_last : (step (amitsurObj B M (n + 1))).toFun
            (applySign (amitsurObj B M (n + 2)).toAbGroup (Fin.last (n + 1)).val
              ((amitsurCoface B M (n + 1) (Fin.last (n + 1))).toFun (@tensorPure A (amitsurObj B M n) B.toMod y b))) =
            applySign G (n + 1) (@tensorPure A (amitsurObj B M n) B.toMod y b) := by
          refine (applySign_modHom (step (amitsurObj B M (n + 1))) (Fin.last (n + 1)).val _).trans ?_
          have hnot : ¬ ((Fin.last (n + 1)).val < n + 1) := by
            change ¬ (n + 1 < n + 1); omega
          have hco : amitsurCoface B M (n + 1) (Fin.last (n + 1)) =
              insertOneRight B (amitsurObj B M (n + 1)) := by
            dsimp only [amitsurCoface]; exact dif_neg hnot
          rw [hco]
          let w0 : (amitsurObj B M (n + 1)).Carrier := @tensorPure A (amitsurObj B M n) B.toMod y b
          exact congrArg (applySign G (n + 1))
            ((congrArg (fun a => (amitsurObj B M (n + 1)).act a w0) hs1).trans ((amitsurObj B M (n + 1)).one_act w0))
        let S : G.Carrier := abFinSum G (n + 1) (fun i =>
          applySign G i.val ((amitsurCoface B M n i).toFun ((amitsurObj B M n).act (s b) y)))
        let W : G.Carrier := @tensorPure A (amitsurObj B M n) B.toMod y b
        have hcongr : abFinSum G (n + 1) (fun i =>
            (step (amitsurObj B M (n + 1))).toFun
              (applySign (amitsurObj B M (n + 2)).toAbGroup i.castSucc.val
                ((amitsurCoface B M (n + 1) i.castSucc).toFun (@tensorPure A (amitsurObj B M n) B.toMod y b)))) = S :=
          abFinSum_congr G (n + 1) hstep_cast
        have h1 : applySign G (n + 1) (G.add (abFinSum G (n + 1) (fun i =>
            (step (amitsurObj B M (n + 1))).toFun
              (applySign (amitsurObj B M (n + 2)).toAbGroup i.castSucc.val
                ((amitsurCoface B M (n + 1) i.castSucc).toFun (@tensorPure A (amitsurObj B M n) B.toMod y b)))))
          ((step (amitsurObj B M (n + 1))).toFun
            (applySign (amitsurObj B M (n + 2)).toAbGroup (Fin.last (n + 1)).val
              ((amitsurCoface B M (n + 1) (Fin.last (n + 1))).toFun (@tensorPure A (amitsurObj B M n) B.toMod y b))))) =
          G.add (G.neg (abFinSum G (n + 1) (fun i => applySign G n
            (applySign G i.val ((amitsurCoface B M n i).toFun ((amitsurObj B M n).act (s b) y)))))) W :=
          (congrArg (applySign G (n + 1)) ((congrArg (fun u => G.add u _) hcongr).trans (congrArg (G.add S) hstep_last))).trans
            ((applySign_add G (n + 1) S (applySign G (n + 1) W)).trans
              ((congrArg (G.add (applySign G (n + 1) S)) (applySign_self G (n + 1) W)).trans
                ((congrArg (fun u => G.add u W) (applySign_succ G n S)).trans
                  (congrArg (fun u => G.add (G.neg u) W) (abFinSum_applySign G (n + 1) n _).symm))))
        refine h1.trans (congrArg (fun u => G.add (G.neg u) W) ?_)
        exact (abFinSum_applySign G (n + 1) n _).trans
          (applySign_modHom (amitsurDiff B M n) n ((amitsurObj B M n).act (s b) y)).symm
      let w : G.Carrier := @tensorPure A (amitsurObj B M n) B.toMod y b
      let v : G.Carrier := (amitsurDiff B M n).toFun ((h n).toFun w)
      exact (congrArg (fun u => G.add u v) hterm).trans
        ((G.add_assoc (G.neg v) w v).trans
          ((congrArg (G.add (G.neg v)) (G.add_comm w v)).trans
            ((G.add_assoc (G.neg v) v w).symm.trans
              ((congrArg (fun u => G.add u w) (G.add_left_neg v)).trans (G.zero_add w)))))
    exact congrArg (fun f => f.toFun x) heq
  refine ⟨⟨h, h0, hh⟩, ?_, ?_⟩
  · intro m₁ m₂ heq
    have := congrArg (h 0).toFun heq
    rw [h0 m₁, h0 m₂] at this
    exact this
  · intro n x
    constructor
    · intro hx
      refine ⟨(h n).toFun x, ?_⟩
      have hxx := hh n x
      rw [hx, (h (n + 1)).map_zero, (amitsurObj B M (n + 1)).zero_add] at hxx
      exact hxx
    · rintro ⟨l, rfl⟩
      exact amitsurDiff_comp_eq_zero B M n l

/-! ## Section D: Faithfully Flat Descent (Part 2) -/

def mulRightTensor {A : CommRing} (B : Alg A) (N : Mod A) :
    ModHom (ModTensor A (ModTensor A N B.toMod) B.toMod) (ModTensor A N B.toMod) :=
  let step : B.Carrier → ModHom (ModTensor A N B.toMod) (ModTensor A N B.toMod) := fun b₂ =>
    tensorLiftMod N B.toMod (ModTensor A N B.toMod)
      (fun n b₁ => @tensorPure A N B.toMod n (B.mul b₁ b₂))
      (fun n₁ n₂ b₁ => tensorPure_add_left N B.toMod n₁ n₂ (B.mul b₁ b₂))
      (fun n b₁₁ b₁₂ => by
        rw [B.right_distrib]
        exact tensorPure_add_right N B.toMod n _ _)
      (fun a n b₁ => by
        change @tensorPure A N B.toMod (N.act a n) (B.mul b₁ b₂) =
          @tensorPure A N B.toMod n (B.mul (B.mul (B.algMap a) b₁) b₂)
        rw [B.mul_assoc, tensorPure_act_mid])
      (fun a n b₁ => by
        change @tensorPure A N B.toMod (N.act a n) (B.mul b₁ b₂) =
          (ModTensor A N B.toMod).act a (@tensorPure A N B.toMod n (B.mul b₁ b₂))
        rfl)
  tensorLiftMod (ModTensor A N B.toMod) B.toMod (ModTensor A N B.toMod)
    (fun y b₂ => (step b₂).toFun y)
    (fun y₁ y₂ b₂ => (step b₂).map_add y₁ y₂)
    (fun y b₂₁ b₂₂ => by
      have heq : step (B.add b₂₁ b₂₂) =
          { toFun := fun z => (ModTensor A N B.toMod).add ((step b₂₁).toFun z) ((step b₂₂).toFun z)
            map_zero := by rw [(step b₂₁).map_zero, (step b₂₂).map_zero, (ModTensor A N B.toMod).zero_add]
            map_add := fun u v => by rw [(step b₂₁).map_add, (step b₂₂).map_add, ab_add_rearr4]
            map_neg := fun u => by rw [(step b₂₁).map_neg, (step b₂₂).map_neg, ab_neg_add]
            map_act := fun a u => by rw [(step b₂₁).map_act, (step b₂₂).map_act, (ModTensor A N B.toMod).act_add] } := by
        apply modHom_tensor_ext; intro n b₁
        change @tensorPure A N B.toMod n (B.mul b₁ (B.add b₂₁ b₂₂)) =
          (ModTensor A N B.toMod).add (@tensorPure A N B.toMod n (B.mul b₁ b₂₁)) (@tensorPure A N B.toMod n (B.mul b₁ b₂₂))
        rw [B.left_distrib, tensorPure_add_right]
      exact congrArg (fun f => f.toFun y) heq)
    (fun a y b₂ => by
      have heq : modHomComp (step b₂)
            { toFun := (tensorActHom N B.toMod a).toFun
              map_zero := (tensorActHom N B.toMod a).map_zero
              map_add := (tensorActHom N B.toMod a).map_add
              map_neg := (tensorActHom N B.toMod a).map_neg
              map_act := fun r z => by
                change (ModTensor A N B.toMod).act a ((ModTensor A N B.toMod).act r z) =
                  (ModTensor A N B.toMod).act r ((ModTensor A N B.toMod).act a z)
                rw [← (ModTensor A N B.toMod).mul_act, A.mul_comm a r, (ModTensor A N B.toMod).mul_act] } =
          step (B.mul (B.algMap a) b₂) := by
        apply modHom_tensor_ext; intro n b₁
        change @tensorPure A N B.toMod (N.act a n) (B.mul b₁ b₂) =
          @tensorPure A N B.toMod n (B.mul b₁ (B.mul (B.algMap a) b₂))
        rw [tensorPure_act_mid]
        change @tensorPure A N B.toMod n (B.mul (B.algMap a) (B.mul b₁ b₂)) = _
        rw [← B.mul_assoc, B.mul_comm (B.algMap a) b₁, B.mul_assoc]
      exact congrArg (fun f => f.toFun y) heq)
    (fun a y b₂ => (step b₂).map_act a y)

lemma ff_insertOneRight_inj {A : CommRing} (B : Alg A) (hff : IsFaithfullyFlat B) (M : Mod A) :
    ∀ m : M.Carrier, (insertOneRight B M).toFun m = (ModTensor A M B.toMod).zero → m = M.zero := by
  intro m hm
  let P : M.Carrier → Prop := fun x => (insertOneRight B M).toFun x = (ModTensor A M B.toMod).zero
  have hP : SubModProp M P :=
    { zero_mem := (insertOneRight B M).map_zero
      add_mem := fun {x y} hx hy => by
        change (insertOneRight B M).toFun (M.add x y) = _
        rw [(insertOneRight B M).map_add, hx, hy, (ModTensor A M B.toMod).zero_add]
      neg_mem := fun {x} hx => by
        change (insertOneRight B M).toFun (M.neg x) = _
        rw [(insertOneRight B M).map_neg, hx, ab_neg_zero (ModTensor A M B.toMod).toAbGroup]
      act_mem := fun a {x} hx => by
        change (insertOneRight B M).toFun (M.act a x) = _
        rw [(insertOneRight B M).map_act, hx, mod_act_zero] }
  let K := SubMod M P hP
  let incl := subModIncl M P hP
  have hex0 : IsModExactAt (modHomZero (zeroMod A) K) incl := fun k => by
    constructor
    · intro hk
      refine ⟨PUnit.unit, Subtype.ext hk.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  have hex1 : IsModExactAt incl (insertOneRight B M) := fun x => by
    constructor
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
  have hflat0 := hff.1 (modHomZero (zeroMod A) K) incl hex0
  have hflat1 := hff.1 incl (insertOneRight B M) hex1
  have hzeroK : IsZeroMod (ModTensor A K B.toMod) := by
    intro z
    have him : (modTensorMap (insertOneRight B M) (ModHom.id B.toMod)).toFun
        ((modTensorMap incl (ModHom.id B.toMod)).toFun z) = (ModTensor A (ModTensor A M B.toMod) B.toMod).zero :=
      (hflat1 ((modTensorMap incl (ModHom.id B.toMod)).toFun z)).mpr ⟨z, rfl⟩
    have hret : modHomComp (mulRightTensor B M) (modTensorMap (insertOneRight B M) (ModHom.id B.toMod)) =
        ModHom.id (ModTensor A M B.toMod) := by
      apply modHom_tensor_ext; intro m' b'
      change @tensorPure A M B.toMod m' (B.mul B.one b') = @tensorPure A M B.toMod m' b'
      rw [B.one_mul]
    have hincl_z : (modTensorMap incl (ModHom.id B.toMod)).toFun z = (ModTensor A M B.toMod).zero := by
      have h1 := congrArg (mulRightTensor B M).toFun him
      rw [(mulRightTensor B M).map_zero] at h1
      have h2 := congrArg (fun f => f.toFun ((modTensorMap incl (ModHom.id B.toMod)).toFun z)) hret
      exact h2.symm.trans h1
    rcases (hflat0 z).mp hincl_z with ⟨w, hw⟩
    have hw0 : w = (ModTensor A (zeroMod A) B.toMod).zero := isZeroMod_tensor_zeroMod B.toMod w
    rw [hw0, (modTensorMap (modHomZero (zeroMod A) K) (ModHom.id B.toMod)).map_zero] at hw
    exact hw.symm
  have hk_zero := hff.2 K hzeroK ⟨m, hm⟩
  exact congrArg Subtype.val hk_zero

lemma ff_reflect_exact {A : CommRing} (B : Alg A) (hff : IsFaithfullyFlat B)
    {L M N : Mod A} (f : ModHom L M) (g : ModHom M N)
    (hexB : IsModExactAt (modTensorMap f (ModHom.id B.toMod)) (modTensorMap g (ModHom.id B.toMod))) :
    IsModExactAt f g := by
  have hgf : ∀ l : L.Carrier, g.toFun (f.toFun l) = N.zero := fun l => by
    apply ff_insertOneRight_inj B hff N
    have h1 : (modTensorMap g (ModHom.id B.toMod)).toFun
        ((modTensorMap f (ModHom.id B.toMod)).toFun (@tensorPure A L B.toMod l B.one)) =
        (ModTensor A N B.toMod).zero :=
      (hexB ((modTensorMap f (ModHom.id B.toMod)).toFun (@tensorPure A L B.toMod l B.one))).mpr
        ⟨@tensorPure A L B.toMod l B.one, rfl⟩
    exact h1
  let PM : M.Carrier → Prop := fun x => g.toFun x = N.zero
  have hPM : SubModProp M PM :=
    { zero_mem := g.map_zero
      add_mem := fun {x y} hx hy => by
        change g.toFun (M.add x y) = N.zero
        rw [g.map_add, hx, hy, N.zero_add]
      neg_mem := fun {x} hx => by
        change g.toFun (M.neg x) = N.zero
        rw [g.map_neg, hx, ab_neg_zero N.toAbGroup]
      act_mem := fun a {x} hx => by
        change g.toFun (M.act a x) = N.zero
        rw [g.map_act, hx, mod_act_zero] }
  let M' := SubMod M PM hPM
  let incl : ModHom M' M := subModIncl M PM hPM
  let f' : ModHom L M' :=
    { toFun := fun l => ⟨f.toFun l, hgf l⟩
      map_zero := Subtype.ext f.map_zero
      map_add := fun l₁ l₂ => Subtype.ext (f.map_add l₁ l₂)
      map_neg := fun l => Subtype.ext (f.map_neg l)
      map_act := fun a l => Subtype.ext (f.map_act a l) }
  let PQ : M'.Carrier → Prop := fun y => ∃ l : L.Carrier, f'.toFun l = y
  have hPQ : SubModProp M' PQ :=
    { zero_mem := ⟨L.zero, f'.map_zero⟩
      add_mem := fun {x y} ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ => ⟨L.add l₁ l₂, by rw [f'.map_add, hl₁, hl₂]⟩
      neg_mem := fun {x} ⟨l, hl⟩ => ⟨L.neg l, by rw [f'.map_neg, hl]⟩
      act_mem := fun a {x} ⟨l, hl⟩ => ⟨L.act a l, by rw [f'.map_act, hl]⟩ }
  let Q := QuotMod M' PQ hPQ
  let proj : ModHom M' Q := quotModProj M' PQ hPQ
  have hex_a : IsModExactAt f' proj := fun y => quotModProj_eq_zero_iff M' PQ hPQ y
  have hex_b : IsModExactAt proj (modHomZero Q (zeroMod A)) := fun q => by
    constructor
    · intro _
      induction q using Quotient.ind with | _ y => exact ⟨y, rfl⟩
    · intro _; rfl
  have hex_c : IsModExactAt (modHomZero (zeroMod A) M') incl := fun y => by
    constructor
    · intro hy; exact ⟨PUnit.unit, Subtype.ext hy.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  have hex_d : IsModExactAt incl g := fun x => by
    constructor
    · intro hx; exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
  have hfa := hff.1 f' proj hex_a
  have hfb := hff.1 proj (modHomZero Q (zeroMod A)) hex_b
  have hfc := hff.1 (modHomZero (zeroMod A) M') incl hex_c
  have hfd := hff.1 incl g hex_d
  have hzeroQ : IsZeroMod (ModTensor A Q B.toMod) := by
    intro q
    have hq_zero : (modTensorMap (modHomZero Q (zeroMod A)) (ModHom.id B.toMod)).toFun q =
        (ModTensor A (zeroMod A) B.toMod).zero := isZeroMod_tensor_zeroMod B.toMod _
    rcases (hfb q).mp hq_zero with ⟨u, hu⟩
    have hg_u : (modTensorMap g (ModHom.id B.toMod)).toFun
        ((modTensorMap incl (ModHom.id B.toMod)).toFun u) = (ModTensor A N B.toMod).zero :=
      (hfd _).mpr ⟨u, rfl⟩
    rcases (hexB _).mp hg_u with ⟨v, hv⟩
    have hf_comp : modHomComp (modTensorMap incl (ModHom.id B.toMod))
        (modTensorMap f' (ModHom.id B.toMod)) = modTensorMap f (ModHom.id B.toMod) := by
      rw [← modTensorMap_comp]
      rfl
    have hv' : (modTensorMap incl (ModHom.id B.toMod)).toFun
        ((modTensorMap f' (ModHom.id B.toMod)).toFun v) =
        (modTensorMap incl (ModHom.id B.toMod)).toFun u := by
      have h1 := congrArg (fun h => h.toFun v) hf_comp
      exact h1.trans hv
    have hincl_inj : ∀ z₁ z₂,
        (modTensorMap incl (ModHom.id B.toMod)).toFun z₁ =
        (modTensorMap incl (ModHom.id B.toMod)).toFun z₂ → z₁ = z₂ :=
      modHom_inj_of_ker _ (fun z hz => by
        rcases (hfc z).mp hz with ⟨w, hw⟩
        have hw0 : w = (ModTensor A (zeroMod A) B.toMod).zero := isZeroMod_tensor_zeroMod B.toMod w
        rw [hw0, (modTensorMap (modHomZero (zeroMod A) M') (ModHom.id B.toMod)).map_zero] at hw
        exact hw.symm)
    have hfv : (modTensorMap f' (ModHom.id B.toMod)).toFun v = u := hincl_inj _ _ hv'
    have hpu : (modTensorMap proj (ModHom.id B.toMod)).toFun u = (ModTensor A Q B.toMod).zero :=
      (hfa u).mpr ⟨v, hfv⟩
    rw [← hu, hpu]
  have hQ : IsZeroMod Q := hff.2 Q hzeroQ
  intro m
  constructor
  · intro hm
    have hqm : proj.toFun ⟨m, hm⟩ = Q.zero := hQ (proj.toFun ⟨m, hm⟩)
    rcases (quotModProj_eq_zero_iff M' PQ hPQ ⟨m, hm⟩).mp hqm with ⟨l, hl⟩
    exact ⟨l, congrArg Subtype.val hl⟩
  · rintro ⟨l, rfl⟩
    exact hgf l

def amitsurContractK {A : CommRing} (B : Alg A) (M : Mod A) (r : Nat) :
    ModHom (amitsurObj B M (r + 2)) (amitsurObj B M (r + 1)) :=
  modHomSign r (mulRightTensor B (amitsurObj B M r))

def amitsurContractStep1 {A : CommRing} (B : Alg A) (M : Mod A) (r : Nat)
    (b₂ : B.Carrier) : ModHom (amitsurObj B M (r + 1)) (amitsurObj B M (r + 2)) :=
  { toFun := fun u => (amitsurContractK B M (r + 1)).toFun
      ((modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).toFun
        (@tensorPure A (amitsurObj B M (r + 1)) B.toMod u b₂))
    map_zero :=
      (congrArg (amitsurContractK B M (r + 1)).toFun
        ((congrArg (modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).toFun
          (tensorPure_zero_left (amitsurObj B M (r + 1)) B.toMod b₂)).trans
          (modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).map_zero)).trans
        (amitsurContractK B M (r + 1)).map_zero
    map_add := fun u₁ u₂ =>
      (congrArg (amitsurContractK B M (r + 1)).toFun
        ((congrArg (modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).toFun
          (tensorPure_add_left (amitsurObj B M (r + 1)) B.toMod u₁ u₂ b₂)).trans
          ((modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).map_add _ _))).trans
        ((amitsurContractK B M (r + 1)).map_add _ _)
    map_neg := fun u =>
      (congrArg (amitsurContractK B M (r + 1)).toFun
        ((congrArg (modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).toFun
          (tensorPure_neg_left (amitsurObj B M (r + 1)) B.toMod u b₂)).trans
          ((modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).map_neg _))).trans
        ((amitsurContractK B M (r + 1)).map_neg _)
    map_act := fun a u =>
      (congrArg (amitsurContractK B M (r + 1)).toFun
        ((modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).map_act a
          (@tensorPure A (amitsurObj B M (r + 1)) B.toMod u b₂))).trans
        ((amitsurContractK B M (r + 1)).map_act a _) }

def amitsurContractStep2 {A : CommRing} (B : Alg A) (M : Mod A) (r : Nat)
    (b₂ : B.Carrier) : ModHom (amitsurObj B M (r + 1)) (amitsurObj B M (r + 2)) :=
  let G := (amitsurObj B M (r + 2)).toAbGroup
  { toFun := fun u => G.add
      (G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
        ((amitsurContractK B M r).toFun (@tensorPure A (amitsurObj B M (r + 1)) B.toMod u b₂))))
      (@tensorPure A (amitsurObj B M (r + 1)) B.toMod u b₂)
    map_zero :=
      let h1 : (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun G.zero) = G.zero :=
        (congrArg (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
          ((amitsurContractK B M r).map_zero)).trans
          (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).map_zero
      let h2 : G.add (G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun G.zero))) G.zero = G.zero :=
        (congrArg (fun z => G.add (G.neg z) G.zero) h1).trans
          ((congrArg (fun z => G.add z G.zero) (ab_neg_zero G)).trans (G.zero_add G.zero))
      (congrArg (fun z => G.add (G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun z))) z)
        (tensorPure_zero_left (amitsurObj B M (r + 1)) B.toMod b₂)).trans h2
    map_add := fun u₁ u₂ =>
      let w₁ : (amitsurObj B M (r + 2)).Carrier := @tensorPure A (amitsurObj B M (r + 1)) B.toMod u₁ b₂
      let w₂ : (amitsurObj B M (r + 2)).Carrier := @tensorPure A (amitsurObj B M (r + 1)) B.toMod u₂ b₂
      let h1 : (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun (G.add w₁ w₂)) =
          G.add
            ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun w₁))
            ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun w₂)) :=
        (congrArg (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
          ((amitsurContractK B M r).map_add w₁ w₂)).trans
          ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).map_add _ _)
      let h2 : G.add (G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun (G.add w₁ w₂))))
          (G.add w₁ w₂) =
          G.add
            (G.add (G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun w₁))) w₁)
            (G.add (G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun w₂))) w₂) :=
        (congrArg (fun z => G.add (G.neg z) (G.add w₁ w₂)) h1).trans
          ((congrArg (fun z => G.add z (G.add w₁ w₂)) (ab_neg_add G _ _)).trans
            (ab_add_rearr4 G _ _ w₁ w₂))
      (congrArg (fun z => G.add (G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun z))) z)
        (tensorPure_add_left (amitsurObj B M (r + 1)) B.toMod u₁ u₂ b₂)).trans h2
    map_neg := fun u =>
      let w : (amitsurObj B M (r + 2)).Carrier := @tensorPure A (amitsurObj B M (r + 1)) B.toMod u b₂
      let h1 : (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun (G.neg w)) =
          G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun w)) :=
        (congrArg (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
          ((amitsurContractK B M r).map_neg w)).trans
          ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).map_neg _)
      let h2 : G.add (G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun (G.neg w))))
          (G.neg w) =
          G.neg (G.add (G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun w))) w) :=
        (congrArg (fun z => G.add (G.neg z) (G.neg w)) h1).trans (ab_neg_add G _ w).symm
      (congrArg (fun z => G.add (G.neg ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((amitsurContractK B M r).toFun z))) z)
        (tensorPure_neg_left (amitsurObj B M (r + 1)) B.toMod u b₂)).trans h2
    map_act := fun a u =>
      let w : (amitsurObj B M (r + 2)).Carrier := @tensorPure A (amitsurObj B M (r + 1)) B.toMod u b₂
      ((congrArg (fun z => G.add (G.neg z) ((amitsurObj B M (r + 2)).act a w))
        ((congrArg (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
          ((amitsurContractK B M r).map_act a w)).trans
          ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).map_act a _))).trans
        (congrArg (fun z => G.add z ((amitsurObj B M (r + 2)).act a w))
          (mod_act_neg (amitsurObj B M (r + 2)) a _).symm)).trans
        ((amitsurObj B M (r + 2)).act_add a _ _).symm }

lemma amitsur_contract_step {A : CommRing} (B : Alg A) (M : Mod A) (r : Nat) (b₂ : B.Carrier) :
    amitsurContractStep1 B M r b₂ = amitsurContractStep2 B M r b₂ := by
  let G := (amitsurObj B M (r + 2)).toAbGroup
  apply modHom_tensor_ext
  intro y b₁
  exact (by
        change applySign G (r + 1) ((mulRightTensor B (amitsurObj B M (r + 1))).toFun
            (@tensorPure A (amitsurObj B M (r + 2)) B.toMod
              (abFinSum (amitsurObj B M (r + 2)).toAbGroup (r + 2)
                (fun i => applySign (amitsurObj B M (r + 2)).toAbGroup i.val
                  ((amitsurCoface B M (r + 1) i).toFun (@tensorPure A (amitsurObj B M r) B.toMod y b₁)))) b₂)) = _
        have hsum1 := tensorPure_abFinSum_left (amitsurObj B M (r + 2)) B.toMod (r + 2)
          (fun i => applySign (amitsurObj B M (r + 2)).toAbGroup i.val
            ((amitsurCoface B M (r + 1) i).toFun (@tensorPure A (amitsurObj B M r) B.toMod y b₁))) b₂
        have hsum2 := abFinSum_modHom (mulRightTensor B (amitsurObj B M (r + 1))) (r + 2)
          (fun i => @tensorPure A (amitsurObj B M (r + 2)) B.toMod
            (applySign (amitsurObj B M (r + 2)).toAbGroup i.val
              ((amitsurCoface B M (r + 1) i).toFun (@tensorPure A (amitsurObj B M r) B.toMod y b₁))) b₂)
        have hsum := (congrArg (mulRightTensor B (amitsurObj B M (r + 1))).toFun hsum1).trans hsum2
        have hcast : ∀ i : Fin (r + 1),
            (mulRightTensor B (amitsurObj B M (r + 1))).toFun
              (@tensorPure A (amitsurObj B M (r + 2)) B.toMod
                (applySign (amitsurObj B M (r + 2)).toAbGroup i.castSucc.val
                  ((amitsurCoface B M (r + 1) i.castSucc).toFun (@tensorPure A (amitsurObj B M r) B.toMod y b₁))) b₂) =
              applySign G i.val (@tensorPure A (amitsurObj B M (r + 1)) B.toMod
                ((amitsurCoface B M r i).toFun y) (B.mul b₁ b₂)) := by
          intro i
          have hlt : i.castSucc.val < r + 1 := i.isLt
          have hco : amitsurCoface B M (r + 1) i.castSucc =
              modTensorMap (amitsurCoface B M r i) (ModHom.id B.toMod) := by
            dsimp only [amitsurCoface]; exact dif_pos hlt
          rw [hco]
          change (mulRightTensor B (amitsurObj B M (r + 1))).toFun
              (@tensorPure A (amitsurObj B M (r + 2)) B.toMod
                (applySign G i.val (@tensorPure A (amitsurObj B M (r + 1)) B.toMod ((amitsurCoface B M r i).toFun y) b₁)) b₂) = _
          dsimp only [applySign]
          cases i.val % 2 == 0 with
          | true => rfl
          | false =>
            exact (congrArg (mulRightTensor B (amitsurObj B M (r + 1))).toFun
              (tensorPure_neg_left (amitsurObj B M (r + 2)) B.toMod _ b₂)).trans
              ((mulRightTensor B (amitsurObj B M (r + 1))).map_neg _)
        have hlast : (mulRightTensor B (amitsurObj B M (r + 1))).toFun
            (@tensorPure A (amitsurObj B M (r + 2)) B.toMod
              (applySign (amitsurObj B M (r + 2)).toAbGroup (Fin.last (r + 1)).val
                ((amitsurCoface B M (r + 1) (Fin.last (r + 1))).toFun (@tensorPure A (amitsurObj B M r) B.toMod y b₁))) b₂) =
            applySign G (r + 1) (@tensorPure A (amitsurObj B M (r + 1)) B.toMod (@tensorPure A (amitsurObj B M r) B.toMod y b₁) b₂) := by
          have hnot : ¬ ((Fin.last (r + 1)).val < r + 1) := by
            change ¬ (r + 1 < r + 1); omega
          have hco : amitsurCoface B M (r + 1) (Fin.last (r + 1)) =
              insertOneRight B (amitsurObj B M (r + 1)) := by
            dsimp only [amitsurCoface]; exact dif_neg hnot
          rw [hco]
          change (mulRightTensor B (amitsurObj B M (r + 1))).toFun
              (@tensorPure A (amitsurObj B M (r + 2)) B.toMod
                (applySign G (r + 1) (@tensorPure A (amitsurObj B M (r + 1)) B.toMod
                  (@tensorPure A (amitsurObj B M r) B.toMod y b₁) B.one)) b₂) = _
          dsimp only [applySign]
          cases (r + 1) % 2 == 0 with
          | true =>
            exact congrArg (@tensorPure A (amitsurObj B M (r + 1)) B.toMod (@tensorPure A (amitsurObj B M r) B.toMod y b₁)) (B.one_mul b₂)
          | false =>
            have hm : (mulRightTensor B (amitsurObj B M (r + 1))).toFun
                (@tensorPure A (amitsurObj B M (r + 2)) B.toMod
                  (G.neg (@tensorPure A (amitsurObj B M (r + 1)) B.toMod
                    (@tensorPure A (amitsurObj B M r) B.toMod y b₁) B.one)) b₂) =
                G.neg (@tensorPure A (amitsurObj B M (r + 1)) B.toMod
                  (@tensorPure A (amitsurObj B M r) B.toMod y b₁) (B.mul B.one b₂)) :=
              (congrArg (mulRightTensor B (amitsurObj B M (r + 1))).toFun
                (tensorPure_neg_left (amitsurObj B M (r + 2)) B.toMod _ b₂)).trans
                ((mulRightTensor B (amitsurObj B M (r + 1))).map_neg _)
            refine hm.trans (congrArg G.neg ?_)
            exact congrArg (@tensorPure A (amitsurObj B M (r + 1)) B.toMod (@tensorPure A (amitsurObj B M r) B.toMod y b₁)) (B.one_mul b₂)
        have hsplit : applySign G (r + 1) ((mulRightTensor B (amitsurObj B M (r + 1))).toFun
            (@tensorPure A (amitsurObj B M (r + 2)) B.toMod
              (abFinSum (amitsurObj B M (r + 2)).toAbGroup (r + 2)
                (fun i => applySign (amitsurObj B M (r + 2)).toAbGroup i.val
                  ((amitsurCoface B M (r + 1) i).toFun (@tensorPure A (amitsurObj B M r) B.toMod y b₁)))) b₂)) =
            applySign G (r + 1) (G.add (abFinSum G (r + 1) (fun i => applySign G i.val
                (@tensorPure A (amitsurObj B M (r + 1)) B.toMod ((amitsurCoface B M r i).toFun y) (B.mul b₁ b₂))))
              (applySign G (r + 1) (@tensorPure A (amitsurObj B M (r + 1)) B.toMod
                (@tensorPure A (amitsurObj B M r) B.toMod y b₁) b₂))) :=
          congrArg (applySign G (r + 1))
            (hsum.trans ((congrArg (fun u => G.add u _) (abFinSum_congr G (r + 1) hcast)).trans
              (congrArg (G.add _) hlast)))
        let S : G.Carrier := abFinSum G (r + 1) (fun i => applySign G i.val
          (@tensorPure A (amitsurObj B M (r + 1)) B.toMod ((amitsurCoface B M r i).toFun y) (B.mul b₁ b₂)))
        let W : G.Carrier := @tensorPure A (amitsurObj B M (r + 1)) B.toMod
          (@tensorPure A (amitsurObj B M r) B.toMod y b₁) b₂
        have hstep_a : applySign G (r + 1) (G.add S (applySign G (r + 1) W)) =
            G.add (G.neg (abFinSum G (r + 1) (fun i => applySign G r (applySign G i.val
              (@tensorPure A (amitsurObj B M (r + 1)) B.toMod ((amitsurCoface B M r i).toFun y) (B.mul b₁ b₂)))))) W :=
          (applySign_add G (r + 1) S (applySign G (r + 1) W)).trans
            ((congrArg (G.add (applySign G (r + 1) S)) (applySign_self G (r + 1) W)).trans
              ((congrArg (fun u => G.add u W) (applySign_succ G r S)).trans
                (congrArg (fun u => G.add (G.neg u) W) (abFinSum_applySign G (r + 1) r _).symm)))
        refine (hsplit.trans hstep_a).trans ?_
        apply congrArg (fun u => G.add (G.neg u) W)
        have hr1 : applySign G r ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
            (@tensorPure A (amitsurObj B M r) B.toMod y (B.mul b₁ b₂))) =
            (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
              (applySign (amitsurObj B M (r + 1)).toAbGroup r (@tensorPure A (amitsurObj B M r) B.toMod y (B.mul b₁ b₂))) :=
          (applySign_modHom (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)) r _).symm
        have hr2 : applySign G r (@tensorPure A (amitsurObj B M (r + 1)) B.toMod
            (abFinSum (amitsurObj B M (r + 1)).toAbGroup (r + 1)
              (fun i => applySign (amitsurObj B M (r + 1)).toAbGroup i.val ((amitsurCoface B M r i).toFun y)))
            (B.mul b₁ b₂)) =
            abFinSum G (r + 1) (fun i => applySign G r (@tensorPure A (amitsurObj B M (r + 1)) B.toMod
              (applySign (amitsurObj B M (r + 1)).toAbGroup i.val ((amitsurCoface B M r i).toFun y))
              (B.mul b₁ b₂))) :=
          (congrArg (applySign G r) (tensorPure_abFinSum_left (amitsurObj B M (r + 1)) B.toMod (r + 1) _ _)).trans
            (abFinSum_applySign G (r + 1) r _).symm
        have hitem : ∀ i : Fin (r + 1),
            applySign G r (applySign G i.val
              (@tensorPure A (amitsurObj B M (r + 1)) B.toMod ((amitsurCoface B M r i).toFun y) (B.mul b₁ b₂))) =
            applySign G r (@tensorPure A (amitsurObj B M (r + 1)) B.toMod
              (applySign (amitsurObj B M (r + 1)).toAbGroup i.val ((amitsurCoface B M r i).toFun y))
              (B.mul b₁ b₂)) := by
          intro i
          dsimp only [applySign]
          cases i.val % 2 == 0 with
          | true =>
            cases r % 2 == 0 with
            | true => rfl
            | false => rfl
          | false =>
            cases r % 2 == 0 with
            | true => exact (tensorPure_neg_left (amitsurObj B M (r + 1)) B.toMod _ _).symm
            | false =>
              exact (ab_neg_neg G _).trans
                ((congrArg G.neg (tensorPure_neg_left (amitsurObj B M (r + 1)) B.toMod _ _)).trans
                  (ab_neg_neg G _)).symm
        exact ((abFinSum_congr G (r + 1) hitem).trans hr2.symm).trans hr1)

lemma ff_amitsur_exact {A : CommRing} (B : Alg A) (hff : IsFaithfullyFlat B) (M : Mod A) :
    (∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂) ∧
    (∀ n : Nat, IsModExactAt (amitsurDiff B M n) (amitsurDiff B M (n + 1))) := by
  have hinj0 : ∀ m₁ m₂, (amitsurDiff B M 0).toFun m₁ = (amitsurDiff B M 0).toFun m₂ → m₁ = m₂ := by
    apply modHom_inj_of_ker
    intro m hm
    apply ff_insertOneRight_inj B hff M m
    have hd0 : (amitsurDiff B M 0).toFun m = (insertOneRight B M).toFun m := by
      dsimp only [amitsurDiff, abFinSum, applySign, amitsurCoface]
      exact (amitsurObj B M 1).zero_add _
    exact hd0.symm.trans hm
  refine ⟨hinj0, fun n => ?_⟩
  apply ff_reflect_exact B hff
  let k : ∀ r : Nat, ModHom (amitsurObj B M (r + 2)) (amitsurObj B M (r + 1)) :=
    amitsurContractK B M
  have hcontract : ∀ (r : Nat) (x : (amitsurObj B M (r + 2)).Carrier),
      (amitsurObj B M (r + 2)).add
        ((k (r + 1)).toFun ((modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).toFun x))
        ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((k r).toFun x)) = x := by
    intro r x
    let lhsHom : ModHom (amitsurObj B M (r + 2)) (amitsurObj B M (r + 2)) :=
      { toFun := fun z => (amitsurObj B M (r + 2)).add
          ((k (r + 1)).toFun ((modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).toFun z))
          ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun ((k r).toFun z))
        map_zero :=
          ((congrArg (fun z => (amitsurObj B M (r + 2)).add z _)
            ((congrArg (k (r + 1)).toFun
              ((modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).map_zero)).trans
              ((k (r + 1)).map_zero))).trans
            (congrArg ((amitsurObj B M (r + 2)).add _)
              ((congrArg (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
                ((k r).map_zero)).trans
                ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).map_zero)))).trans
            ((amitsurObj B M (r + 2)).zero_add _)
        map_add := fun u v =>
          ((congrArg (fun z => (amitsurObj B M (r + 2)).add z _)
            ((congrArg (k (r + 1)).toFun
              ((modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).map_add u v)).trans
              ((k (r + 1)).map_add _ _))).trans
            (congrArg ((amitsurObj B M (r + 2)).add _)
              ((congrArg (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
                ((k r).map_add u v)).trans
                ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).map_add _ _)))).trans
            (ab_add_rearr4 (amitsurObj B M (r + 2)).toAbGroup _ _ _ _)
        map_neg := fun u =>
          ((congrArg (fun z => (amitsurObj B M (r + 2)).add z _)
            ((congrArg (k (r + 1)).toFun
              ((modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).map_neg u)).trans
              ((k (r + 1)).map_neg _))).trans
            (congrArg ((amitsurObj B M (r + 2)).add _)
              ((congrArg (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
                ((k r).map_neg u)).trans
                ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).map_neg _)))).trans
            (ab_neg_add (amitsurObj B M (r + 2)).toAbGroup _ _).symm
        map_act := fun a u =>
          ((congrArg (fun z => (amitsurObj B M (r + 2)).add z _)
            ((congrArg (k (r + 1)).toFun
              ((modTensorMap (amitsurDiff B M (r + 1)) (ModHom.id B.toMod)).map_act a u)).trans
              ((k (r + 1)).map_act a _))).trans
            (congrArg ((amitsurObj B M (r + 2)).add _)
              ((congrArg (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
                ((k r).map_act a u)).trans
                ((modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).map_act a _)))).trans
            ((amitsurObj B M (r + 2)).act_add a _ _).symm }
    have heq : lhsHom = ModHom.id (amitsurObj B M (r + 2)) := by
      apply modHom_tensor_ext; intro yb b₂
      let G := (amitsurObj B M (r + 2)).toAbGroup
      have hpt : (amitsurContractStep1 B M r b₂).toFun yb = (amitsurContractStep2 B M r b₂).toFun yb :=
        congrArg (fun f => f.toFun yb) (amitsur_contract_step B M r b₂)
      let v := (modTensorMap (amitsurDiff B M r) (ModHom.id B.toMod)).toFun
        ((k r).toFun (@tensorPure A (amitsurObj B M (r + 1)) B.toMod yb b₂))
      let w := @tensorPure A (amitsurObj B M (r + 1)) B.toMod yb b₂
      change G.add ((amitsurContractStep1 B M r b₂).toFun yb) v = w
      rw [hpt]
      change G.add (G.add (G.neg v) w) v = w
      exact (G.add_assoc (G.neg v) w v).trans
        ((congrArg (G.add (G.neg v)) (G.add_comm w v)).trans
          ((G.add_assoc (G.neg v) v w).symm.trans
            ((congrArg (fun u => G.add u w) (G.add_left_neg v)).trans (G.zero_add w))))
    exact congrArg (fun f => f.toFun x) heq
  intro z
  constructor
  · intro hz
    refine ⟨(k n).toFun z, ?_⟩
    have hzz : (amitsurObj B M (n + 2)).add
        ((k (n + 1)).toFun ((modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).toFun z))
        ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun ((k n).toFun z)) = z :=
      hcontract n z
    have hzero : (k (n + 1)).toFun ((modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod)).toFun z) =
        (amitsurObj B M (n + 2)).zero :=
      (congrArg (k (n + 1)).toFun hz).trans (k (n + 1)).map_zero
    have hsub := congrArg (fun u => (amitsurObj B M (n + 2)).add u
      ((modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)).toFun ((k n).toFun z))) hzero
    exact ((amitsurObj B M (n + 2)).zero_add _).symm.trans (hsub.symm.trans hzz)
  · rintro ⟨w, rfl⟩
    have hcomp : modHomComp (modTensorMap (amitsurDiff B M (n + 1)) (ModHom.id B.toMod))
        (modTensorMap (amitsurDiff B M n) (ModHom.id B.toMod)) = modHomZero _ _ := by
      rw [← modTensorMap_comp]
      apply modHom_tensor_ext; intro y b
      change @tensorPure A (amitsurObj B M (n + 2)) B.toMod
        ((amitsurDiff B M (n + 1)).toFun ((amitsurDiff B M n).toFun y)) b =
        (ModTensor A (amitsurObj B M (n + 2)) B.toMod).zero
      rw [amitsurDiff_comp_eq_zero, tensorPure_zero_left]
    exact congrArg (fun f => f.toFun w) hcomp

lemma ff_descent_morphisms {A : CommRing} (B : Alg A) (hff : IsFaithfullyFlat B)
    (M N : Mod A) (g : ModHom (ModTensor A M B.toMod) (ModTensor A N B.toMod))
    (hgB : IsBLinear g)
    (hcocycle : ∀ m : M.Carrier,
      (amitsurCoface B N 1 ⟨0, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one)) =
      (amitsurCoface B N 1 ⟨1, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one))) :
    ∃ f : ModHom M N, modTensorMap f (ModHom.id B.toMod) = g ∧
      ∀ f' : ModHom M N, modTensorMap f' (ModHom.id B.toMod) = g → f' = f := by
  have hexN := ff_amitsur_exact B hff N
  have hex1 : ∀ m : M.Carrier, ∃ n : N.Carrier,
      (insertOneRight B N).toFun n = g.toFun (@tensorPure A M B.toMod m B.one) := by
    intro m
    have hd1 : (amitsurDiff B N 1).toFun (g.toFun (@tensorPure A M B.toMod m B.one)) =
        (amitsurObj B N 2).zero := by
      change (amitsurObj B N 2).add
        ((amitsurObj B N 2).add (amitsurObj B N 2).zero
          ((amitsurCoface B N 1 ⟨0, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one))))
        ((amitsurObj B N 2).neg
          ((amitsurCoface B N 1 ⟨1, by omega⟩).toFun (g.toFun (@tensorPure A M B.toMod m B.one)))) =
        (amitsurObj B N 2).zero
      rw [(amitsurObj B N 2).zero_add, hcocycle m, ab_sub_self (amitsurObj B N 2).toAbGroup]
    rcases (hexN.2 0 (g.toFun (@tensorPure A M B.toMod m B.one))).mp hd1 with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hco0 : amitsurCoface B N 0 (Fin.last 0) = insertOneRight B N := by
      dsimp only [amitsurCoface]
    have hd0 : (amitsurDiff B N 0).toFun n = (insertOneRight B N).toFun n := by
      change (amitsurObj B N 1).add (amitsurObj B N 1).zero ((amitsurCoface B N 0 (Fin.last 0)).toFun n) =
        (insertOneRight B N).toFun n
      rw [hco0, (amitsurObj B N 1).zero_add]
    exact hd0.symm.trans hn
  let fFun : M.Carrier → N.Carrier := fun m => Classical.choose (hex1 m)
  have hfFun : ∀ m, (insertOneRight B N).toFun (fFun m) = g.toFun (@tensorPure A M B.toMod m B.one) :=
    fun m => Classical.choose_spec (hex1 m)
  have hinjN : ∀ n₁ n₂, (insertOneRight B N).toFun n₁ = (insertOneRight B N).toFun n₂ → n₁ = n₂ :=
    modHom_inj_of_ker (insertOneRight B N) (ff_insertOneRight_inj B hff N)
  let f : ModHom M N :=
    { toFun := fFun
      map_zero := hinjN _ _ (by
        rw [hfFun, tensorPure_zero_left, g.map_zero, (insertOneRight B N).map_zero])
      map_add := fun m₁ m₂ => hinjN _ _
        ((hfFun (M.add m₁ m₂)).trans
          ((congrArg g.toFun (tensorPure_add_left M B.toMod m₁ m₂ B.one)).trans
            ((g.map_add (@tensorPure A M B.toMod m₁ B.one) (@tensorPure A M B.toMod m₂ B.one)).trans
              ((congrArg (fun u => (ModTensor A N B.toMod).add u (g.toFun (@tensorPure A M B.toMod m₂ B.one))) (hfFun m₁).symm).trans
                ((congrArg ((ModTensor A N B.toMod).add ((insertOneRight B N).toFun (fFun m₁))) (hfFun m₂).symm).trans
                  ((insertOneRight B N).map_add (fFun m₁) (fFun m₂)).symm)))))
      map_neg := fun m => hinjN _ _
        ((hfFun (M.neg m)).trans
          ((congrArg g.toFun (tensorPure_neg_left M B.toMod m B.one)).trans
            ((g.map_neg (@tensorPure A M B.toMod m B.one)).trans
              ((congrArg (ModTensor A N B.toMod).neg (hfFun m).symm).trans
                ((insertOneRight B N).map_neg (fFun m)).symm))))
      map_act := fun a m => hinjN _ _
        ((hfFun (M.act a m)).trans
          ((g.map_act a (@tensorPure A M B.toMod m B.one)).trans
            ((congrArg ((ModTensor A N B.toMod).act a) (hfFun m).symm).trans
              ((insertOneRight B N).map_act a (fFun m)).symm))) }
  refine ⟨f, ?_, ?_⟩
  · apply modHom_tensor_ext; intro m b
    have hmul := hgB b m B.one
    rw [B.mul_one] at hmul
    rw [hmul, ← hfFun m]
    change @tensorPure A N B.toMod (fFun m) b = @tensorPure A N B.toMod (fFun m) (B.mul b B.one)
    rw [B.mul_one]
  · intro f' hf'
    apply modHom_ext; intro m
    apply hinjN
    have h1 := congrArg (fun k => k.toFun (@tensorPure A M B.toMod m B.one)) hf'
    change @tensorPure A N B.toMod (f'.toFun m) B.one = g.toFun (@tensorPure A M B.toMod m B.one) at h1
    rw [← hfFun m] at h1
    exact h1

/-! ## Section E: Localization, Flatness, and Faithfully Flat Product of Localizations -/

lemma locModRel_zero {A : CommRing} (g : A.Carrier) (M : Mod A) (m : M.Carrier) (p : Nat)
    (t : Nat) (ht : M.act (ringPow A g t) m = M.zero) :
    LocModRel A g M (m, p) (M.zero, 0) := by
  refine ⟨t, ?_⟩
  change M.act (ringPow A g t) (M.add (M.act A.one m) (M.neg (M.act (ringPow A g p) M.zero))) = M.zero
  rw [M.one_act, mod_act_zero, ab_neg_zero M.toAbGroup, M.add_zero, ht]

lemma locMod_scale {A : CommRing} (g : A.Carrier) (M : Mod A) (m : M.Carrier) (p k : Nat) :
    (Quot.mk (LocModRel A g M) (M.act (ringPow A g k) m, p + k) : (LocMod A g M).Carrier) =
      Quot.mk _ (m, p) := by
  apply Quot.sound; refine ⟨0, ?_⟩
  change M.act A.one (M.add (M.act (ringPow A g p) (M.act (ringPow A g k) m))
    (M.neg (M.act (ringPow A g (p + k)) m))) = M.zero
  rw [M.one_act, ringPow_add, ← M.mul_act, ab_sub_self M.toAbGroup]

lemma locMod_eq_zero_iff {A : CommRing} (g : A.Carrier) (M : Mod A) (m : M.Carrier) (p : Nat) :
    (Quot.mk (LocModRel A g M) (m, p) : (LocMod A g M).Carrier) = (LocMod A g M).zero ↔
      ∃ t : Nat, M.act (ringPow A g t) m = M.zero := by
  constructor
  · intro h
    let P : (LocMod A g M).Carrier → Prop := Quot.lift
      (fun q => ∃ t : Nat, M.act (ringPow A g t) q.1 = M.zero)
      (fun q₁ q₂ hq => propext (by
        rcases hq with ⟨t₀, ht₀⟩
        constructor
        · rintro ⟨t₁, ht₁⟩
          refine ⟨t₁ + t₀ + q₁.2, ?_⟩
          have h0 : M.act (ringPow A g (t₁ + t₀))
              (M.add (M.act (ringPow A g q₂.2) q₁.1) (M.neg (M.act (ringPow A g q₁.2) q₂.1))) = M.zero := by
            rw [ringPow_add, M.mul_act, ht₀, mod_act_zero]
          rw [M.act_add, mod_act_neg, ← M.mul_act, ← M.mul_act] at h0
          have h1 : M.act (A.mul (ringPow A g (t₁ + t₀)) (ringPow A g q₂.2)) q₁.1 = M.zero := by
            rw [ringPow_add, A.mul_assoc, A.mul_comm (ringPow A g t₀), ← A.mul_assoc,
                A.mul_comm (ringPow A g t₁), A.mul_assoc, A.mul_comm (ringPow A g t₁),
                M.mul_act, M.mul_act, ht₁, mod_act_zero, mod_act_zero]
          rw [h1, M.zero_add] at h0
          have h2 := congrArg M.neg h0
          rw [ab_neg_neg M.toAbGroup, ab_neg_zero M.toAbGroup] at h2
          rw [ringPow_add, h2]
        · rintro ⟨t₂, ht₂⟩
          refine ⟨t₂ + t₀ + q₂.2, ?_⟩
          have h0 : M.act (ringPow A g (t₂ + t₀))
              (M.add (M.act (ringPow A g q₂.2) q₁.1) (M.neg (M.act (ringPow A g q₁.2) q₂.1))) = M.zero := by
            rw [ringPow_add, M.mul_act, ht₀, mod_act_zero]
          rw [M.act_add, mod_act_neg, ← M.mul_act, ← M.mul_act] at h0
          have h1 : M.act (A.mul (ringPow A g (t₂ + t₀)) (ringPow A g q₁.2)) q₂.1 = M.zero := by
            rw [ringPow_add, A.mul_assoc, A.mul_comm (ringPow A g t₀), ← A.mul_assoc,
                A.mul_comm (ringPow A g t₂), A.mul_assoc, A.mul_comm (ringPow A g t₂),
                M.mul_act, M.mul_act, ht₂, mod_act_zero, mod_act_zero]
          rw [h1, ab_neg_zero M.toAbGroup, M.add_zero] at h0
          rw [ringPow_add, h0]))
    have hP0 : P (LocMod A g M).zero := ⟨0, mod_act_zero M _⟩
    rw [← h] at hP0
    exact hP0
  · rintro ⟨t, ht⟩
    exact Quot.sound (locModRel_zero g M m p t ht)

lemma locMod_add_same {A : CommRing} (g : A.Carrier) (M : Mod A) (m₁ m₂ : M.Carrier) (p : Nat) :
    (LocMod A g M).add (Quot.mk (LocModRel A g M) (m₁, p)) (Quot.mk (LocModRel A g M) (m₂, p)) =
      Quot.mk _ (M.add m₁ m₂, p) := by
  apply Quot.sound; refine ⟨0, ?_⟩
  change M.act A.one (M.add (M.act (ringPow A g p) (M.add (M.act (ringPow A g p) m₁) (M.act (ringPow A g p) m₂)))
    (M.neg (M.act (ringPow A g (p + p)) (M.add m₁ m₂)))) = M.zero
  rw [M.one_act, ringPow_add, M.act_add, M.act_add, ← M.mul_act, ← M.mul_act,
      ab_sub_self M.toAbGroup]

def locToTensor {A : CommRing} (g : A.Carrier) (M : Mod A) :
    ModHom (LocMod A g M) (ModTensor A M (LocAlg A g).toMod) where
  toFun := Quot.lift (fun p => @tensorPure A M (LocAlg A g).toMod p.1 (Quot.mk _ (A.one, p.2)))
    (fun p₁ p₂ h => by
      rcases h with ⟨t, ht⟩
      have hs1 : (Quot.mk (LocModRel A g (selfMod A)) (A.one, p₁.2) : (LocAlg A g).Carrier) =
          Quot.mk _ (ringPow A g (t + p₂.2), p₁.2 + (t + p₂.2)) := by
        have hsc := (locMod_scale g (selfMod A) A.one p₁.2 (t + p₂.2)).symm
        change Quot.mk _ (A.one, p₁.2) = Quot.mk _ (A.mul (ringPow A g (t + p₂.2)) A.one, p₁.2 + (t + p₂.2)) at hsc
        rw [A.mul_one] at hsc
        exact hsc
      have hs2 : (Quot.mk (LocModRel A g (selfMod A)) (A.one, p₂.2) : (LocAlg A g).Carrier) =
          Quot.mk _ (ringPow A g (t + p₁.2), p₂.2 + (t + p₁.2)) := by
        have hsc := (locMod_scale g (selfMod A) A.one p₂.2 (t + p₁.2)).symm
        change Quot.mk _ (A.one, p₂.2) = Quot.mk _ (A.mul (ringPow A g (t + p₁.2)) A.one, p₂.2 + (t + p₁.2)) at hsc
        rw [A.mul_one] at hsc
        exact hsc
      have hidx : p₁.2 + (t + p₂.2) = p₂.2 + (t + p₁.2) := by omega
      let u₀ : (LocAlg A g).Carrier := Quot.mk _ (A.one, p₁.2 + (t + p₂.2))
      have ha1 : (Quot.mk (LocModRel A g (selfMod A)) (ringPow A g (t + p₂.2), p₁.2 + (t + p₂.2)) :
            (LocAlg A g).Carrier) =
          (LocAlg A g).toMod.act (ringPow A g (t + p₂.2)) u₀ := by
        change Quot.mk _ (ringPow A g (t + p₂.2), p₁.2 + (t + p₂.2)) =
          Quot.mk _ (A.mul (ringPow A g (t + p₂.2)) A.one, 0 + (p₁.2 + (t + p₂.2)))
        rw [A.mul_one, Nat.zero_add]
      have ha2 : (Quot.mk (LocModRel A g (selfMod A)) (ringPow A g (t + p₁.2), p₂.2 + (t + p₁.2)) :
            (LocAlg A g).Carrier) =
          (LocAlg A g).toMod.act (ringPow A g (t + p₁.2)) u₀ := by
        change Quot.mk _ (ringPow A g (t + p₁.2), p₂.2 + (t + p₁.2)) =
          Quot.mk _ (A.mul (ringPow A g (t + p₁.2)) A.one, 0 + (p₁.2 + (t + p₂.2)))
        rw [A.mul_one, Nat.zero_add, hidx]
      have hL1 : @tensorPure A M (LocAlg A g).toMod p₁.1 (Quot.mk _ (A.one, p₁.2)) =
          @tensorPure A M (LocAlg A g).toMod (M.act (ringPow A g (t + p₂.2)) p₁.1) u₀ :=
        (congrArg (@tensorPure A M (LocAlg A g).toMod p₁.1) (hs1.trans ha1)).trans
          (tensorPure_act_mid M (LocAlg A g).toMod (ringPow A g (t + p₂.2)) p₁.1 u₀).symm
      have hL2 : @tensorPure A M (LocAlg A g).toMod p₂.1 (Quot.mk _ (A.one, p₂.2)) =
          @tensorPure A M (LocAlg A g).toMod (M.act (ringPow A g (t + p₁.2)) p₂.1) u₀ :=
        (congrArg (@tensorPure A M (LocAlg A g).toMod p₂.1) (hs2.trans ha2)).trans
          (tensorPure_act_mid M (LocAlg A g).toMod (ringPow A g (t + p₁.2)) p₂.1 u₀).symm
      have hm0 : M.add (M.act (ringPow A g (t + p₂.2)) p₁.1) (M.neg (M.act (ringPow A g (t + p₁.2)) p₂.1)) =
          M.zero := by
        rw [ringPow_add, ringPow_add, M.mul_act, M.mul_act, ← mod_act_neg, ← M.act_add, ht]
      have hdiff : (TensorAb A M (LocAlg A g).toMod).add
          (@tensorPure A M (LocAlg A g).toMod (M.act (ringPow A g (t + p₂.2)) p₁.1) u₀)
          ((TensorAb A M (LocAlg A g).toMod).neg
            (@tensorPure A M (LocAlg A g).toMod (M.act (ringPow A g (t + p₁.2)) p₂.1) u₀)) =
          (TensorAb A M (LocAlg A g).toMod).zero :=
        (congrArg ((TensorAb A M (LocAlg A g).toMod).add _)
            (tensorPure_neg_left M (LocAlg A g).toMod _ u₀).symm).trans
          ((tensorPure_add_left M (LocAlg A g).toMod _ _ u₀).symm.trans
            ((congrArg (fun z => @tensorPure A M (LocAlg A g).toMod z u₀) hm0).trans
              (tensorPure_zero_left M (LocAlg A g).toMod u₀)))
      apply ab_eq_of_sub_eq_zero (TensorAb A M (LocAlg A g).toMod)
      exact ((congrArg (fun u => (TensorAb A M (LocAlg A g).toMod).add u
          ((TensorAb A M (LocAlg A g).toMod).neg (@tensorPure A M (LocAlg A g).toMod p₂.1 (Quot.mk _ (A.one, p₂.2))))) hL1).trans
        (congrArg (fun v => (TensorAb A M (LocAlg A g).toMod).add _
          ((TensorAb A M (LocAlg A g).toMod).neg v)) hL2)).trans hdiff)
  map_zero := tensorPure_zero_left M (LocAlg A g).toMod _
  map_add := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    change @tensorPure A M (LocAlg A g).toMod
        (M.add (M.act (ringPow A g q.2) p.1) (M.act (ringPow A g p.2) q.1))
        (Quot.mk _ (A.one, p.2 + q.2)) =
      (TensorAb A M (LocAlg A g).toMod).add
        (@tensorPure A M (LocAlg A g).toMod p.1 (Quot.mk _ (A.one, p.2)))
        (@tensorPure A M (LocAlg A g).toMod q.1 (Quot.mk _ (A.one, q.2)))
    let u0 : (LocAlg A g).Carrier := Quot.mk _ (A.one, p.2 + q.2)
    have hq1 : (LocAlg A g).toMod.act (ringPow A g q.2) u0 = Quot.mk _ (A.one, p.2) := by
      change Quot.mk _ (A.mul (ringPow A g q.2) A.one, 0 + (p.2 + q.2)) = Quot.mk _ (A.one, p.2)
      rw [Nat.zero_add]
      exact locMod_scale g (selfMod A) A.one p.2 q.2
    have hq2 : (LocAlg A g).toMod.act (ringPow A g p.2) u0 = Quot.mk _ (A.one, q.2) := by
      change Quot.mk _ (A.mul (ringPow A g p.2) A.one, 0 + (p.2 + q.2)) = Quot.mk _ (A.one, q.2)
      rw [Nat.zero_add, Nat.add_comm p.2 q.2]
      exact locMod_scale g (selfMod A) A.one q.2 p.2
    have ht1 : @tensorPure A M (LocAlg A g).toMod (M.act (ringPow A g q.2) p.1) u0 =
        @tensorPure A M (LocAlg A g).toMod p.1 (Quot.mk _ (A.one, p.2)) :=
      (tensorPure_act_mid M (LocAlg A g).toMod (ringPow A g q.2) p.1 u0).trans
        (congrArg (@tensorPure A M (LocAlg A g).toMod p.1) hq1)
    have ht2 : @tensorPure A M (LocAlg A g).toMod (M.act (ringPow A g p.2) q.1) u0 =
        @tensorPure A M (LocAlg A g).toMod q.1 (Quot.mk _ (A.one, q.2)) :=
      (tensorPure_act_mid M (LocAlg A g).toMod (ringPow A g p.2) q.1 u0).trans
        (congrArg (@tensorPure A M (LocAlg A g).toMod q.1) hq2)
    have hs1 := congrArg (fun u => (TensorAb A M (LocAlg A g).toMod).add u
        (@tensorPure A M (LocAlg A g).toMod (M.act (ringPow A g p.2) q.1) u0)) ht1
    have hs2 := congrArg (fun v => (TensorAb A M (LocAlg A g).toMod).add
        (@tensorPure A M (LocAlg A g).toMod p.1 (Quot.mk _ (A.one, p.2))) v) ht2
    exact (tensorPure_add_left M (LocAlg A g).toMod
        (M.act (ringPow A g q.2) p.1) (M.act (ringPow A g p.2) q.1) u0).trans (hs1.trans hs2)
  map_neg := fun x => by
    induction x using Quot.ind with | _ p =>
    exact tensorPure_neg_left M (LocAlg A g).toMod p.1 (Quot.mk _ (A.one, p.2))
  map_act := fun a x => by
    induction x using Quot.ind with | _ p => rfl

def tensorToLoc {A : CommRing} (g : A.Carrier) (M : Mod A) :
    ModHom (ModTensor A M (LocAlg A g).toMod) (LocMod A g M) :=
  tensorLiftMod M (LocAlg A g).toMod (LocMod A g M)
    (fun m => Quot.lift (fun q => Quot.mk _ (M.act q.1 m, q.2)) (fun q₁ q₂ hq => by
      rcases hq with ⟨t, ht⟩
      apply Quot.sound; refine ⟨t, ?_⟩
      change M.act (ringPow A g t) (M.add (M.act (ringPow A g q₂.2) (M.act q₁.1 m))
        (M.neg (M.act (ringPow A g q₁.2) (M.act q₂.1 m)))) = M.zero
      rw [← M.mul_act, ← M.mul_act, ← mod_neg_act, ← M.add_act, ← M.mul_act]
      change M.act (A.mul (ringPow A g t) (A.add (A.mul (ringPow A g q₂.2) q₁.1)
        (A.neg (A.mul (ringPow A g q₁.2) q₂.1)))) m = M.zero
      change A.mul (ringPow A g t) (A.add (A.mul (ringPow A g q₂.2) q₁.1)
        (A.neg (A.mul (ringPow A g q₁.2) q₂.1))) = A.zero at ht
      rw [ht, mod_zero_act]))
    (fun m₁ m₂ b => by
      induction b using Quot.ind with | _ q =>
      change Quot.mk _ (M.act q.1 (M.add m₁ m₂), q.2) =
        (LocMod A g M).add (Quot.mk _ (M.act q.1 m₁, q.2)) (Quot.mk _ (M.act q.1 m₂, q.2))
      apply Quot.sound; refine ⟨0, ?_⟩
      change M.act A.one (M.add (M.act (ringPow A g (q.2 + q.2)) (M.act q.1 (M.add m₁ m₂)))
        (M.neg (M.act (ringPow A g q.2)
          (M.add (M.act (ringPow A g q.2) (M.act q.1 m₁)) (M.act (ringPow A g q.2) (M.act q.1 m₂)))))) = M.zero
      rw [M.one_act, ringPow_add A g q.2 q.2, M.act_add, M.act_add, M.act_add,
          M.mul_act (ringPow A g q.2) (ringPow A g q.2), M.mul_act (ringPow A g q.2) (ringPow A g q.2),
          ab_sub_self M.toAbGroup])
    (fun m b₁ b₂ => by
      induction b₁ using Quot.ind with | _ q₁ =>
      induction b₂ using Quot.ind with | _ q₂ =>
      change Quot.mk _ (M.act (A.add (A.mul (ringPow A g q₂.2) q₁.1) (A.mul (ringPow A g q₁.2) q₂.1)) m, q₁.2 + q₂.2) =
        (LocMod A g M).add (Quot.mk _ (M.act q₁.1 m, q₁.2)) (Quot.mk _ (M.act q₂.1 m, q₂.2))
      rw [M.add_act, M.mul_act, M.mul_act]
      rfl)
    (fun a m b => by
      induction b using Quot.ind with | _ q =>
      change Quot.mk _ (M.act q.1 (M.act a m), q.2) = Quot.mk _ (M.act (A.mul a q.1) m, 0 + q.2)
      rw [Nat.zero_add, ← M.mul_act, A.mul_comm q.1 a])
    (fun a m b => by
      induction b using Quot.ind with | _ q =>
      change Quot.mk _ (M.act q.1 (M.act a m), q.2) = Quot.mk _ (M.act a (M.act q.1 m), q.2)
      rw [← M.mul_act, ← M.mul_act, A.mul_comm q.1 a])

lemma loc_tensor_iso {A : CommRing} (g : A.Carrier) (M : Mod A) :
    (∀ x, (tensorToLoc g M).toFun ((locToTensor g M).toFun x) = x) ∧
    (∀ y, (locToTensor g M).toFun ((tensorToLoc g M).toFun y) = y) := by
  constructor
  · intro x
    induction x using Quot.ind with | _ p =>
    change Quot.mk _ (M.act A.one p.1, p.2) = Quot.mk _ p
    rw [M.one_act]
  · have hcomp : modHomComp (locToTensor g M) (tensorToLoc g M) =
        ModHom.id (ModTensor A M (LocAlg A g).toMod) := by
      apply modHom_tensor_ext; intro m b
      induction b using Quot.ind with | _ q =>
      change @tensorPure A M (LocAlg A g).toMod (M.act q.1 m) (Quot.mk _ (A.one, q.2)) =
        @tensorPure A M (LocAlg A g).toMod m (Quot.mk _ q)
      have hq : (LocAlg A g).toMod.act q.1 (Quot.mk (LocModRel A g (selfMod A)) (A.one, q.2)) =
          Quot.mk _ q := by
        change Quot.mk _ (A.mul q.1 A.one, 0 + q.2) = Quot.mk _ q
        rw [Nat.zero_add, A.mul_one]
      exact (tensorPure_act_mid M (LocAlg A g).toMod q.1 m
        (Quot.mk (LocModRel A g (selfMod A)) (A.one, q.2))).trans
        (congrArg (@tensorPure A M (LocAlg A g).toMod m) hq)
    intro y; exact congrArg (fun f => f.toFun y) hcomp

def locMap {A : CommRing} (g : A.Carrier) {M N : Mod A} (f : ModHom M N) :
    ModHom (LocMod A g M) (LocMod A g N) where
  toFun := Quot.lift (fun p => Quot.mk _ (f.toFun p.1, p.2)) (fun p q h => by
    rcases h with ⟨t, ht⟩
    apply Quot.sound; refine ⟨t, ?_⟩
    change N.act (ringPow A g t) (N.add (N.act (ringPow A g q.2) (f.toFun p.1))
      (N.neg (N.act (ringPow A g p.2) (f.toFun q.1)))) = N.zero
    rw [← f.map_act, ← f.map_act, ← f.map_neg, ← f.map_add, ← f.map_act, ht, f.map_zero])
  map_zero := by change Quot.mk _ (f.toFun M.zero, 0) = Quot.mk _ (N.zero, 0); rw [f.map_zero]
  map_add := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    change Quot.mk _ (f.toFun (M.add (M.act (ringPow A g q.2) p.1) (M.act (ringPow A g p.2) q.1)), p.2 + q.2) = _
    rw [f.map_add, f.map_act, f.map_act]; rfl
  map_neg := fun x => by
    induction x using Quot.ind with | _ p =>
    change Quot.mk _ (f.toFun (M.neg p.1), p.2) = Quot.mk _ (N.neg (f.toFun p.1), p.2)
    rw [f.map_neg]
  map_act := fun a x => by
    induction x using Quot.ind with | _ p =>
    change Quot.mk _ (f.toFun (M.act a p.1), p.2) = Quot.mk _ (N.act a (f.toFun p.1), p.2)
    rw [f.map_act]

lemma tensorToLoc_nat {A : CommRing} (g : A.Carrier) {M N : Mod A} (f : ModHom M N)
    (x : (ModTensor A M (LocAlg A g).toMod).Carrier) :
    (tensorToLoc g N).toFun ((modTensorMap f (ModHom.id (LocAlg A g).toMod)).toFun x) =
      (locMap g f).toFun ((tensorToLoc g M).toFun x) := by
  have hcomp : modHomComp (tensorToLoc g N) (modTensorMap f (ModHom.id (LocAlg A g).toMod)) =
      modHomComp (locMap g f) (tensorToLoc g M) := by
    apply modHom_tensor_ext; intro m b
    induction b using Quot.ind with | _ q =>
    change Quot.mk _ (N.act q.1 (f.toFun m), q.2) = Quot.mk _ (f.toFun (M.act q.1 m), q.2)
    rw [f.map_act]
  exact congrArg (fun k => k.toFun x) hcomp

lemma isFlat_locAlg (A : CommRing) (g : A.Carrier) : IsFlat (LocAlg A g) := by
  intro L M N f h hex
  have hex_loc : IsModExactAt (locMap g f) (locMap g h) := by
    intro x
    induction x using Quot.ind with | _ p =>
    constructor
    · intro hx
      change (Quot.mk (LocModRel A g N) (h.toFun p.1, p.2) : (LocMod A g N).Carrier) = (LocMod A g N).zero at hx
      rw [locMod_eq_zero_iff] at hx
      rcases hx with ⟨t, ht⟩
      rw [← h.map_act] at ht
      rcases (hex (M.act (ringPow A g t) p.1)).mp ht with ⟨l, hl⟩
      refine ⟨Quot.mk _ (l, p.2 + t), ?_⟩
      change Quot.mk _ (f.toFun l, p.2 + t) = Quot.mk _ p
      rw [hl]
      exact locMod_scale g M p.1 p.2 t
    · rintro ⟨w, hw⟩
      rw [← hw]
      induction w using Quot.ind with | _ q =>
      change (Quot.mk (LocModRel A g N) (h.toFun (f.toFun q.1), q.2) : (LocMod A g N).Carrier) = (LocMod A g N).zero
      have h0 : h.toFun (f.toFun q.1) = N.zero := (hex (f.toFun q.1)).mpr ⟨q.1, rfl⟩
      rw [h0]
      exact Quot.sound (locModRel_zero g N N.zero q.2 0 (mod_act_zero N _))
  exact isModExactAt_comp_iso (locMap g f) (locMap g h)
    (modTensorMap f (ModHom.id (LocAlg A g).toMod))
    (modTensorMap h (ModHom.id (LocAlg A g).toMod))
    (locToTensor g L) (locToTensor g M) (locToTensor g N)
    ⟨tensorToLoc g L, (loc_tensor_iso g L).1, (loc_tensor_iso g L).2⟩
    ⟨tensorToLoc g M, (loc_tensor_iso g M).1, (loc_tensor_iso g M).2⟩
    ⟨tensorToLoc g N, (loc_tensor_iso g N).1, (loc_tensor_iso g N).2⟩
    (fun z => by
      have := congrArg (locToTensor g M).toFun (tensorToLoc_nat g f ((locToTensor g L).toFun z))
      rw [(loc_tensor_iso g M).2, (loc_tensor_iso g L).1] at this
      exact this.symm)
    (fun z => by
      have := congrArg (locToTensor g N).toFun (tensorToLoc_nat g h ((locToTensor g M).toFun z))
      rw [(loc_tensor_iso g N).2, (loc_tensor_iso g M).1] at this
      exact this.symm)
    hex_loc

lemma isFlat_prodLocAlg (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) :
    IsFlat (ProdLocAlg A f) := by
  intro L M N g h hex
  let G := fun (X : Mod A) => ProdMod A k (fun i => ModTensor A X (LocAlg A (f i)).toMod)
  let prodG : ModHom (G L) (G M) :=
    { toFun := fun x i => (modTensorMap g (ModHom.id (LocAlg A (f i)).toMod)).toFun (x i)
      map_zero := funext fun i => (modTensorMap g (ModHom.id (LocAlg A (f i)).toMod)).map_zero
      map_add := fun x y => funext fun i => (modTensorMap g (ModHom.id (LocAlg A (f i)).toMod)).map_add (x i) (y i)
      map_neg := fun x => funext fun i => (modTensorMap g (ModHom.id (LocAlg A (f i)).toMod)).map_neg (x i)
      map_act := fun a x => funext fun i => (modTensorMap g (ModHom.id (LocAlg A (f i)).toMod)).map_act a (x i) }
  let prodH : ModHom (G M) (G N) :=
    { toFun := fun y i => (modTensorMap h (ModHom.id (LocAlg A (f i)).toMod)).toFun (y i)
      map_zero := funext fun i => (modTensorMap h (ModHom.id (LocAlg A (f i)).toMod)).map_zero
      map_add := fun x y => funext fun i => (modTensorMap h (ModHom.id (LocAlg A (f i)).toMod)).map_add (x i) (y i)
      map_neg := fun x => funext fun i => (modTensorMap h (ModHom.id (LocAlg A (f i)).toMod)).map_neg (x i)
      map_act := fun a x => funext fun i => (modTensorMap h (ModHom.id (LocAlg A (f i)).toMod)).map_act a (x i) }
  have hex_prod : IsModExactAt prodG prodH := by
    intro y
    constructor
    · intro hy
      have hcoord : ∀ i : Fin k, ∃ li : (ModTensor A L (LocAlg A (f i)).toMod).Carrier,
          (modTensorMap g (ModHom.id (LocAlg A (f i)).toMod)).toFun li = y i := fun i =>
        (isFlat_locAlg A (f i) g h hex (y i)).mp (congrFun hy i)
      refine ⟨fun i => Classical.choose (hcoord i), ?_⟩
      funext i
      exact Classical.choose_spec (hcoord i)
    · rintro ⟨l, rfl⟩
      funext i
      exact (isFlat_locAlg A (f i) g h hex ((modTensorMap g (ModHom.id (LocAlg A (f i)).toMod)).toFun (l i))).mpr
        ⟨l i, rfl⟩
  exact isModExactAt_comp_iso _ _
    (modTensorMap g (ModHom.id (ProdLocAlg A f).toMod))
    (modTensorMap h (ModHom.id (ProdLocAlg A f).toMod))
    (tensorProdModBwd L k (fun i => (LocAlg A (f i)).toMod))
    (tensorProdModBwd M k (fun i => (LocAlg A (f i)).toMod))
    (tensorProdModBwd N k (fun i => (LocAlg A (f i)).toMod))
    ⟨tensorProdModFwd L k (fun i => (LocAlg A (f i)).toMod),
      (tensorProdMod_iso L k (fun i => (LocAlg A (f i)).toMod)).2,
      (tensorProdMod_iso L k (fun i => (LocAlg A (f i)).toMod)).1⟩
    ⟨tensorProdModFwd M k (fun i => (LocAlg A (f i)).toMod),
      (tensorProdMod_iso M k (fun i => (LocAlg A (f i)).toMod)).2,
      (tensorProdMod_iso M k (fun i => (LocAlg A (f i)).toMod)).1⟩
    ⟨tensorProdModFwd N k (fun i => (LocAlg A (f i)).toMod),
      (tensorProdMod_iso N k (fun i => (LocAlg A (f i)).toMod)).2,
      (tensorProdMod_iso N k (fun i => (LocAlg A (f i)).toMod)).1⟩
    (fun z => by
      have hnat := tensorProdMod_nat g k (fun i => (LocAlg A (f i)).toMod)
        ((tensorProdModBwd L k _).toFun z)
      rw [(tensorProdMod_iso L k _).2] at hnat
      have h2 := congrArg (tensorProdModBwd M k _).toFun hnat
      rw [(tensorProdMod_iso M k _).1] at h2
      exact h2.symm)
    (fun z => by
      have hnat := tensorProdMod_nat h k (fun i => (LocAlg A (f i)).toMod)
        ((tensorProdModBwd M k _).toFun z)
      rw [(tensorProdMod_iso M k _).2] at hnat
      have h2 := congrArg (tensorProdModBwd N k _).toFun hnat
      rw [(tensorProdMod_iso N k _).1] at h2
      exact h2.symm)
    hex_prod

def finNatSum : ∀ k : Nat, (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, t => finNatSum k (fun i => t i.castSucc) + t (Fin.last k)

lemma finNatSum_dec {k : Nat} (t : Fin k → Nat) (i₀ : Fin k) (s : Nat) (hs : t i₀ = s + 1) :
    finNatSum k (fun i => if i = i₀ then s else t i) + 1 = finNatSum k t := by
  induction k with
  | zero => exact Fin.elim0 i₀
  | succ m ih =>
    change (finNatSum m (fun i => if i.castSucc = i₀ then s else t i.castSucc) +
        (if Fin.last m = i₀ then s else t (Fin.last m))) + 1 =
      finNatSum m (fun i => t i.castSucc) + t (Fin.last m)
    by_cases hlast : i₀ = Fin.last m
    · subst hlast
      have hneq : ∀ i : Fin m, i.castSucc ≠ Fin.last m := fun i heq => by
        have hv := congrArg Fin.val heq
        have hi := i.isLt
        change i.val = m at hv; omega
      have hfun : (fun i : Fin m => if i.castSucc = Fin.last m then s else t i.castSucc) =
          (fun i : Fin m => t i.castSucc) := by
        funext i; rw [if_neg (hneq i)]
      rw [hfun, if_pos rfl, hs]
      omega
    · have hlt : i₀.val < m := by
        have h1 := i₀.isLt
        have h2 : i₀.val ≠ m := fun heq => hlast (Fin.ext heq)
        omega
      have hne_last : Fin.last m ≠ i₀ := Ne.symm hlast
      rw [if_neg hne_last]
      have hcast_eq : (fun i : Fin m => if i.castSucc = i₀ then s else t i.castSucc) =
          (fun i : Fin m => if i = ⟨i₀.val, hlt⟩ then s else t i.castSucc) := by
        funext i
        by_cases h : i = ⟨i₀.val, hlt⟩
        · have hv : i.val = i₀.val := congrArg (fun x : Fin m => x.val) h
          have hc : i.castSucc = i₀ := Fin.ext hv
          rw [if_pos hc, if_pos h]
        · have hnc : i.castSucc ≠ i₀ := fun hc =>
            have hv : i.val = i₀.val := congrArg (fun x : Fin (m + 1) => x.val) hc
            h (Fin.ext hv)
          rw [if_neg hnc, if_neg h]
      rw [hcast_eq]
      have hrec := ih (fun i => t i.castSucc) ⟨i₀.val, hlt⟩ hs
      omega

lemma abFinSum_mod_act {A : CommRing} (M : Mod A) (m : M.Carrier) :
    ∀ (k : Nat) (c : Fin k → A.Carrier),
      M.act (abFinSum A.toAbGroup k c) m = abFinSum M.toAbGroup k (fun i => M.act (c i) m)
  | 0, _ => mod_zero_act M m
  | l + 1, c => by
    change M.act (A.add (abFinSum A.toAbGroup l (fun i => c i.castSucc)) (c (Fin.last l))) m =
      M.add (abFinSum M.toAbGroup l (fun i => M.act (c i.castSucc) m)) (M.act (c (Fin.last l)) m)
    rw [M.add_act, abFinSum_mod_act M m l (fun i => c i.castSucc)]

lemma unitCovering_nilpotent_zero {A : CommRing} {k : Nat} (f : Fin k → A.Carrier)
    (a : Fin k → A.Carrier) (hcov : abFinSum A.toAbGroup k (fun i => A.mul (a i) (f i)) = A.one)
    (M : Mod A) :
    ∀ (S : Nat) (t : Fin k → Nat) (m : M.Carrier),
      finNatSum k t = S →
      (∀ i : Fin k, M.act (ringPow A (f i) (t i)) m = M.zero) →
      m = M.zero := by
  intro S t m hS ht
  have hbound : ∀ (bound : Nat) (t : Fin k → Nat) (m : M.Carrier),
      finNatSum k t ≤ bound →
      (∀ i : Fin k, M.act (ringPow A (f i) (t i)) m = M.zero) →
      m = M.zero := by
    intro bound
    induction bound with
    | zero =>
      intro t m hS ht
      by_cases hk : k = 0
      · subst hk
        have h01 : A.zero = A.one := hcov
        calc
          m = M.act A.one m := (M.one_act m).symm
          _ = M.act A.zero m := by rw [← h01]
          _ = M.zero := mod_zero_act M m
      · by_cases hex0 : ∃ i : Fin k, t i = 0
        · rcases hex0 with ⟨i₀, hi₀⟩
          have h1 := ht i₀
          rw [hi₀] at h1
          change M.act A.one m = M.zero at h1
          rw [M.one_act] at h1
          exact h1
        · exfalso
          cases k with
          | zero => exact hk rfl
          | succ k' =>
            have hge : 1 ≤ finNatSum (k' + 1) t := by
              have hne : t (Fin.last k') ≠ 0 := fun h => hex0 ⟨Fin.last k', h⟩
              change 1 ≤ finNatSum k' (fun i => t i.castSucc) + t (Fin.last k')
              omega
            omega
    | succ b ih =>
      intro t m hS ht
      by_cases hk : k = 0
      · subst hk
        have h01 : A.zero = A.one := hcov
        calc
          m = M.act A.one m := (M.one_act m).symm
          _ = M.act A.zero m := by rw [← h01]
          _ = M.zero := mod_zero_act M m
      · have hpos : ∃ i : Fin k, t i = 0 ∨ ∀ j : Fin k, ∃ s : Nat, t j = s + 1 := by
          by_cases hex0 : ∃ i : Fin k, t i = 0
          · rcases hex0 with ⟨i, hi⟩; exact ⟨i, Or.inl hi⟩
          · have hkpos : 0 < k := by omega
            refine ⟨⟨0, hkpos⟩, Or.inr (fun j => ?_)⟩
            have hj0 : t j ≠ 0 := fun h => hex0 ⟨j, h⟩
            exact ⟨t j - 1, by omega⟩
        rcases hpos with ⟨i₀, hi₀ | hall⟩
        · have h1 := ht i₀
          rw [hi₀] at h1
          change M.act A.one m = M.zero at h1
          rw [M.one_act] at h1
          exact h1
        · have hfi : ∀ i : Fin k, M.act (f i) m = M.zero := fun i => by
            rcases hall i with ⟨s, hs⟩
            let t' : Fin k → Nat := fun j => if j = i then s else t j
            have hdec : finNatSum k t' + 1 = finNatSum k t := finNatSum_dec t i s hs
            apply ih t' (M.act (f i) m) (by omega)
            intro j
            by_cases hj : j = i
            · subst hj
              dsimp only [t']
              rw [if_pos rfl, ← M.mul_act]
              have hpow : A.mul (ringPow A (f j) s) (f j) = ringPow A (f j) (s + 1) := rfl
              rw [hpow, ← hs]
              exact ht j
            · dsimp only [t']
              rw [if_neg hj, ← M.mul_act, A.mul_comm, M.mul_act, ht j, mod_act_zero]
          calc
            m = M.act A.one m := (M.one_act m).symm
            _ = M.act (abFinSum A.toAbGroup k (fun i => A.mul (a i) (f i))) m := by rw [hcov]
            _ = abFinSum M.toAbGroup k (fun i => M.act (A.mul (a i) (f i)) m) :=
              abFinSum_mod_act M m k (fun i => A.mul (a i) (f i))
            _ = M.zero := by
              apply abFinSum_eq_zero; intro i
              rw [M.mul_act, hfi i, mod_act_zero]
  exact hbound S t m (by omega) ht

lemma isFaithfullyFlat_prodLocAlg {A : CommRing} {k : Nat} (f : Fin k → A.Carrier)
    (hcov : IsUnitCovering f) :
    IsFaithfullyFlat (ProdLocAlg A f) := by
  refine ⟨isFlat_prodLocAlg A f, fun M hzero => ?_⟩
  rcases hcov with ⟨a, ha⟩
  intro m
  have hloc0 : ∀ i : Fin k, ∃ t : Nat, M.act (ringPow A (f i) t) m = M.zero := by
    intro i
    have hz : (tensorProdModFwd M k (fun j => (LocAlg A (f j)).toMod)).toFun
        (@tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).one) =
        (ProdMod A k (fun j => ModTensor A M (LocAlg A (f j)).toMod)).zero :=
      (congrArg (tensorProdModFwd M k (fun j => (LocAlg A (f j)).toMod)).toFun
        (hzero (@tensorPure A M (ProdLocAlg A f).toMod m (ProdLocAlg A f).one))).trans
        ((tensorProdModFwd M k (fun j => (LocAlg A (f j)).toMod)).map_zero)
    have hzi := congrFun hz i
    change @tensorPure A M (LocAlg A (f i)).toMod m (LocAlg A (f i)).one =
      (ModTensor A M (LocAlg A (f i)).toMod).zero at hzi
    have hloc := congrArg (tensorToLoc (f i) M).toFun hzi
    rw [(tensorToLoc (f i) M).map_zero] at hloc
    change (Quot.mk (LocModRel A (f i) M) (M.act A.one m, 0) : (LocMod A (f i) M).Carrier) =
      (LocMod A (f i) M).zero at hloc
    rw [M.one_act, locMod_eq_zero_iff] at hloc
    exact hloc
  let t : Fin k → Nat := fun i => Classical.choose (hloc0 i)
  have ht : ∀ i : Fin k, M.act (ringPow A (f i) (t i)) m = M.zero :=
    fun i => Classical.choose_spec (hloc0 i)
  exact unitCovering_nilpotent_zero f a ha M (finNatSum k t) t m rfl ht

/-! ## Section F: Cochain Complex Isomorphism Amitsur ≅ Čech (Part 3) -/

lemma locModCast_mk {A : CommRing} (M : Mod A) {g₁ g₂ : A.Carrier} (h : g₁ = g₂)
    (m : M.Carrier) (p : Nat) :
    (locModCast M h).toFun (Quot.mk _ (m, p)) = Quot.mk _ (m, p) := by
  cases h; rfl

def locMulTensor {A : CommRing} (g h : A.Carrier) (M : Mod A) :
    ModHom (ModTensor A (LocMod A g M) (LocAlg A h).toMod) (LocMod A (A.mul g h) M) :=
  let step : (A.Carrier × Nat) → ModHom (LocMod A g M) (LocMod A (A.mul g h) M) := fun q =>
    { toFun := Quot.lift (fun p => Quot.mk _ (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p.2))) p.1, p.2 + q.2))
        (fun p₁ p₂ hp => by
          rcases hp with ⟨t, ht⟩
          apply Quot.sound; refine ⟨t, ?_⟩
          change M.act (ringPow A (A.mul g h) t)
            (M.add (M.act (ringPow A (A.mul g h) (p₂.2 + q.2))
                (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p₁.2))) p₁.1))
              (M.neg (M.act (ringPow A (A.mul g h) (p₁.2 + q.2))
                (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p₂.2))) p₂.1)))) = M.zero
          rw [ringPow_mul, ringPow_mul, ringPow_mul,
              ringPow_add A g p₂.2 q.2, ringPow_add A h p₂.2 q.2,
              ringPow_add A g p₁.2 q.2, ringPow_add A h p₁.2 q.2]
          have heq : M.add
              (M.act (A.mul (A.mul (ringPow A g p₂.2) (ringPow A g q.2)) (A.mul (ringPow A h p₂.2) (ringPow A h q.2)))
                (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p₁.2))) p₁.1))
              (M.neg (M.act (A.mul (A.mul (ringPow A g p₁.2) (ringPow A g q.2)) (A.mul (ringPow A h p₁.2) (ringPow A h q.2)))
                (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p₂.2))) p₂.1))) =
              M.act (A.mul q.1 (A.mul (A.mul (ringPow A g q.2) (ringPow A g q.2))
                (A.mul (ringPow A h q.2) (A.mul (ringPow A h p₁.2) (ringPow A h p₂.2)))))
                (M.add (M.act (ringPow A g p₂.2) p₁.1) (M.neg (M.act (ringPow A g p₁.2) p₂.1))) := by
            rw [M.act_add, mod_act_neg, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
            congr 1
            · congr 1
              simp only [A.mul_assoc]
              rw [A.mul_comm (ringPow A g p₂.2),
                  A.mul_assoc (ringPow A g q.2) _ (ringPow A g p₂.2),
                  A.mul_assoc (ringPow A h p₂.2) _ (ringPow A g p₂.2),
                  A.mul_assoc (ringPow A h q.2) _ (ringPow A g p₂.2),
                  A.mul_assoc q.1 _ (ringPow A g p₂.2),
                  A.mul_assoc (ringPow A g q.2) _ (ringPow A g p₂.2),
                  A.mul_comm (ringPow A h p₂.2),
                  A.mul_assoc (ringPow A h q.2) _ (ringPow A h p₂.2),
                  A.mul_assoc q.1 _ (ringPow A h p₂.2),
                  A.mul_assoc (ringPow A g q.2) _ (ringPow A h p₂.2),
                  A.mul_assoc (ringPow A h p₁.2) _ (ringPow A h p₂.2),
                  A.mul_comm (ringPow A g p₂.2) (ringPow A h p₂.2),
                  ← A.mul_assoc (ringPow A h q.2) q.1, A.mul_comm (ringPow A h q.2) q.1,
                  A.mul_assoc q.1 (ringPow A h q.2),
                  ← A.mul_assoc (ringPow A g q.2) q.1, A.mul_comm (ringPow A g q.2) q.1,
                  A.mul_assoc q.1 (ringPow A g q.2),
                  ← A.mul_assoc (ringPow A h q.2) (ringPow A g q.2),
                  A.mul_comm (ringPow A h q.2) (ringPow A g q.2),
                  A.mul_assoc (ringPow A g q.2) (ringPow A h q.2)]
            · congr 1; congr 1
              simp only [A.mul_assoc]
              rw [A.mul_comm (ringPow A g p₁.2),
                  A.mul_assoc (ringPow A g q.2) _ (ringPow A g p₁.2),
                  A.mul_assoc (ringPow A h p₁.2) _ (ringPow A g p₁.2),
                  A.mul_assoc (ringPow A h q.2) _ (ringPow A g p₁.2),
                  A.mul_assoc q.1 _ (ringPow A g p₁.2),
                  A.mul_assoc (ringPow A g q.2) (ringPow A h p₂.2) (ringPow A g p₁.2),
                  A.mul_comm (ringPow A h p₁.2),
                  A.mul_assoc (ringPow A h q.2) _ (ringPow A h p₁.2),
                  A.mul_assoc q.1 _ (ringPow A h p₁.2),
                  A.mul_assoc (ringPow A g q.2) (A.mul (ringPow A h p₂.2) (ringPow A g p₁.2)) (ringPow A h p₁.2),
                  A.mul_comm (A.mul (ringPow A h p₂.2) (ringPow A g p₁.2)) (ringPow A h p₁.2),
                  ← A.mul_assoc (ringPow A h q.2) q.1, A.mul_comm (ringPow A h q.2) q.1,
                  A.mul_assoc q.1 (ringPow A h q.2),
                  ← A.mul_assoc (ringPow A g q.2) q.1, A.mul_comm (ringPow A g q.2) q.1,
                  A.mul_assoc q.1 (ringPow A g q.2),
                  ← A.mul_assoc (ringPow A h q.2) (ringPow A g q.2),
                  A.mul_comm (ringPow A h q.2) (ringPow A g q.2),
                  A.mul_assoc (ringPow A g q.2) (ringPow A h q.2)]
          rw [heq, ← M.mul_act (A.mul (ringPow A g t) (ringPow A h t)),
              A.mul_comm (A.mul (ringPow A g t) (ringPow A h t)),
              M.mul_act _ (A.mul (ringPow A g t) (ringPow A h t)),
              A.mul_comm (ringPow A g t) (ringPow A h t),
              M.mul_act (ringPow A h t) (ringPow A g t), ht, mod_act_zero, mod_act_zero])
      map_zero := by
        change Quot.mk _ (M.act _ M.zero, 0 + q.2) = (LocMod A (A.mul g h) M).zero
        rw [mod_act_zero]
        exact Quot.sound (locModRel_zero (A.mul g h) M M.zero (0 + q.2) 0 (mod_act_zero M _))
      map_add := fun x₁ x₂ => by
        induction x₁ using Quot.ind with | _ p₁ =>
        induction x₂ using Quot.ind with | _ p₂ =>
        apply Quot.sound; refine ⟨0, ?_⟩
        change M.act A.one (M.add (M.act (ringPow A (A.mul g h) ((p₁.2 + q.2) + (p₂.2 + q.2)))
            (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h (p₁.2 + p₂.2))))
              (M.add (M.act (ringPow A g p₂.2) p₁.1) (M.act (ringPow A g p₁.2) p₂.1))))
          (M.neg (M.act (ringPow A (A.mul g h) ((p₁.2 + p₂.2) + q.2))
            (M.add (M.act (ringPow A (A.mul g h) (p₂.2 + q.2))
                (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p₁.2))) p₁.1))
              (M.act (ringPow A (A.mul g h) (p₁.2 + q.2))
                (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p₂.2))) p₂.1)))))) = M.zero
        rw [M.one_act]
        have hnat1 : (p₁.2 + q.2) + (p₂.2 + q.2) = ((p₁.2 + p₂.2) + q.2) + q.2 := by omega
        have hpow1 := ringPow_add A (A.mul g h) ((p₁.2 + p₂.2) + q.2) q.2
        rw [hnat1, hpow1, M.mul_act (ringPow A (A.mul g h) ((p₁.2 + p₂.2) + q.2)) (ringPow A (A.mul g h) q.2),
            M.act_add, M.act_add,
            ← M.mul_act _ (ringPow A g p₂.2), ← M.mul_act _ (ringPow A g p₁.2)]
        have ht1 : M.act (ringPow A (A.mul g h) q.2)
            (M.act (A.mul (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h (p₁.2 + p₂.2)))) (ringPow A g p₂.2)) p₁.1) =
            M.act (ringPow A (A.mul g h) (p₂.2 + q.2))
              (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p₁.2))) p₁.1) := by
          rw [← M.mul_act, ← M.mul_act]
          congr 1
          rw [ringPow_mul, ringPow_mul, ringPow_add A g p₂.2 q.2, ringPow_add A h p₂.2 q.2,
              ringPow_add A h p₁.2 p₂.2]
          simp only [A.mul_assoc]
          rw [A.mul_comm (ringPow A h p₂.2) (ringPow A g p₂.2),
              ← A.mul_assoc (ringPow A h p₁.2) (ringPow A g p₂.2),
              A.mul_comm (ringPow A h p₁.2) (ringPow A g p₂.2),
              A.mul_assoc (ringPow A g p₂.2) (ringPow A h p₁.2),
              ← A.mul_assoc (ringPow A g q.2) (ringPow A g p₂.2),
              A.mul_comm (ringPow A g q.2) (ringPow A g p₂.2),
              A.mul_assoc (ringPow A g p₂.2) (ringPow A g q.2),
              ← A.mul_assoc q.1 (ringPow A g p₂.2), A.mul_comm q.1 (ringPow A g p₂.2),
              A.mul_assoc (ringPow A g p₂.2) q.1,
              ← A.mul_assoc (ringPow A h q.2) (ringPow A g p₂.2),
              A.mul_comm (ringPow A h q.2) (ringPow A g p₂.2),
              A.mul_assoc (ringPow A g p₂.2) (ringPow A h q.2),
              ← A.mul_assoc (ringPow A g q.2) (ringPow A g p₂.2),
              A.mul_comm (ringPow A g q.2) (ringPow A g p₂.2),
              A.mul_assoc (ringPow A g p₂.2) (ringPow A g q.2)]
          congr 1; congr 1
          rw [A.mul_comm (ringPow A h p₁.2) (ringPow A h p₂.2),
              ← A.mul_assoc (ringPow A g q.2) (ringPow A h p₂.2),
              A.mul_comm (ringPow A g q.2) (ringPow A h p₂.2),
              A.mul_assoc (ringPow A h p₂.2) (ringPow A g q.2),
              ← A.mul_assoc q.1 (ringPow A h p₂.2), A.mul_comm q.1 (ringPow A h p₂.2),
              A.mul_assoc (ringPow A h p₂.2) q.1,
              ← A.mul_assoc (ringPow A h q.2) (ringPow A h p₂.2),
              A.mul_comm (ringPow A h q.2) (ringPow A h p₂.2),
              A.mul_assoc (ringPow A h p₂.2) (ringPow A h q.2)]
        have ht2 : M.act (ringPow A (A.mul g h) q.2)
            (M.act (A.mul (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h (p₁.2 + p₂.2)))) (ringPow A g p₁.2)) p₂.1) =
            M.act (ringPow A (A.mul g h) (p₁.2 + q.2))
              (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p₂.2))) p₂.1) := by
          rw [← M.mul_act, ← M.mul_act]
          congr 1
          rw [ringPow_mul, ringPow_mul, ringPow_add A g p₁.2 q.2, ringPow_add A h p₁.2 q.2,
              ringPow_add A h p₁.2 p₂.2]
          simp only [A.mul_assoc]
          rw [A.mul_comm (ringPow A h p₂.2) (ringPow A g p₁.2),
              ← A.mul_assoc (ringPow A h p₁.2) (ringPow A g p₁.2),
              A.mul_comm (ringPow A h p₁.2) (ringPow A g p₁.2),
              A.mul_assoc (ringPow A g p₁.2) (ringPow A h p₁.2),
              ← A.mul_assoc (ringPow A g q.2) (ringPow A g p₁.2),
              A.mul_comm (ringPow A g q.2) (ringPow A g p₁.2),
              A.mul_assoc (ringPow A g p₁.2) (ringPow A g q.2),
              ← A.mul_assoc q.1 (ringPow A g p₁.2), A.mul_comm q.1 (ringPow A g p₁.2),
              A.mul_assoc (ringPow A g p₁.2) q.1,
              ← A.mul_assoc (ringPow A h q.2) (ringPow A g p₁.2),
              A.mul_comm (ringPow A h q.2) (ringPow A g p₁.2),
              A.mul_assoc (ringPow A g p₁.2) (ringPow A h q.2),
              ← A.mul_assoc (ringPow A g q.2) (ringPow A g p₁.2),
              A.mul_comm (ringPow A g q.2) (ringPow A g p₁.2),
              A.mul_assoc (ringPow A g p₁.2) (ringPow A g q.2)]
          congr 1; congr 1
          rw [← A.mul_assoc (ringPow A g q.2) (ringPow A h p₁.2),
              A.mul_comm (ringPow A g q.2) (ringPow A h p₁.2),
              A.mul_assoc (ringPow A h p₁.2) (ringPow A g q.2),
              ← A.mul_assoc q.1 (ringPow A h p₁.2), A.mul_comm q.1 (ringPow A h p₁.2),
              A.mul_assoc (ringPow A h p₁.2) q.1,
              ← A.mul_assoc (ringPow A h q.2) (ringPow A h p₁.2),
              A.mul_comm (ringPow A h q.2) (ringPow A h p₁.2),
              A.mul_assoc (ringPow A h p₁.2) (ringPow A h q.2)]
        rw [ht1, ht2, ab_sub_self M.toAbGroup]
      map_neg := fun x => by
        induction x using Quot.ind with | _ p =>
        change Quot.mk _ (M.act _ (M.neg p.1), p.2 + q.2) =
          Quot.mk _ (M.neg (M.act _ p.1), p.2 + q.2)
        rw [mod_act_neg]
      map_act := fun a x => by
        induction x using Quot.ind with | _ p =>
        change Quot.mk _ (M.act _ (M.act a p.1), p.2 + q.2) =
          Quot.mk _ (M.act a (M.act _ p.1), p.2 + q.2)
        rw [← M.mul_act, ← M.mul_act, A.mul_comm _ a] }
  have hstep_rel : ∀ q₁ q₂ : A.Carrier × Nat, LocModRel A h (selfMod A) q₁ q₂ → step q₁ = step q₂ := by
    intro q₁ q₂ hq
    rcases hq with ⟨t, ht⟩
    apply modHom_ext; intro x
    induction x using Quot.ind with | _ p =>
    apply Quot.sound; refine ⟨t, ?_⟩
    change M.act (ringPow A (A.mul g h) t)
      (M.add (M.act (ringPow A (A.mul g h) (p.2 + q₂.2))
          (M.act (A.mul q₁.1 (A.mul (ringPow A g q₁.2) (ringPow A h p.2))) p.1))
        (M.neg (M.act (ringPow A (A.mul g h) (p.2 + q₁.2))
          (M.act (A.mul q₂.1 (A.mul (ringPow A g q₂.2) (ringPow A h p.2))) p.1)))) = M.zero
    rw [ringPow_mul, ringPow_mul, ringPow_mul, ringPow_add A g p.2 q₂.2, ringPow_add A h p.2 q₂.2,
        ringPow_add A g p.2 q₁.2, ringPow_add A h p.2 q₁.2]
    have heq : M.add (M.act (A.mul (A.mul (ringPow A g p.2) (ringPow A g q₂.2))
          (A.mul (ringPow A h p.2) (ringPow A h q₂.2)))
          (M.act (A.mul q₁.1 (A.mul (ringPow A g q₁.2) (ringPow A h p.2))) p.1))
        (M.neg (M.act (A.mul (A.mul (ringPow A g p.2) (ringPow A g q₁.2))
          (A.mul (ringPow A h p.2) (ringPow A h q₁.2)))
          (M.act (A.mul q₂.1 (A.mul (ringPow A g q₂.2) (ringPow A h p.2))) p.1))) =
        M.act (A.mul (A.mul (ringPow A g p.2) (A.mul (ringPow A g q₁.2) (ringPow A g q₂.2)))
          (A.mul (ringPow A h p.2) (ringPow A h p.2)))
          (M.act (A.add (A.mul (ringPow A h q₂.2) q₁.1) (A.neg (A.mul (ringPow A h q₁.2) q₂.1))) p.1) := by
      rw [mod_sub_act, M.act_add, mod_act_neg, ← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
      congr 1
      · congr 1
        simp only [A.mul_assoc]
        congr 1
        rw [← A.mul_assoc q₁.1 (ringPow A g q₁.2) (ringPow A h p.2),
            A.mul_comm q₁.1 (ringPow A g q₁.2),
            A.mul_assoc (ringPow A g q₁.2) q₁.1 (ringPow A h p.2),
            ← A.mul_assoc (ringPow A h q₂.2) (ringPow A g q₁.2),
            A.mul_comm (ringPow A h q₂.2) (ringPow A g q₁.2),
            A.mul_assoc (ringPow A g q₁.2) (ringPow A h q₂.2),
            ← A.mul_assoc (ringPow A h p.2) (ringPow A g q₁.2),
            A.mul_comm (ringPow A h p.2) (ringPow A g q₁.2),
            A.mul_assoc (ringPow A g q₁.2) (ringPow A h p.2),
            ← A.mul_assoc (ringPow A g q₂.2) (ringPow A g q₁.2),
            A.mul_comm (ringPow A g q₂.2) (ringPow A g q₁.2),
            A.mul_assoc (ringPow A g q₁.2) (ringPow A g q₂.2)]
        congr 1; congr 1; congr 1
        rw [A.mul_comm (ringPow A h q₂.2) (A.mul q₁.1 (ringPow A h p.2)),
            A.mul_assoc q₁.1 (ringPow A h p.2) (ringPow A h q₂.2),
            A.mul_comm q₁.1 (A.mul (ringPow A h p.2) (ringPow A h q₂.2)),
            A.mul_assoc (ringPow A h p.2) (ringPow A h q₂.2) q₁.1,
            A.mul_comm (ringPow A h q₂.2) q₁.1]
      · congr 1; congr 1
        simp only [A.mul_assoc]
        congr 1; congr 1
        rw [← A.mul_assoc q₂.1 (ringPow A g q₂.2) (ringPow A h p.2),
            A.mul_comm q₂.1 (ringPow A g q₂.2),
            A.mul_assoc (ringPow A g q₂.2) q₂.1 (ringPow A h p.2),
            ← A.mul_assoc (ringPow A h q₁.2) (ringPow A g q₂.2),
            A.mul_comm (ringPow A h q₁.2) (ringPow A g q₂.2),
            A.mul_assoc (ringPow A g q₂.2) (ringPow A h q₁.2),
            ← A.mul_assoc (ringPow A h p.2) (ringPow A g q₂.2),
            A.mul_comm (ringPow A h p.2) (ringPow A g q₂.2),
            A.mul_assoc (ringPow A g q₂.2) (ringPow A h p.2)]
        congr 1; congr 1
        rw [A.mul_comm (ringPow A h q₁.2) (A.mul q₂.1 (ringPow A h p.2)),
            A.mul_assoc q₂.1 (ringPow A h p.2) (ringPow A h q₁.2),
            A.mul_comm q₂.1 (A.mul (ringPow A h p.2) (ringPow A h q₁.2)),
            A.mul_assoc (ringPow A h p.2) (ringPow A h q₁.2) q₂.1,
            A.mul_comm (ringPow A h q₁.2) q₂.1]
    rw [heq, M.mul_act (ringPow A g t) (ringPow A h t),
        ← M.mul_act (ringPow A h t), A.mul_comm (ringPow A h t), M.mul_act _ (ringPow A h t),
        ← M.mul_act (ringPow A h t)]
    change M.act _ (M.act _ (M.act (A.mul (ringPow A h t) (A.add (A.mul (ringPow A h q₂.2) q₁.1)
      (A.neg (A.mul (ringPow A h q₁.2) q₂.1)))) p.1)) = M.zero
    change A.mul (ringPow A h t) (A.add (A.mul (ringPow A h q₂.2) q₁.1)
      (A.neg (A.mul (ringPow A h q₁.2) q₂.1))) = A.zero at ht
    rw [ht, mod_zero_act, mod_act_zero, mod_act_zero]
  let stepQ : (LocAlg A h).Carrier → ModHom (LocMod A g M) (LocMod A (A.mul g h) M) :=
    Quot.lift step hstep_rel
  tensorLiftMod (LocMod A g M) (LocAlg A h).toMod (LocMod A (A.mul g h) M)
    (fun x b => (stepQ b).toFun x)
    (fun x₁ x₂ b => (stepQ b).map_add x₁ x₂)
    (fun x b₁ b₂ => by
      induction b₁ using Quot.ind with | _ q₁ =>
      induction b₂ using Quot.ind with | _ q₂ =>
      induction x using Quot.ind with | _ p =>
      apply Quot.sound; refine ⟨0, ?_⟩
      change M.act A.one (M.add (M.act (ringPow A (A.mul g h) ((p.2 + q₁.2) + (p.2 + q₂.2)))
          (M.act (A.mul (A.add (A.mul (ringPow A h q₂.2) q₁.1) (A.mul (ringPow A h q₁.2) q₂.1))
            (A.mul (ringPow A g (q₁.2 + q₂.2)) (ringPow A h p.2))) p.1))
        (M.neg (M.act (ringPow A (A.mul g h) (p.2 + (q₁.2 + q₂.2)))
          (M.add (M.act (ringPow A (A.mul g h) (p.2 + q₂.2))
              (M.act (A.mul q₁.1 (A.mul (ringPow A g q₁.2) (ringPow A h p.2))) p.1))
            (M.act (ringPow A (A.mul g h) (p.2 + q₁.2))
              (M.act (A.mul q₂.1 (A.mul (ringPow A g q₂.2) (ringPow A h p.2))) p.1)))))) = M.zero
      rw [M.one_act]
      have hnat1 : (p.2 + q₁.2) + (p.2 + q₂.2) = (p.2 + (q₁.2 + q₂.2)) + p.2 := by omega
      rw [hnat1, ringPow_add A (A.mul g h) (p.2 + (q₁.2 + q₂.2)) p.2, M.mul_act, M.act_add]
      rw [A.right_distrib, M.add_act, M.act_add, ← M.mul_act, ← M.mul_act]
      have h1 : M.act (ringPow A (A.mul g h) p.2)
          (M.act (A.mul (A.mul (ringPow A h q₂.2) q₁.1) (A.mul (ringPow A g (q₁.2 + q₂.2)) (ringPow A h p.2))) p.1) =
          M.act (ringPow A (A.mul g h) (p.2 + q₂.2))
            (M.act (A.mul q₁.1 (A.mul (ringPow A g q₁.2) (ringPow A h p.2))) p.1) := by
        rw [← M.mul_act, ← M.mul_act]; congr 1
        rw [ringPow_mul, ringPow_mul, ringPow_add A g p.2 q₂.2, ringPow_add A h p.2 q₂.2, ringPow_add A g q₁.2 q₂.2]
        simp only [A.mul_assoc]
        congr 1
        rw [← A.mul_assoc (ringPow A g q₁.2) (ringPow A g q₂.2),
            A.mul_comm (ringPow A g q₁.2) (ringPow A g q₂.2),
            A.mul_assoc (ringPow A g q₂.2) (ringPow A g q₁.2),
            ← A.mul_assoc q₁.1 (ringPow A g q₂.2), A.mul_comm q₁.1 (ringPow A g q₂.2),
            A.mul_assoc (ringPow A g q₂.2) q₁.1,
            ← A.mul_assoc (ringPow A h q₂.2) (ringPow A g q₂.2),
            A.mul_comm (ringPow A h q₂.2) (ringPow A g q₂.2),
            A.mul_assoc (ringPow A g q₂.2) (ringPow A h q₂.2),
            ← A.mul_assoc (ringPow A h p.2) (ringPow A g q₂.2),
            A.mul_comm (ringPow A h p.2) (ringPow A g q₂.2),
            A.mul_assoc (ringPow A g q₂.2) (ringPow A h p.2)]
      have h2 : M.act (ringPow A (A.mul g h) p.2)
          (M.act (A.mul (A.mul (ringPow A h q₁.2) q₂.1) (A.mul (ringPow A g (q₁.2 + q₂.2)) (ringPow A h p.2))) p.1) =
          M.act (ringPow A (A.mul g h) (p.2 + q₁.2))
            (M.act (A.mul q₂.1 (A.mul (ringPow A g q₂.2) (ringPow A h p.2))) p.1) := by
        rw [← M.mul_act, ← M.mul_act]; congr 1
        rw [ringPow_mul, ringPow_mul, ringPow_add A g p.2 q₁.2, ringPow_add A h p.2 q₁.2, ringPow_add A g q₁.2 q₂.2]
        simp only [A.mul_assoc]
        congr 1
        rw [← A.mul_assoc q₂.1 (ringPow A g q₁.2), A.mul_comm q₂.1 (ringPow A g q₁.2),
            A.mul_assoc (ringPow A g q₁.2) q₂.1,
            ← A.mul_assoc (ringPow A h q₁.2) (ringPow A g q₁.2),
            A.mul_comm (ringPow A h q₁.2) (ringPow A g q₁.2),
            A.mul_assoc (ringPow A g q₁.2) (ringPow A h q₁.2),
            ← A.mul_assoc (ringPow A h p.2) (ringPow A g q₁.2),
            A.mul_comm (ringPow A h p.2) (ringPow A g q₁.2),
            A.mul_assoc (ringPow A g q₁.2) (ringPow A h p.2)]
      rw [M.mul_act (ringPow A (A.mul g h) p.2), M.mul_act (ringPow A (A.mul g h) p.2),
          h1, h2, ← M.act_add (ringPow A (A.mul g h) (p.2 + (q₁.2 + q₂.2))), ab_sub_self M.toAbGroup])
    (fun a x b => by
      induction x using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q =>
      let r : (LocAlg A h).Carrier := Quot.mk _ (A.mul a q.1, q.2)
      have hact : (LocAlg A h).toMod.act a (Quot.mk (LocModRel A h (selfMod A)) q) = r := by
        change Quot.mk _ (A.mul a q.1, 0 + q.2) = Quot.mk _ (A.mul a q.1, q.2)
        rw [Nat.zero_add]
      have hmid : (stepQ r).toFun (Quot.mk _ p) =
          (stepQ (Quot.mk (LocModRel A h (selfMod A)) q)).toFun ((LocMod A g M).act a (Quot.mk _ p)) := by
        change Quot.mk _ (M.act (A.mul (A.mul a q.1) (A.mul (ringPow A g q.2) (ringPow A h p.2))) p.1, p.2 + q.2) =
          Quot.mk _ (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p.2))) (M.act a p.1), p.2 + q.2)
        rw [← M.mul_act, A.mul_comm (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p.2))) a,
            ← A.mul_assoc a q.1]
      exact hmid.symm.trans (congrArg (fun z => (stepQ z).toFun (Quot.mk (LocModRel A g M) p)) hact).symm)
    (fun a x b => (stepQ b).map_act a x)

def locMulTensorInv {A : CommRing} (g h : A.Carrier) (M : Mod A) :
    ModHom (LocMod A (A.mul g h) M) (ModTensor A (LocMod A g M) (LocAlg A h).toMod) where
  toFun := Quot.lift (fun p => @tensorPure A (LocMod A g M) (LocAlg A h).toMod
      (Quot.mk _ (p.1, p.2)) (Quot.mk _ (A.one, p.2))) (fun p₁ p₂ hp => by
    rcases hp with ⟨t, ht⟩
    rw [ringPow_mul] at ht
    let x₁' : (LocMod A g M).Carrier := Quot.mk _ (p₁.1, p₁.2 + (t + p₂.2))
    let x₂' : (LocMod A g M).Carrier := Quot.mk _ (p₂.1, p₁.2 + (t + p₂.2))
    let u₀ : (LocAlg A h).Carrier := Quot.mk _ (A.one, p₁.2 + (t + p₂.2))
    have h1 : (Quot.mk (LocModRel A g M) (p₁.1, p₁.2) : (LocMod A g M).Carrier) =
        (LocMod A g M).act (ringPow A g (t + p₂.2)) x₁' := by
      change _ = Quot.mk _ (M.act (ringPow A g (t + p₂.2)) p₁.1, p₁.2 + (t + p₂.2))
      exact (locMod_scale g M p₁.1 p₁.2 (t + p₂.2)).symm
    have h2 : (Quot.mk (LocModRel A g M) (p₂.1, p₂.2) : (LocMod A g M).Carrier) =
        (LocMod A g M).act (ringPow A g (t + p₁.2)) x₂' := by
      have hidx : p₁.2 + (t + p₂.2) = p₂.2 + (t + p₁.2) := by omega
      change _ = Quot.mk _ (M.act (ringPow A g (t + p₁.2)) p₂.1, p₁.2 + (t + p₂.2))
      rw [hidx]
      exact (locMod_scale g M p₂.1 p₂.2 (t + p₁.2)).symm
    have k1 : (Quot.mk (LocModRel A h (selfMod A)) (A.one, p₁.2) : (LocAlg A h).Carrier) =
        (LocAlg A h).toMod.act (ringPow A h (t + p₂.2)) u₀ := by
      change Quot.mk _ (A.one, p₁.2) =
        Quot.mk _ (A.mul (ringPow A h (t + p₂.2)) A.one, 0 + (p₁.2 + (t + p₂.2)))
      rw [Nat.zero_add]
      exact (locMod_scale h (selfMod A) A.one p₁.2 (t + p₂.2)).symm
    have k2 : (Quot.mk (LocModRel A h (selfMod A)) (A.one, p₂.2) : (LocAlg A h).Carrier) =
        (LocAlg A h).toMod.act (ringPow A h (t + p₁.2)) u₀ := by
      have hidx : p₁.2 + (t + p₂.2) = p₂.2 + (t + p₁.2) := by omega
      change Quot.mk _ (A.one, p₂.2) =
        Quot.mk _ (A.mul (ringPow A h (t + p₁.2)) A.one, 0 + (p₁.2 + (t + p₂.2)))
      rw [Nat.zero_add, hidx]
      exact (locMod_scale h (selfMod A) A.one p₂.2 (t + p₁.2)).symm
    have hp1 : @tensorPure A (LocMod A g M) (LocAlg A h).toMod
          (Quot.mk _ (p₁.1, p₁.2)) (Quot.mk _ (A.one, p₁.2)) =
        @tensorPure A (LocMod A g M) (LocAlg A h).toMod
          ((LocMod A g M).act (A.mul (ringPow A h (t + p₂.2)) (ringPow A g (t + p₂.2))) x₁') u₀ :=
      (congrArg (fun z => @tensorPure A (LocMod A g M) (LocAlg A h).toMod z (Quot.mk _ (A.one, p₁.2))) h1).trans
        ((congrArg (@tensorPure A (LocMod A g M) (LocAlg A h).toMod ((LocMod A g M).act (ringPow A g (t + p₂.2)) x₁')) k1).trans
          ((tensorPure_act_mid (LocMod A g M) (LocAlg A h).toMod (ringPow A h (t + p₂.2))
              ((LocMod A g M).act (ringPow A g (t + p₂.2)) x₁') u₀).symm.trans
            (congrArg (fun z => @tensorPure A (LocMod A g M) (LocAlg A h).toMod z u₀)
              ((LocMod A g M).mul_act (ringPow A h (t + p₂.2)) (ringPow A g (t + p₂.2)) x₁').symm)))
    have hp2 : @tensorPure A (LocMod A g M) (LocAlg A h).toMod
          (Quot.mk _ (p₂.1, p₂.2)) (Quot.mk _ (A.one, p₂.2)) =
        @tensorPure A (LocMod A g M) (LocAlg A h).toMod
          ((LocMod A g M).act (A.mul (ringPow A h (t + p₁.2)) (ringPow A g (t + p₁.2))) x₂') u₀ :=
      (congrArg (fun z => @tensorPure A (LocMod A g M) (LocAlg A h).toMod z (Quot.mk _ (A.one, p₂.2))) h2).trans
        ((congrArg (@tensorPure A (LocMod A g M) (LocAlg A h).toMod ((LocMod A g M).act (ringPow A g (t + p₁.2)) x₂')) k2).trans
          ((tensorPure_act_mid (LocMod A g M) (LocAlg A h).toMod (ringPow A h (t + p₁.2))
              ((LocMod A g M).act (ringPow A g (t + p₁.2)) x₂') u₀).symm.trans
            (congrArg (fun z => @tensorPure A (LocMod A g M) (LocAlg A h).toMod z u₀)
              ((LocMod A g M).mul_act (ringPow A h (t + p₁.2)) (ringPow A g (t + p₁.2)) x₂').symm)))
    have hd : (LocMod A g M).add
        ((LocMod A g M).act (A.mul (ringPow A h (t + p₂.2)) (ringPow A g (t + p₂.2))) x₁')
        ((LocMod A g M).neg ((LocMod A g M).act (A.mul (ringPow A h (t + p₁.2)) (ringPow A g (t + p₁.2))) x₂')) =
        (LocMod A g M).zero := by
      change (LocMod A g M).add
          (Quot.mk _ (M.act (A.mul (ringPow A h (t + p₂.2)) (ringPow A g (t + p₂.2))) p₁.1, p₁.2 + (t + p₂.2)))
          (Quot.mk _ (M.neg (M.act (A.mul (ringPow A h (t + p₁.2)) (ringPow A g (t + p₁.2))) p₂.1), p₁.2 + (t + p₂.2))) = _
      refine (locMod_add_same g M _ _ (p₁.2 + (t + p₂.2))).trans
        (Quot.sound (locModRel_zero g M _ (p₁.2 + (t + p₂.2)) 0 ?_))
      change M.act A.one (M.add (M.act (A.mul (ringPow A h (t + p₂.2)) (ringPow A g (t + p₂.2))) p₁.1)
          (M.neg (M.act (A.mul (ringPow A h (t + p₁.2)) (ringPow A g (t + p₁.2))) p₂.1))) = M.zero
      rw [M.one_act]
      rw [ringPow_mul, ringPow_mul] at ht
      have hheq : M.add (M.act (A.mul (ringPow A h (t + p₂.2)) (ringPow A g (t + p₂.2))) p₁.1)
          (M.neg (M.act (A.mul (ringPow A h (t + p₁.2)) (ringPow A g (t + p₁.2))) p₂.1)) =
          M.act (A.mul (ringPow A g t) (ringPow A h t))
            (M.add (M.act (A.mul (ringPow A g p₂.2) (ringPow A h p₂.2)) p₁.1)
              (M.neg (M.act (A.mul (ringPow A g p₁.2) (ringPow A h p₁.2)) p₂.1))) := by
        rw [M.act_add, mod_act_neg, ← M.mul_act, ← M.mul_act, ringPow_add, ringPow_add, ringPow_add, ringPow_add]
        congr 1
        · congr 1
          rw [A.mul_assoc, A.mul_comm (ringPow A h p₂.2), A.mul_assoc,
              ← A.mul_assoc, A.mul_comm (ringPow A h t) (ringPow A g t)]
        · congr 1; congr 1
          rw [A.mul_assoc, A.mul_comm (ringPow A h p₁.2), A.mul_assoc,
              ← A.mul_assoc, A.mul_comm (ringPow A h t) (ringPow A g t)]
      rw [hheq, ht]
    have hdiff : (TensorAb A (LocMod A g M) (LocAlg A h).toMod).add
        (@tensorPure A (LocMod A g M) (LocAlg A h).toMod
          ((LocMod A g M).act (A.mul (ringPow A h (t + p₂.2)) (ringPow A g (t + p₂.2))) x₁') u₀)
        ((TensorAb A (LocMod A g M) (LocAlg A h).toMod).neg
          (@tensorPure A (LocMod A g M) (LocAlg A h).toMod
            ((LocMod A g M).act (A.mul (ringPow A h (t + p₁.2)) (ringPow A g (t + p₁.2))) x₂') u₀)) =
        (TensorAb A (LocMod A g M) (LocAlg A h).toMod).zero :=
      (congrArg ((TensorAb A (LocMod A g M) (LocAlg A h).toMod).add _)
          (tensorPure_neg_left (LocMod A g M) (LocAlg A h).toMod _ u₀).symm).trans
        ((tensorPure_add_left (LocMod A g M) (LocAlg A h).toMod _ _ u₀).symm.trans
          ((congrArg (fun z => @tensorPure A (LocMod A g M) (LocAlg A h).toMod z u₀) hd).trans
            (tensorPure_zero_left (LocMod A g M) (LocAlg A h).toMod u₀)))
    let t1 := @tensorPure A (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ (p₁.1, p₁.2)) (Quot.mk _ (A.one, p₁.2))
    let t2 := @tensorPure A (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ (p₂.1, p₂.2)) (Quot.mk _ (A.one, p₂.2))
    let s1 := @tensorPure A (LocMod A g M) (LocAlg A h).toMod
      ((LocMod A g M).act (A.mul (ringPow A h (t + p₂.2)) (ringPow A g (t + p₂.2))) x₁') u₀
    let s2 := @tensorPure A (LocMod A g M) (LocAlg A h).toMod
      ((LocMod A g M).act (A.mul (ringPow A h (t + p₁.2)) (ringPow A g (t + p₁.2))) x₂') u₀
    have hstep1 : (TensorAb A (LocMod A g M) (LocAlg A h).toMod).add t1
        ((TensorAb A (LocMod A g M) (LocAlg A h).toMod).neg t2) =
        (TensorAb A (LocMod A g M) (LocAlg A h).toMod).add s1
          ((TensorAb A (LocMod A g M) (LocAlg A h).toMod).neg t2) :=
      congrArg (fun u => (TensorAb A (LocMod A g M) (LocAlg A h).toMod).add u
        ((TensorAb A (LocMod A g M) (LocAlg A h).toMod).neg t2)) hp1
    have hstep2 : (TensorAb A (LocMod A g M) (LocAlg A h).toMod).add s1
        ((TensorAb A (LocMod A g M) (LocAlg A h).toMod).neg t2) =
        (TensorAb A (LocMod A g M) (LocAlg A h).toMod).add s1
          ((TensorAb A (LocMod A g M) (LocAlg A h).toMod).neg s2) :=
      congrArg (fun v => (TensorAb A (LocMod A g M) (LocAlg A h).toMod).add s1
        ((TensorAb A (LocMod A g M) (LocAlg A h).toMod).neg v)) hp2
    apply ab_eq_of_sub_eq_zero (TensorAb A (LocMod A g M) (LocAlg A h).toMod)
    exact (hstep1.trans hstep2).trans hdiff)
  map_zero := by
    change @tensorPure A (LocMod A g M) (LocAlg A h).toMod (LocMod A g M).zero (Quot.mk _ (A.one, 0)) = _
    exact tensorPure_zero_left (LocMod A g M) (LocAlg A h).toMod _
  map_add := fun x y => by
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    change @tensorPure A (LocMod A g M) (LocAlg A h).toMod
        (Quot.mk _ (M.add (M.act (ringPow A (A.mul g h) q.2) p.1) (M.act (ringPow A (A.mul g h) p.2) q.1), p.2 + q.2))
        (Quot.mk _ (A.one, p.2 + q.2)) =
      (TensorAb A (LocMod A g M) (LocAlg A h).toMod).add
        (@tensorPure A (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ (p.1, p.2)) (Quot.mk _ (A.one, p.2)))
        (@tensorPure A (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ (q.1, q.2)) (Quot.mk _ (A.one, q.2)))
    let lhs1 : (LocMod A g M).Carrier := Quot.mk _ (M.act (ringPow A (A.mul g h) q.2) p.1, p.2 + q.2)
    let lhs2 : (LocMod A g M).Carrier := Quot.mk _ (M.act (ringPow A (A.mul g h) p.2) q.1, p.2 + q.2)
    have hsplit : (Quot.mk (LocModRel A g M)
          (M.add (M.act (ringPow A (A.mul g h) q.2) p.1) (M.act (ringPow A (A.mul g h) p.2) q.1), p.2 + q.2) :
          (LocMod A g M).Carrier) =
        (LocMod A g M).add lhs1 lhs2 :=
      (locMod_add_same g M _ _ (p.2 + q.2)).symm
    have h1 : lhs1 = (LocMod A g M).act (ringPow A h q.2) (Quot.mk _ (p.1, p.2)) := by
      change Quot.mk _ (M.act (ringPow A (A.mul g h) q.2) p.1, p.2 + q.2) = _
      rw [ringPow_mul]
      have hsc := (locMod_scale g M (M.act (ringPow A h q.2) p.1) p.2 q.2).symm
      change Quot.mk _ (M.act (ringPow A h q.2) p.1, p.2) =
        Quot.mk _ (M.act (ringPow A g q.2) (M.act (ringPow A h q.2) p.1), p.2 + q.2) at hsc
      rw [← M.mul_act] at hsc
      exact hsc.symm
    have hq1 : (LocAlg A h).toMod.act (ringPow A h q.2) (Quot.mk _ (A.one, p.2 + q.2)) =
        Quot.mk _ (A.one, p.2) := by
      change Quot.mk _ (A.mul (ringPow A h q.2) A.one, 0 + (p.2 + q.2)) = Quot.mk _ (A.one, p.2)
      rw [Nat.zero_add]
      exact locMod_scale h (selfMod A) A.one p.2 q.2
    have hterm1 : @tensorPure A (LocMod A g M) (LocAlg A h).toMod lhs1 (Quot.mk _ (A.one, p.2 + q.2)) =
        @tensorPure A (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ (p.1, p.2)) (Quot.mk _ (A.one, p.2)) :=
      (congrArg (fun z => @tensorPure A (LocMod A g M) (LocAlg A h).toMod z (Quot.mk _ (A.one, p.2 + q.2))) h1).trans
        ((tensorPure_act_mid (LocMod A g M) (LocAlg A h).toMod (ringPow A h q.2) _ _).trans
          (congrArg (@tensorPure A (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ (p.1, p.2))) hq1))
    have h2 : lhs2 = (LocMod A g M).act (ringPow A h p.2) (Quot.mk _ (q.1, q.2)) := by
      change Quot.mk _ (M.act (ringPow A (A.mul g h) p.2) q.1, p.2 + q.2) = _
      rw [ringPow_mul]
      have hsc := (locMod_scale g M (M.act (ringPow A h p.2) q.1) q.2 p.2).symm
      change Quot.mk _ (M.act (ringPow A h p.2) q.1, q.2) =
        Quot.mk _ (M.act (ringPow A g p.2) (M.act (ringPow A h p.2) q.1), q.2 + p.2) at hsc
      rw [← M.mul_act, Nat.add_comm q.2 p.2] at hsc
      exact hsc.symm
    have hq2 : (LocAlg A h).toMod.act (ringPow A h p.2) (Quot.mk _ (A.one, p.2 + q.2)) =
        Quot.mk _ (A.one, q.2) := by
      change Quot.mk _ (A.mul (ringPow A h p.2) A.one, 0 + (p.2 + q.2)) = Quot.mk _ (A.one, q.2)
      rw [Nat.zero_add, Nat.add_comm p.2 q.2]
      exact locMod_scale h (selfMod A) A.one q.2 p.2
    have hterm2 : @tensorPure A (LocMod A g M) (LocAlg A h).toMod lhs2 (Quot.mk _ (A.one, p.2 + q.2)) =
        @tensorPure A (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ (q.1, q.2)) (Quot.mk _ (A.one, q.2)) :=
      (congrArg (fun z => @tensorPure A (LocMod A g M) (LocAlg A h).toMod z (Quot.mk _ (A.one, p.2 + q.2))) h2).trans
        ((tensorPure_act_mid (LocMod A g M) (LocAlg A h).toMod (ringPow A h p.2) _ _).trans
          (congrArg (@tensorPure A (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ (q.1, q.2))) hq2))
    exact (congrArg (fun z => @tensorPure A (LocMod A g M) (LocAlg A h).toMod z
        (Quot.mk _ (A.one, p.2 + q.2))) hsplit).trans
      ((tensorPure_add_left (LocMod A g M) (LocAlg A h).toMod lhs1 lhs2 (Quot.mk _ (A.one, p.2 + q.2))).trans
        ((congrArg (fun u => (TensorAb A (LocMod A g M) (LocAlg A h).toMod).add u
            (@tensorPure A (LocMod A g M) (LocAlg A h).toMod lhs2 (Quot.mk _ (A.one, p.2 + q.2)))) hterm1).trans
          (congrArg ((TensorAb A (LocMod A g M) (LocAlg A h).toMod).add _) hterm2)))
  map_neg := fun x => by
    induction x using Quot.ind with | _ p =>
    exact tensorPure_neg_left (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ (p.1, p.2)) (Quot.mk _ (A.one, p.2))
  map_act := fun a x => by
    induction x using Quot.ind with | _ p => rfl

lemma locMulTensor_iso {A : CommRing} (g h : A.Carrier) (M : Mod A) :
    (∀ x, (locMulTensorInv g h M).toFun ((locMulTensor g h M).toFun x) = x) ∧
    (∀ y, (locMulTensor g h M).toFun ((locMulTensorInv g h M).toFun y) = y) := by
  constructor
  · have hcomp : modHomComp (locMulTensorInv g h M) (locMulTensor g h M) =
        ModHom.id (ModTensor A (LocMod A g M) (LocAlg A h).toMod) := by
      apply modHom_tensor_ext; intro x b
      induction x using Quot.ind with | _ p =>
      induction b using Quot.ind with | _ q =>
      change @tensorPure A (LocMod A g M) (LocAlg A h).toMod
          (Quot.mk _ (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p.2))) p.1, p.2 + q.2))
          (Quot.mk _ (A.one, p.2 + q.2)) =
        @tensorPure A (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ p) (Quot.mk _ q)
      have hact : (Quot.mk (LocModRel A g M)
            (M.act (A.mul q.1 (A.mul (ringPow A g q.2) (ringPow A h p.2))) p.1, p.2 + q.2) :
            (LocMod A g M).Carrier) =
          (LocMod A g M).act (A.mul q.1 (ringPow A h p.2)) (Quot.mk _ p) := by
        have hsc := (locMod_scale g M (M.act (A.mul q.1 (ringPow A h p.2)) p.1) p.2 q.2).symm
        change Quot.mk _ (M.act (A.mul q.1 (ringPow A h p.2)) p.1, p.2) =
          Quot.mk _ (M.act (ringPow A g q.2) (M.act (A.mul q.1 (ringPow A h p.2)) p.1), p.2 + q.2) at hsc
        rw [← M.mul_act, A.mul_comm (ringPow A g q.2), A.mul_assoc,
            A.mul_comm (ringPow A h p.2) (ringPow A g q.2)] at hsc
        exact hsc.symm
      have hq : (LocAlg A h).toMod.act (A.mul q.1 (ringPow A h p.2))
            (Quot.mk _ (A.one, p.2 + q.2)) = Quot.mk _ q := by
        change Quot.mk _ (A.mul (A.mul q.1 (ringPow A h p.2)) A.one, 0 + (p.2 + q.2)) = Quot.mk _ q
        rw [Nat.zero_add, A.mul_one, A.mul_comm q.1 (ringPow A h p.2), Nat.add_comm p.2 q.2]
        have hsc := locMod_scale h (selfMod A) q.1 q.2 p.2
        change Quot.mk _ (A.mul (ringPow A h p.2) q.1, q.2 + p.2) = Quot.mk _ q at hsc
        exact hsc
      exact (congrArg (fun z => @tensorPure A (LocMod A g M) (LocAlg A h).toMod z
          (Quot.mk _ (A.one, p.2 + q.2))) hact).trans
        ((tensorPure_act_mid (LocMod A g M) (LocAlg A h).toMod (A.mul q.1 (ringPow A h p.2))
            (Quot.mk _ p) (Quot.mk _ (A.one, p.2 + q.2))).trans
          (congrArg (@tensorPure A (LocMod A g M) (LocAlg A h).toMod (Quot.mk _ p)) hq))
    intro x; exact congrArg (fun f => f.toFun x) hcomp
  · intro y
    induction y using Quot.ind with | _ r =>
    change Quot.mk _ (M.act (A.mul A.one (A.mul (ringPow A g r.2) (ringPow A h r.2))) r.1, r.2 + r.2) =
      Quot.mk _ r
    rw [A.one_mul, ← ringPow_mul]
    exact locMod_scale (A.mul g h) M r.1 r.2 r.2

def finSnoc {k n : Nat} (τ : Fin n → Fin k) (i : Fin k) : Fin (n + 1) → Fin k :=
  fun j => if h : j.val < n then τ ⟨j.val, h⟩ else i

lemma finSnoc_castSucc {k n : Nat} (τ : Fin n → Fin k) (i : Fin k) (j : Fin n) :
    finSnoc τ i j.castSucc = τ j :=
  have hlt : (j.castSucc : Nat) < n := j.isLt
  (dif_pos hlt).trans (congrArg τ (Fin.ext rfl))

lemma finSnoc_last {k n : Nat} (τ : Fin n → Fin k) (i : Fin k) :
    finSnoc τ i (Fin.last n) = i := by
  dsimp only [finSnoc]
  have hnot : ¬ ((Fin.last n).val < n) := by change ¬ (n < n); omega
  rw [dif_neg hnot]

lemma finSnoc_eta {k n : Nat} (σ : Fin (n + 1) → Fin k) :
    finSnoc (fun j => σ j.castSucc) (σ (Fin.last n)) = σ := by
  funext j
  dsimp only [finSnoc]
  by_cases h : j.val < n
  · rw [dif_pos h]; rfl
  · rw [dif_neg h]
    have hlast : j = Fin.last n := Fin.ext (by have := j.isLt; change j.val = n; omega)
    rw [hlast]

def tupleFinSum (G : AbGroup) (k : Nat) : ∀ n : Nat, ((Fin n → Fin k) → G.Carrier) → G.Carrier
  | 0, F => F (fun j => Fin.elim0 j)
  | n + 1, F => abFinSum G k (fun i => tupleFinSum G k n (fun τ => F (finSnoc τ i)))

lemma tupleFinSum_eq_zero (G : AbGroup) (k : Nat) :
    ∀ (n : Nat) (F : (Fin n → Fin k) → G.Carrier), (∀ σ, F σ = G.zero) → tupleFinSum G k n F = G.zero
  | 0, _, h => h _
  | n + 1, _, h => abFinSum_eq_zero G k _ (fun _ => tupleFinSum_eq_zero G k n _ (fun _ => h _))

lemma tupleFinSum_add (G : AbGroup) (k : Nat) :
    ∀ (n : Nat) (F₁ F₂ : (Fin n → Fin k) → G.Carrier),
      tupleFinSum G k n (fun σ => G.add (F₁ σ) (F₂ σ)) =
        G.add (tupleFinSum G k n F₁) (tupleFinSum G k n F₂)
  | 0, _, _ => rfl
  | n + 1, F₁, F₂ => by
    change abFinSum G k (fun i => tupleFinSum G k n (fun τ => G.add (F₁ (finSnoc τ i)) (F₂ (finSnoc τ i)))) =
      G.add (abFinSum G k (fun i => tupleFinSum G k n (fun τ => F₁ (finSnoc τ i))))
        (abFinSum G k (fun i => tupleFinSum G k n (fun τ => F₂ (finSnoc τ i))))
    rw [← abFinSum_add]
    apply abFinSum_congr; intro i
    exact tupleFinSum_add G k n _ _

lemma tupleFinSum_neg (G : AbGroup) (k : Nat) :
    ∀ (n : Nat) (F : (Fin n → Fin k) → G.Carrier),
      tupleFinSum G k n (fun σ => G.neg (F σ)) = G.neg (tupleFinSum G k n F)
  | 0, _ => rfl
  | n + 1, F => by
    change abFinSum G k (fun i => tupleFinSum G k n (fun τ => G.neg (F (finSnoc τ i)))) =
      G.neg (abFinSum G k (fun i => tupleFinSum G k n (fun τ => F (finSnoc τ i))))
    rw [← abFinSum_neg]
    apply abFinSum_congr; intro i
    exact tupleFinSum_neg G k n _

lemma tupleFinSum_act {A : CommRing} (M : Mod A) (k : Nat) (a : A.Carrier) :
    ∀ (n : Nat) (F : (Fin n → Fin k) → M.Carrier),
      M.act a (tupleFinSum M.toAbGroup k n F) =
        tupleFinSum M.toAbGroup k n (fun σ => M.act a (F σ))
  | 0, _ => rfl
  | n + 1, F => by
    change M.act a (abFinSum M.toAbGroup k (fun i => tupleFinSum M.toAbGroup k n (fun τ => F (finSnoc τ i)))) =
      abFinSum M.toAbGroup k (fun i => tupleFinSum M.toAbGroup k n (fun τ => M.act a (F (finSnoc τ i))))
    rw [abFinSum_act]
    apply abFinSum_congr; intro i
    exact tupleFinSum_act M k a n _

lemma tupleFinSum_modHom {A : CommRing} {M N : Mod A} (f : ModHom M N) (k : Nat) :
    ∀ (n : Nat) (F : (Fin n → Fin k) → M.Carrier),
      f.toFun (tupleFinSum M.toAbGroup k n F) =
        tupleFinSum N.toAbGroup k n (fun σ => f.toFun (F σ))
  | 0, _ => rfl
  | n + 1, F => by
    change f.toFun (abFinSum M.toAbGroup k (fun i => tupleFinSum M.toAbGroup k n (fun τ => F (finSnoc τ i)))) =
      abFinSum N.toAbGroup k (fun i => tupleFinSum N.toAbGroup k n (fun τ => f.toFun (F (finSnoc τ i))))
    rw [abFinSum_modHom]
    apply abFinSum_congr; intro i
    exact tupleFinSum_modHom f k n _

lemma tupleFinSum_single (G : AbGroup) (k : Nat) :
    ∀ (n : Nat) (σ₀ : Fin n → Fin k) (F : (Fin n → Fin k) → G.Carrier),
      (∀ σ, σ ≠ σ₀ → F σ = G.zero) → tupleFinSum G k n F = F σ₀
  | 0, σ₀, F, _ => by
    have h : (fun j : Fin 0 => Fin.elim0 j) = σ₀ := funext (fun j => Fin.elim0 j)
    rw [← h]; rfl
  | n + 1, σ₀, F, h => by
    change abFinSum G k (fun i => tupleFinSum G k n (fun τ => F (finSnoc τ i))) = F σ₀
    let i₀ := σ₀ (Fin.last n)
    let τ₀ := fun j : Fin n => σ₀ j.castSucc
    have hsum : abFinSum G k (fun i => tupleFinSum G k n (fun τ => F (finSnoc τ i))) =
        tupleFinSum G k n (fun τ => F (finSnoc τ i₀)) := by
      apply abFinSum_single G k i₀
      intro i hi
      apply tupleFinSum_eq_zero; intro τ
      apply h
      intro heq
      apply hi
      calc
        i = finSnoc τ i (Fin.last n) := (finSnoc_last τ i).symm
        _ = σ₀ (Fin.last n) := congrFun heq (Fin.last n)
    rw [hsum]
    have hrec := tupleFinSum_single G k n τ₀ (fun τ => F (finSnoc τ i₀)) (fun τ hτ => by
      apply h
      intro heq
      apply hτ
      funext j
      calc
        τ j = finSnoc τ i₀ j.castSucc := (finSnoc_castSucc τ i₀ j).symm
        _ = σ₀ j.castSucc := congrFun heq j.castSucc)
    rw [hrec, finSnoc_eta σ₀]

def finFunDecEq (k : Nat) : ∀ n : Nat, (τ σ : Fin n → Fin k) → Decidable (τ = σ)
  | 0, _, _ => isTrue (funext (fun j => Fin.elim0 j))
  | n + 1, τ, σ =>
    match decEq (τ (Fin.last n)) (σ (Fin.last n)),
          finFunDecEq k n (fun j => τ j.castSucc) (fun j => σ j.castSucc) with
    | isTrue hlast, isTrue hinit => isTrue (by
        funext j
        by_cases hj : j.val < n
        · have hj' : j = (⟨j.val, hj⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hj']; exact congrFun hinit ⟨j.val, hj⟩
        · have hj' : j = Fin.last n := Fin.ext (by have := j.isLt; change j.val = n; omega)
          rw [hj']; exact hlast)
    | isFalse hlast, _ => isFalse (fun h => hlast (congrFun h (Fin.last n)))
    | _, isFalse hinit => isFalse (fun h => hinit (funext fun j => congrFun h j.castSucc))

def cechInj {A : CommRing} {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) (n : Nat)
    (τ : Fin (n + 1) → Fin k) :
    ModHom (LocMod A (tupleProd A f (n + 1) τ) M) (cechObj A f M (n + 1)) where
  toFun := fun x σ => @dite _ (τ = σ) (finFunDecEq k (n + 1) τ σ)
    (fun h => h ▸ x) (fun _ => (LocMod A (tupleProd A f (n + 1) σ) M).zero)
  map_zero := funext fun σ => by
    dsimp only []
    cases finFunDecEq k (n + 1) τ σ with
    | isTrue h => subst h; rfl
    | isFalse _ => rfl
  map_add := fun x y => funext fun σ => by
    dsimp only []
    cases finFunDecEq k (n + 1) τ σ with
    | isTrue h => subst h; rfl
    | isFalse _ => exact ((LocMod A (tupleProd A f (n + 1) σ) M).zero_add _).symm
  map_neg := fun x => funext fun σ => by
    dsimp only []
    cases finFunDecEq k (n + 1) τ σ with
    | isTrue h => subst h; rfl
    | isFalse _ => exact (ab_neg_zero (LocMod A (tupleProd A f (n + 1) σ) M).toAbGroup).symm
  map_act := fun a x => funext fun σ => by
    dsimp only []
    cases finFunDecEq k (n + 1) τ σ with
    | isTrue h => subst h; rfl
    | isFalse _ => exact (mod_act_zero (LocMod A (tupleProd A f (n + 1) σ) M) a).symm

lemma cechInj_apply_self {A : CommRing} {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) (n : Nat)
    (τ : Fin (n + 1) → Fin k) (x : (LocMod A (tupleProd A f (n + 1) τ) M).Carrier) :
    (cechInj f M n τ).toFun x τ = x := by
  change @dite _ (τ = τ) (finFunDecEq k (n + 1) τ τ) _ _ = x
  rw [dif_pos rfl]

lemma cechInj_apply_ne {A : CommRing} {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) (n : Nat)
    {τ σ : Fin (n + 1) → Fin k} (h : τ ≠ σ) (x : (LocMod A (tupleProd A f (n + 1) τ) M).Carrier) :
    (cechInj f M n τ).toFun x σ = (LocMod A (tupleProd A f (n + 1) σ) M).zero := by
  change @dite _ (τ = σ) (finFunDecEq k (n + 1) τ σ) _ _ = _
  rw [dif_neg h]

def prodLocInj {A : CommRing} {k : Nat} (f : Fin k → A.Carrier) (i : Fin k) :
    ModHom (LocAlg A (f i)).toMod (ProdLocAlg A f).toMod where
  toFun := (prodModInj (fun j => (LocAlg A (f j)).toMod) i).toFun
  map_zero := (prodModInj (fun j => (LocAlg A (f j)).toMod) i).map_zero
  map_add := (prodModInj (fun j => (LocAlg A (f j)).toMod) i).map_add
  map_neg := (prodModInj (fun j => (LocAlg A (f j)).toMod) i).map_neg
  map_act := (prodModInj (fun j => (LocAlg A (f j)).toMod) i).map_act

lemma prodLocInj_apply_self {A : CommRing} {k : Nat} (f : Fin k → A.Carrier) (i : Fin k)
    (x : (LocAlg A (f i)).Carrier) :
    (prodLocInj f i).toFun x i = x := by
  dsimp only [prodLocInj, prodModInj]; rw [dif_pos rfl]

lemma prodLocInj_apply_ne {A : CommRing} {k : Nat} (f : Fin k → A.Carrier) {i j : Fin k}
    (h : i ≠ j) (x : (LocAlg A (f i)).Carrier) :
    (prodLocInj f i).toFun x j = (LocAlg A (f j)).zero := by
  dsimp only [prodLocInj, prodModInj]; rw [dif_neg h]

lemma prodLoc_sum_inj {A : CommRing} {k : Nat} (f : Fin k → A.Carrier)
    (b : (ProdLocAlg A f).toMod.Carrier) :
    abFinSum (ProdLocAlg A f).toMod.toAbGroup k (fun i => (prodLocInj f i).toFun (b i)) = b :=
  prodMod_sum_inj (fun j => (LocAlg A (f j)).toMod) b

def cechStepIso (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, ModHom (ModTensor A (cechObj A f M n) (ProdLocAlg A f).toMod) (cechObj A f M (n + 1))
  | 0 =>
    tensorLiftMod M (ProdLocAlg A f).toMod (cechObj A f M 1)
      (fun m b σ => (locModCast M (A.one_mul (f (σ (Fin.last 0)))).symm).toFun
        ((tensorToLoc (f (σ (Fin.last 0))) M).toFun
          (@tensorPure A M (LocAlg A (f (σ (Fin.last 0)))).toMod m (b (σ (Fin.last 0))))))
      (fun m₁ m₂ b => funext fun σ =>
        let b' : (ProdLocAlg A f).Carrier := b
        let i := σ (Fin.last 0)
        (congrArg (locModCast M (A.one_mul (f i)).symm).toFun
          ((congrArg (tensorToLoc (f i) M).toFun
            (tensorPure_add_left M (LocAlg A (f i)).toMod m₁ m₂ (b' i))).trans
            ((tensorToLoc (f i) M).map_add _ _))).trans
          ((locModCast M (A.one_mul (f i)).symm).map_add _ _))
      (fun m b₁ b₂ => funext fun σ =>
        let b₁' : (ProdLocAlg A f).Carrier := b₁
        let b₂' : (ProdLocAlg A f).Carrier := b₂
        let i := σ (Fin.last 0)
        (congrArg (locModCast M (A.one_mul (f i)).symm).toFun
          ((congrArg (tensorToLoc (f i) M).toFun
            (tensorPure_add_right M (LocAlg A (f i)).toMod m (b₁' i) (b₂' i))).trans
            ((tensorToLoc (f i) M).map_add _ _))).trans
          ((locModCast M (A.one_mul (f i)).symm).map_add _ _))
      (fun a m b => funext fun σ => by
        rw [tensorPure_act_mid]; rfl)
      (fun a m b => funext fun σ =>
        let b' : (ProdLocAlg A f).Carrier := b
        let i := σ (Fin.last 0)
        (congrArg (locModCast M (A.one_mul (f i)).symm).toFun
          ((tensorToLoc (f i) M).map_act a
            (@tensorPure A M (LocAlg A (f i)).toMod m (b' i)))).trans
          ((locModCast M (A.one_mul (f i)).symm).map_act a _))
  | n + 1 =>
    tensorLiftMod (cechObj A f M (n + 1)) (ProdLocAlg A f).toMod (cechObj A f M (n + 2))
      (fun x b σ => (locMulTensor (tupleProd A f (n + 1) (fun j => σ j.castSucc))
          (f (σ (Fin.last (n + 1)))) M).toFun
        (@tensorPure A (LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M)
          (LocAlg A (f (σ (Fin.last (n + 1))))).toMod
          (x (fun j => σ j.castSucc)) (b (σ (Fin.last (n + 1))))))
      (fun x₁ x₂ b => funext fun σ =>
        let b' : (ProdLocAlg A f).Carrier := b
        (congrArg (locMulTensor (tupleProd A f (n + 1) (fun j => σ j.castSucc))
            (f (σ (Fin.last (n + 1)))) M).toFun
          (tensorPure_add_left (LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M)
            (LocAlg A (f (σ (Fin.last (n + 1))))).toMod
            (x₁ (fun j => σ j.castSucc)) (x₂ (fun j => σ j.castSucc))
            (b' (σ (Fin.last (n + 1)))))).trans
          ((locMulTensor (tupleProd A f (n + 1) (fun j => σ j.castSucc))
            (f (σ (Fin.last (n + 1)))) M).map_add _ _))
      (fun x b₁ b₂ => funext fun σ =>
        let b₁' : (ProdLocAlg A f).Carrier := b₁
        let b₂' : (ProdLocAlg A f).Carrier := b₂
        (congrArg (locMulTensor (tupleProd A f (n + 1) (fun j => σ j.castSucc))
            (f (σ (Fin.last (n + 1)))) M).toFun
          (tensorPure_add_right (LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M)
            (LocAlg A (f (σ (Fin.last (n + 1))))).toMod
            (x (fun j => σ j.castSucc))
            (b₁' (σ (Fin.last (n + 1)))) (b₂' (σ (Fin.last (n + 1)))))).trans
          ((locMulTensor (tupleProd A f (n + 1) (fun j => σ j.castSucc))
            (f (σ (Fin.last (n + 1)))) M).map_add _ _))
      (fun a x b => funext fun σ => by
        rw [tensorPure_act_mid]; rfl)
      (fun a x b => funext fun σ =>
        (locMulTensor (tupleProd A f (n + 1) (fun j => σ j.castSucc))
            (f (σ (Fin.last (n + 1)))) M).map_act a
          (@tensorPure A (LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M)
            (LocAlg A (f (σ (Fin.last (n + 1))))).toMod
            (x (fun j => σ j.castSucc)) (b (σ (Fin.last (n + 1))))))

def cechStepInv (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, ModHom (cechObj A f M (n + 1)) (ModTensor A (cechObj A f M n) (ProdLocAlg A f).toMod)
  | 0 =>
    { toFun := fun y =>
        abFinSum (ModTensor A M (ProdLocAlg A f).toMod).toAbGroup k
          (fun i => (modTensorMap (ModHom.id M) (prodLocInj f i)).toFun
            ((locToTensor (f i) M).toFun ((locModCast M (A.one_mul (f i))).toFun (y (fun _ => i)))))
      map_zero := by
        apply abFinSum_eq_zero; intro i
        exact (congrArg (modTensorMap (ModHom.id M) (prodLocInj f i)).toFun
          ((congrArg (locToTensor (f i) M).toFun ((locModCast M (A.one_mul (f i))).map_zero)).trans
            (locToTensor (f i) M).map_zero)).trans (modTensorMap (ModHom.id M) (prodLocInj f i)).map_zero
      map_add := fun y₁ y₂ => by
        rw [← abFinSum_add]
        apply abFinSum_congr; intro i
        exact (congrArg (modTensorMap (ModHom.id M) (prodLocInj f i)).toFun
          ((congrArg (locToTensor (f i) M).toFun ((locModCast M (A.one_mul (f i))).map_add (y₁ (fun _ => i)) (y₂ (fun _ => i)))).trans
            ((locToTensor (f i) M).map_add _ _))).trans ((modTensorMap (ModHom.id M) (prodLocInj f i)).map_add _ _)
      map_neg := fun y => by
        rw [← abFinSum_neg]
        apply abFinSum_congr; intro i
        exact (congrArg (modTensorMap (ModHom.id M) (prodLocInj f i)).toFun
          ((congrArg (locToTensor (f i) M).toFun ((locModCast M (A.one_mul (f i))).map_neg (y (fun _ => i)))).trans
            ((locToTensor (f i) M).map_neg _))).trans ((modTensorMap (ModHom.id M) (prodLocInj f i)).map_neg _)
      map_act := fun a y => by
        rw [abFinSum_act]
        apply abFinSum_congr; intro i
        exact (congrArg (modTensorMap (ModHom.id M) (prodLocInj f i)).toFun
          ((congrArg (locToTensor (f i) M).toFun ((locModCast M (A.one_mul (f i))).map_act a (y (fun _ => i)))).trans
            ((locToTensor (f i) M).map_act a _))).trans ((modTensorMap (ModHom.id M) (prodLocInj f i)).map_act a _) }
  | n + 1 =>
    { toFun := fun y =>
        tupleFinSum (ModTensor A (cechObj A f M (n + 1)) (ProdLocAlg A f).toMod).toAbGroup k (n + 2)
          (fun σ => (modTensorMap (cechInj f M n (fun j => σ j.castSucc))
              (prodLocInj f (σ (Fin.last (n + 1))))).toFun
            ((locMulTensorInv (tupleProd A f (n + 1) (fun j => σ j.castSucc))
                (f (σ (Fin.last (n + 1)))) M).toFun (y σ)))
      map_zero := by
        apply tupleFinSum_eq_zero; intro σ
        exact (congrArg (modTensorMap (cechInj f M n (fun j => σ j.castSucc))
            (prodLocInj f (σ (Fin.last (n + 1))))).toFun
          ((locMulTensorInv (tupleProd A f (n + 1) (fun j => σ j.castSucc))
            (f (σ (Fin.last (n + 1)))) M).map_zero)).trans
          ((modTensorMap (cechInj f M n (fun j => σ j.castSucc))
            (prodLocInj f (σ (Fin.last (n + 1))))).map_zero)
      map_add := fun y₁ y₂ => by
        rw [← tupleFinSum_add]
        apply congrArg (tupleFinSum _ k (n + 2))
        funext σ
        exact (congrArg (modTensorMap (cechInj f M n (fun j => σ j.castSucc))
            (prodLocInj f (σ (Fin.last (n + 1))))).toFun
          ((locMulTensorInv (tupleProd A f (n + 1) (fun j => σ j.castSucc))
            (f (σ (Fin.last (n + 1)))) M).map_add (y₁ σ) (y₂ σ))).trans
          ((modTensorMap (cechInj f M n (fun j => σ j.castSucc))
            (prodLocInj f (σ (Fin.last (n + 1))))).map_add _ _)
      map_neg := fun y => by
        rw [← tupleFinSum_neg]
        apply congrArg (tupleFinSum _ k (n + 2))
        funext σ
        exact (congrArg (modTensorMap (cechInj f M n (fun j => σ j.castSucc))
            (prodLocInj f (σ (Fin.last (n + 1))))).toFun
          ((locMulTensorInv (tupleProd A f (n + 1) (fun j => σ j.castSucc))
            (f (σ (Fin.last (n + 1)))) M).map_neg (y σ))).trans
          ((modTensorMap (cechInj f M n (fun j => σ j.castSucc))
            (prodLocInj f (σ (Fin.last (n + 1))))).map_neg _)
      map_act := fun a y => by
        rw [tupleFinSum_act]
        apply congrArg (tupleFinSum _ k (n + 2))
        funext σ
        exact (congrArg (modTensorMap (cechInj f M n (fun j => σ j.castSucc))
            (prodLocInj f (σ (Fin.last (n + 1))))).toFun
          ((locMulTensorInv (tupleProd A f (n + 1) (fun j => σ j.castSucc))
            (f (σ (Fin.last (n + 1)))) M).map_act a (y σ))).trans
          ((modTensorMap (cechInj f M n (fun j => σ j.castSucc))
            (prodLocInj f (σ (Fin.last (n + 1))))).map_act a _) }

lemma cechStep_iso (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) (n : Nat) :
    IsModIso (cechStepIso A f M n) := by
  refine ⟨cechStepInv A f M n, ?_, ?_⟩
  · cases n with
    | zero =>
      have hcomp : modHomComp (cechStepInv A f M 0) (cechStepIso A f M 0) =
          ModHom.id (ModTensor A M (ProdLocAlg A f).toMod) := by
        apply modHom_tensor_ext; intro m b
        let b' : (ProdLocAlg A f).Carrier := b
        change abFinSum (TensorAb A M (ProdLocAlg A f).toMod) k (fun i =>
            (modTensorMap (ModHom.id M) (prodLocInj f i)).toFun
              ((locToTensor (f i) M).toFun
                ((locModCast M (A.one_mul (f i))).toFun
                  ((locModCast M (A.one_mul (f i)).symm).toFun
                    ((tensorToLoc (f i) M).toFun
                      (@tensorPure A M (LocAlg A (f i)).toMod m (b' i))))))) =
          @tensorPure A M (ProdLocAlg A f).toMod m b'
        have hterm : ∀ i : Fin k,
            (modTensorMap (ModHom.id M) (prodLocInj f i)).toFun
              ((locToTensor (f i) M).toFun
                ((locModCast M (A.one_mul (f i))).toFun
                  ((locModCast M (A.one_mul (f i)).symm).toFun
                    ((tensorToLoc (f i) M).toFun
                      (@tensorPure A M (LocAlg A (f i)).toMod m (b' i)))))) =
            @tensorPure A M (ProdLocAlg A f).toMod m ((prodLocInj f i).toFun (b' i)) := by
          intro i
          have hcast : ∀ z, (locModCast M (A.one_mul (f i))).toFun
              ((locModCast M (A.one_mul (f i)).symm).toFun z) = z := by
            intro z; induction z using Quot.ind with | _ p =>
            rw [locModCast_mk, locModCast_mk]
          have hloc := (loc_tensor_iso (f i) M).2 (@tensorPure A M (LocAlg A (f i)).toMod m (b' i))
          rw [hcast, hloc]
          rfl
        rw [abFinSum_congr (TensorAb A M (ProdLocAlg A f).toMod) k hterm,
            ← tensorPure_abFinSum_right M (ProdLocAlg A f).toMod k m (fun i => (prodLocInj f i).toFun (b' i)),
            prodLoc_sum_inj f b']
      intro x; exact congrArg (fun g => g.toFun x) hcomp
    | succ m =>
      have hcomp : modHomComp (cechStepInv A f M (m + 1)) (cechStepIso A f M (m + 1)) =
          ModHom.id (ModTensor A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod) := by
        apply modHom_tensor_ext; intro x b
        let b' : (ProdLocAlg A f).Carrier := b
        change tupleFinSum (TensorAb A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod) k (m + 2) (fun σ =>
            (modTensorMap (cechInj f M m (fun j => σ j.castSucc)) (prodLocInj f (σ (Fin.last (m + 1))))).toFun
              ((locMulTensorInv (tupleProd A f (m + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (m + 1)))) M).toFun
                ((locMulTensor (tupleProd A f (m + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (m + 1)))) M).toFun
                  (@tensorPure A (LocMod A (tupleProd A f (m + 1) (fun j => σ j.castSucc)) M)
                    (LocAlg A (f (σ (Fin.last (m + 1))))).toMod
                    (x (fun j => σ j.castSucc)) (b' (σ (Fin.last (m + 1)))))))) =
          @tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod x b'
        have hcongr : tupleFinSum (TensorAb A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod) k (m + 2) (fun σ =>
            (modTensorMap (cechInj f M m (fun j => σ j.castSucc)) (prodLocInj f (σ (Fin.last (m + 1))))).toFun
              ((locMulTensorInv (tupleProd A f (m + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (m + 1)))) M).toFun
                ((locMulTensor (tupleProd A f (m + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (m + 1)))) M).toFun
                  (@tensorPure A (LocMod A (tupleProd A f (m + 1) (fun j => σ j.castSucc)) M)
                    (LocAlg A (f (σ (Fin.last (m + 1))))).toMod
                    (x (fun j => σ j.castSucc)) (b' (σ (Fin.last (m + 1)))))))) =
            tupleFinSum (TensorAb A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod) k (m + 2) (fun σ =>
              @tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod
                ((cechInj f M m (fun j => σ j.castSucc)).toFun (x (fun j => σ j.castSucc)))
                ((prodLocInj f (σ (Fin.last (m + 1)))).toFun (b' (σ (Fin.last (m + 1)))))) := by
          apply congrArg (tupleFinSum (TensorAb A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod) k (m + 2))
          funext σ
          have hmul := (locMulTensor_iso (tupleProd A f (m + 1) (fun j => σ j.castSucc))
              (f (σ (Fin.last (m + 1)))) M).1
            (@tensorPure A (LocMod A (tupleProd A f (m + 1) (fun j => σ j.castSucc)) M)
              (LocAlg A (f (σ (Fin.last (m + 1))))).toMod
              (x (fun j => σ j.castSucc)) (b' (σ (Fin.last (m + 1)))))
          rw [hmul]
          rfl
        rw [hcongr]
        change abFinSum (TensorAb A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod) k
            (fun i => tupleFinSum (TensorAb A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod) k (m + 1) (fun τ =>
              @tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod
                ((cechInj f M m (fun j => finSnoc τ i j.castSucc)).toFun (x (fun j => finSnoc τ i j.castSucc)))
                ((prodLocInj f (finSnoc τ i (Fin.last (m + 1)))).toFun
                  (b' (finSnoc τ i (Fin.last (m + 1))))))) = _
        have hstep1 : ∀ i : Fin k,
            tupleFinSum (TensorAb A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod) k (m + 1) (fun τ =>
              @tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod
                ((cechInj f M m (fun j => finSnoc τ i j.castSucc)).toFun (x (fun j => finSnoc τ i j.castSucc)))
                ((prodLocInj f (finSnoc τ i (Fin.last (m + 1)))).toFun
                  (b' (finSnoc τ i (Fin.last (m + 1)))))) =
            @tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod x
              ((prodLocInj f i).toFun (b' i)) := by
          intro i
          have hfn : (fun τ : Fin (m + 1) → Fin k =>
              @tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod
                ((cechInj f M m (fun j => finSnoc τ i j.castSucc)).toFun (x (fun j => finSnoc τ i j.castSucc)))
                ((prodLocInj f (finSnoc τ i (Fin.last (m + 1)))).toFun
                  (b' (finSnoc τ i (Fin.last (m + 1)))))) =
              (fun τ : Fin (m + 1) → Fin k =>
                @tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod
                  ((cechInj f M m τ).toFun (x τ))
                  ((prodLocInj f i).toFun (b' i))) := by
            funext τ
            have hτ : (fun j : Fin (m + 1) => finSnoc τ i j.castSucc) = τ :=
              funext (finSnoc_castSucc τ i)
            rw [hτ, finSnoc_last]
          rw [hfn]
          have hsum_inj : tupleFinSum (cechObj A f M (m + 1)).toAbGroup k (m + 1)
              (fun τ => (cechInj f M m τ).toFun (x τ)) = x := by
            funext τ₀
            let projτ : ModHom (cechObj A f M (m + 1)) (LocMod A (tupleProd A f (m + 1) τ₀) M) :=
              { toFun := fun z => z τ₀
                map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl, map_act := fun _ _ => rfl }
            change projτ.toFun (tupleFinSum (cechObj A f M (m + 1)).toAbGroup k (m + 1)
              (fun τ => (cechInj f M m τ).toFun (x τ))) = x τ₀
            rw [tupleFinSum_modHom projτ k (m + 1)]
            rw [tupleFinSum_single (LocMod A (tupleProd A f (m + 1) τ₀) M).toAbGroup k (m + 1) τ₀
              (fun τ => (cechInj f M m τ).toFun (x τ) τ₀) (fun τ hτ => cechInj_apply_ne f M m hτ (x τ))]
            exact cechInj_apply_self f M m τ₀ (x τ₀)
          let fixB := (prodLocInj f i).toFun (b' i)
          let liftL : ModHom (cechObj A f M (m + 1)) (ModTensor A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod) :=
            { toFun := fun u => @tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod u fixB
              map_zero := tensorPure_zero_left _ _ _
              map_add := fun u₁ u₂ => tensorPure_add_left _ _ _ _ _
              map_neg := fun u => tensorPure_neg_left _ _ _ _
              map_act := fun _ _ => rfl }
          have hlift := tupleFinSum_modHom liftL k (m + 1) (fun τ => (cechInj f M m τ).toFun (x τ))
          exact hlift.symm.trans (congrArg liftL.toFun hsum_inj)
        rw [abFinSum_congr (TensorAb A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod) k hstep1,
            ← tensorPure_abFinSum_right (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod k x
              (fun i => (prodLocInj f i).toFun (b' i)),
            prodLoc_sum_inj f b']
      intro z; exact congrArg (fun g => g.toFun z) hcomp
  · cases n with
    | zero =>
      intro y
      funext σ
      have hσ : σ = (fun _ : Fin 1 => σ (Fin.last 0)) := by
        funext j
        have hj : j = Fin.last 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt))
        rw [hj]
      let i₀ := σ (Fin.last 0)
      let evalσ : ModHom (cechObj A f M 1) (LocMod A (tupleProd A f 1 σ) M) :=
        { toFun := fun z => z σ
          map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl, map_act := fun _ _ => rfl }
      change (modHomComp evalσ (cechStepIso A f M 0)).toFun (abFinSum (ModTensor A M (ProdLocAlg A f).toMod).toAbGroup k
          (fun i => (modTensorMap (ModHom.id M) (prodLocInj f i)).toFun
            ((locToTensor (f i) M).toFun ((locModCast M (A.one_mul (f i))).toFun (y (fun _ => i)))))) = y σ
      rw [abFinSum_modHom (modHomComp evalσ (cechStepIso A f M 0))]
      have hsingle := abFinSum_single (LocMod A (tupleProd A f 1 σ) M).toAbGroup k i₀
        (fun i => (modHomComp evalσ (cechStepIso A f M 0)).toFun
          ((modTensorMap (ModHom.id M) (prodLocInj f i)).toFun
            ((locToTensor (f i) M).toFun ((locModCast M (A.one_mul (f i))).toFun (y (fun _ => i))))))
        (fun i hi => by
          let gᵢ : ModHom (ModTensor A M (LocAlg A (f i)).toMod) (LocMod A (tupleProd A f 1 σ) M) :=
            modHomComp evalσ (modHomComp (cechStepIso A f M 0)
              (modTensorMap (ModHom.id M) (prodLocInj f i)))
          have hg0 : gᵢ = modHomZero _ _ := by
            apply modHom_tensor_ext; intro m c
            change (locModCast M (A.one_mul (f i₀)).symm).toFun ((tensorToLoc (f i₀) M).toFun
              (@tensorPure A M (LocAlg A (f i₀)).toMod m ((prodLocInj f i).toFun c i₀))) = _
            rw [prodLocInj_apply_ne f hi, tensorPure_zero_right, (tensorToLoc _ M).map_zero,
                (locModCast M _).map_zero]
            rfl
          exact congrArg (fun k => k.toFun ((locToTensor (f i) M).toFun
            ((locModCast M (A.one_mul (f i))).toFun (y (fun _ => i))))) hg0)
      rw [hsingle]
      let g₀ : ModHom (ModTensor A M (LocAlg A (f i₀)).toMod) (LocMod A (tupleProd A f 1 σ) M) :=
        modHomComp evalσ (modHomComp (cechStepIso A f M 0)
          (modTensorMap (ModHom.id M) (prodLocInj f i₀)))
      have hg₀ : g₀ = modHomComp (locModCast M (A.one_mul (f i₀)).symm) (tensorToLoc (f i₀) M) := by
        apply modHom_tensor_ext; intro m c
        change (locModCast M (A.one_mul (f i₀)).symm).toFun ((tensorToLoc (f i₀) M).toFun
          (@tensorPure A M (LocAlg A (f i₀)).toMod m ((prodLocInj f i₀).toFun c i₀))) = _
        rw [prodLocInj_apply_self]
        rfl
      have hy0 : ∃ p : M.Carrier × Nat, y (fun _ => i₀) = Quot.mk _ p := by
        induction y (fun _ => i₀) using Quot.ind with | _ p => exact ⟨p, rfl⟩
      rcases hy0 with ⟨p, hp⟩
      have hstep0 : g₀.toFun ((locToTensor (f i₀) M).toFun ((locModCast M (A.one_mul (f i₀))).toFun (y (fun _ => i₀)))) =
          Quot.mk _ p := by
        have hg_app : g₀.toFun ((locToTensor (f i₀) M).toFun ((locModCast M (A.one_mul (f i₀))).toFun (y (fun _ => i₀)))) =
            (locModCast M (A.one_mul (f i₀)).symm).toFun ((tensorToLoc (f i₀) M).toFun ((locToTensor (f i₀) M).toFun
              ((locModCast M (A.one_mul (f i₀))).toFun (y (fun _ => i₀))))) :=
          congrArg (fun k => k.toFun ((locToTensor (f i₀) M).toFun
            ((locModCast M (A.one_mul (f i₀))).toFun (y (fun _ => i₀))))) hg₀
        have hloc_iso := (loc_tensor_iso (f i₀) M).1 ((locModCast M (A.one_mul (f i₀))).toFun (y (fun _ => i₀)))
        have hc1 : (locModCast M (A.one_mul (f i₀))).toFun (y (fun _ => i₀)) = Quot.mk (LocModRel A (f i₀) M) p := by
          rw [hp]
          exact locModCast_mk M (A.one_mul (f i₀)) p.1 p.2
        have hc2 : (locModCast M (A.one_mul (f i₀)).symm).toFun (Quot.mk (LocModRel A (f i₀) M) p) =
            Quot.mk (LocModRel A (tupleProd A f 1 σ) M) p :=
          locModCast_mk M (A.one_mul (f i₀)).symm p.1 p.2
        exact hg_app.trans ((congrArg (locModCast M (A.one_mul (f i₀)).symm).toFun (hloc_iso.trans hc1)).trans hc2)
      have hy_eq : ∀ τ₁ τ₂ : Fin 1 → Fin k, τ₁ = τ₂ →
          (∀ q : M.Carrier × Nat, y τ₁ = Quot.mk _ q → y τ₂ = Quot.mk _ q) := by
        intro τ₁ τ₂ hτ q hq; cases hτ; exact hq
      exact hstep0.trans (hy_eq (fun _ => i₀) σ hσ.symm p hp).symm
    | succ m =>
      intro y
      funext σ₀
      let evalσ₀ : ModHom (cechObj A f M (m + 2)) (LocMod A (tupleProd A f (m + 2) σ₀) M) :=
        { toFun := fun z => z σ₀
          map_zero := rfl, map_add := fun _ _ => rfl, map_neg := fun _ => rfl, map_act := fun _ _ => rfl }
      change (modHomComp evalσ₀ (cechStepIso A f M (m + 1))).toFun ((cechStepInv A f M (m + 1)).toFun y) = y σ₀
      dsimp only [cechStepInv]
      rw [tupleFinSum_modHom (modHomComp evalσ₀ (cechStepIso A f M (m + 1))) k (m + 2)]
      have hsingle := tupleFinSum_single (LocMod A (tupleProd A f (m + 2) σ₀) M).toAbGroup k (m + 2) σ₀
        (fun σ => (modHomComp evalσ₀ (cechStepIso A f M (m + 1))).toFun
          ((modTensorMap (cechInj f M m (fun j => σ j.castSucc))
              (prodLocInj f (σ (Fin.last (m + 1))))).toFun
            ((locMulTensorInv (tupleProd A f (m + 1) (fun j => σ j.castSucc))
                (f (σ (Fin.last (m + 1)))) M).toFun (y σ))))
        (fun σ hσ => by
          let gσ : ModHom (ModTensor A (LocMod A (tupleProd A f (m + 1) (fun j => σ j.castSucc)) M)
              (LocAlg A (f (σ (Fin.last (m + 1))))).toMod) (LocMod A (tupleProd A f (m + 2) σ₀) M) :=
            modHomComp evalσ₀ (modHomComp (cechStepIso A f M (m + 1))
              (modTensorMap (cechInj f M m (fun j => σ j.castSucc))
                (prodLocInj f (σ (Fin.last (m + 1))))))
          have hg0 : gσ = modHomZero _ _ := by
            apply modHom_tensor_ext; intro u c
            change (locMulTensor (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc))
                  (f (σ₀ (Fin.last (m + 1)))) M).toFun
                (@tensorPure A (LocMod A (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc)) M)
                  (LocAlg A (f (σ₀ (Fin.last (m + 1))))).toMod
                  ((cechInj f M m (fun j => σ j.castSucc)).toFun u (fun j => σ₀ j.castSucc))
                  ((prodLocInj f (σ (Fin.last (m + 1)))).toFun c (σ₀ (Fin.last (m + 1))))) = _
            by_cases hcast : (fun j : Fin (m + 1) => σ j.castSucc) = (fun j : Fin (m + 1) => σ₀ j.castSucc)
            · have hlast : σ (Fin.last (m + 1)) ≠ σ₀ (Fin.last (m + 1)) := fun hl => by
                apply hσ
                rw [← finSnoc_eta σ, ← finSnoc_eta σ₀, hcast, hl]
              rw [prodLocInj_apply_ne f hlast, tensorPure_zero_right, (locMulTensor _ _ M).map_zero]
              rfl
            · rw [cechInj_apply_ne f M m hcast, tensorPure_zero_left, (locMulTensor _ _ M).map_zero]
              rfl
          exact congrArg (fun k => k.toFun ((locMulTensorInv (tupleProd A f (m + 1) (fun j => σ j.castSucc))
            (f (σ (Fin.last (m + 1)))) M).toFun (y σ))) hg0)
      rw [hsingle]
      let g₀ : ModHom (ModTensor A (LocMod A (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc)) M)
          (LocAlg A (f (σ₀ (Fin.last (m + 1))))).toMod) (LocMod A (tupleProd A f (m + 2) σ₀) M) :=
        modHomComp evalσ₀ (modHomComp (cechStepIso A f M (m + 1))
          (modTensorMap (cechInj f M m (fun j => σ₀ j.castSucc))
            (prodLocInj f (σ₀ (Fin.last (m + 1))))))
      have hg₀ : g₀ = locMulTensor (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc))
          (f (σ₀ (Fin.last (m + 1)))) M := by
        apply modHom_tensor_ext; intro u c
        change (locMulTensor (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc))
              (f (σ₀ (Fin.last (m + 1)))) M).toFun
            (@tensorPure A (LocMod A (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc)) M)
              (LocAlg A (f (σ₀ (Fin.last (m + 1))))).toMod
              ((cechInj f M m (fun j => σ₀ j.castSucc)).toFun u (fun j => σ₀ j.castSucc))
              ((prodLocInj f (σ₀ (Fin.last (m + 1)))).toFun c (σ₀ (Fin.last (m + 1))))) = _
        rw [cechInj_apply_self, prodLocInj_apply_self]
      have h1 : g₀.toFun ((locMulTensorInv (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc))
          (f (σ₀ (Fin.last (m + 1)))) M).toFun (y σ₀)) =
        (locMulTensor (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc))
          (f (σ₀ (Fin.last (m + 1)))) M).toFun
          ((locMulTensorInv (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc))
            (f (σ₀ (Fin.last (m + 1)))) M).toFun (y σ₀)) :=
        congrArg (fun k => k.toFun ((locMulTensorInv (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc))
          (f (σ₀ (Fin.last (m + 1)))) M).toFun (y σ₀))) hg₀
      exact h1.trans ((locMulTensor_iso (tupleProd A f (m + 1) (fun j => σ₀ j.castSucc))
        (f (σ₀ (Fin.last (m + 1)))) M).2 (y σ₀))

def amitsurCechIso (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, ModHom (amitsurObj (ProdLocAlg A f) M n) (cechObj A f M n)
  | 0 => ModHom.id M
  | n + 1 => modHomComp (cechStepIso A f M n)
      (modTensorMap (amitsurCechIso A f M n) (ModHom.id (ProdLocAlg A f).toMod))

lemma amitsurCechIso_isIso (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ n : Nat, IsModIso (amitsurCechIso A f M n)
  | 0 => ⟨ModHom.id M, fun _ => rfl, fun _ => rfl⟩
  | n + 1 => by
    rcases amitsurCechIso_isIso A f M n with ⟨inv_n, hn1, hn2⟩
    rcases cechStep_iso A f M n with ⟨stepInv, hs1, hs2⟩
    refine ⟨modHomComp (modTensorMap inv_n (ModHom.id (ProdLocAlg A f).toMod)) stepInv, ?_, ?_⟩
    · intro x
      change (modTensorMap inv_n (ModHom.id _)).toFun (stepInv.toFun ((cechStepIso A f M n).toFun
        ((modTensorMap (amitsurCechIso A f M n) (ModHom.id _)).toFun x))) = x
      rw [hs1]
      have hcomp : modHomComp (modTensorMap inv_n (ModHom.id (ProdLocAlg A f).toMod))
          (modTensorMap (amitsurCechIso A f M n) (ModHom.id (ProdLocAlg A f).toMod)) =
          ModHom.id (amitsurObj (ProdLocAlg A f) M (n + 1)) := by
        rw [← modTensorMap_comp]
        apply modHom_tensor_ext; intro u b
        change @tensorPure A (amitsurObj (ProdLocAlg A f) M n) (ProdLocAlg A f).toMod
          (inv_n.toFun ((amitsurCechIso A f M n).toFun u)) b = _
        rw [hn1 u]; rfl
      exact congrArg (fun g => g.toFun x) hcomp
    · intro y
      change (cechStepIso A f M n).toFun ((modTensorMap (amitsurCechIso A f M n) (ModHom.id _)).toFun
        ((modTensorMap inv_n (ModHom.id _)).toFun (stepInv.toFun y))) = y
      have hcomp : modHomComp (modTensorMap (amitsurCechIso A f M n) (ModHom.id (ProdLocAlg A f).toMod))
          (modTensorMap inv_n (ModHom.id (ProdLocAlg A f).toMod)) =
          ModHom.id (ModTensor A (cechObj A f M n) (ProdLocAlg A f).toMod) := by
        rw [← modTensorMap_comp]
        apply modHom_tensor_ext; intro u b
        change @tensorPure A (cechObj A f M n) (ProdLocAlg A f).toMod
          ((amitsurCechIso A f M n).toFun (inv_n.toFun u)) b = _
        rw [hn2 u]; rfl
      exact (congrArg (cechStepIso A f M n).toFun
        (congrArg (fun k => k.toFun (stepInv.toFun y)) hcomp)).trans (hs2 y)

lemma cechCoface_last_eval {A : CommRing} {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) (n : Nat)
    (y : (cechObj A f M (n + 1)).Carrier) (σ : Fin (n + 2) → Fin k)
    (τ : Fin (n + 1) → Fin k) (hτ : τ = (fun j => σ (omitIdx (Fin.last (n + 1)) j)))
    (m : M.Carrier) (p : Nat) (hy : y τ = Quot.mk _ (m, p)) :
    (cechCoface A f M (n + 1) (Fin.last (n + 1))).toFun y σ =
      Quot.mk _ (M.act (ringPow A (f (σ (Fin.last (n + 1)))) p) m, p) := by
  cases hτ
  change (locModCast M (tupleProd_omit A f (n + 1) (Fin.last (n + 1)) σ).down).toFun
      ((locResHom M _ (f (σ (Fin.last (n + 1))))).toFun (y (fun j => σ (omitIdx (Fin.last (n + 1)) j)))) = _
  rw [hy]
  change (locModCast M _).toFun (Quot.mk _ (M.act (ringPow A (f (σ (Fin.last (n + 1)))) p) m, p)) = _
  rw [locModCast_mk]

lemma cechStepIso_coface_last (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ (n : Nat) (y : (cechObj A f M (n + 1)).Carrier),
      (cechStepIso A f M (n + 1)).toFun ((insertOneRight (ProdLocAlg A f) (cechObj A f M (n + 1))).toFun y) =
        (cechCoface A f M (n + 1) (Fin.last (n + 1))).toFun y := by
  intro n y
  funext σ
  have hfn : (fun j : Fin (n + 1) => σ j.castSucc) =
      (fun j : Fin (n + 1) => σ (omitIdx (Fin.last (n + 1)) j)) := by
    funext j; congr 1; apply Fin.ext
    have hj : j.val < (Fin.last (n + 1)).val := j.isLt
    dsimp only [omitIdx, Fin.castSucc, Fin.castAdd, Fin.castLE]
    rw [dif_pos hj]
  have hy : ∃ p : M.Carrier × Nat, y (fun j => σ j.castSucc) = Quot.mk _ p := by
    induction y (fun j => σ j.castSucc) using Quot.ind with | _ p => exact ⟨p, rfl⟩
  rcases hy with ⟨p, hp⟩
  have hrhs := cechCoface_last_eval f M n y σ (fun j => σ j.castSucc) hfn p.1 p.2 hp
  have hlhs : (cechStepIso A f M (n + 1)).toFun
      ((insertOneRight (ProdLocAlg A f) (cechObj A f M (n + 1))).toFun y) σ =
      Quot.mk _ (M.act (ringPow A (f (σ (Fin.last (n + 1)))) p.2) p.1, p.2) := by
    change (locMulTensor (tupleProd A f (n + 1) (fun j => σ j.castSucc)) (f (σ (Fin.last (n + 1)))) M).toFun
        (@tensorPure A (LocMod A (tupleProd A f (n + 1) (fun j => σ j.castSucc)) M)
          (LocAlg A (f (σ (Fin.last (n + 1))))).toMod
          (y (fun j => σ j.castSucc)) (Quot.mk _ (A.one, 0))) = _
    rw [hp]
    change Quot.mk _ (M.act (A.mul A.one (A.mul A.one (ringPow A (f (σ (Fin.last (n + 1)))) p.2))) p.1, p.2 + 0) = _
    rw [A.one_mul, A.one_mul]
    rfl
  exact hlhs.trans hrhs.symm

lemma cechCoface_succ_cast_eval {A : CommRing} {k : Nat} (f : Fin k → A.Carrier) (M : Mod A)
    (m : Nat) (r : Fin (m + 2)) (y : (cechObj A f M (m + 1)).Carrier)
    (b : (ProdLocAlg A f).Carrier) (σ : Fin (m + 3) → Fin k)
    (τ₁ τ₂ : Fin (m + 1) → Fin k) (hτ : τ₁ = τ₂)
    (i₁ i₂ : Fin k) (hi : i₁ = i₂)
    (h1 : τ₁ = (fun j => σ (omitIdx r.castSucc j.castSucc)))
    (h2 : i₁ = σ (omitIdx r.castSucc (Fin.last (m + 1))))
    (p : M.Carrier × Nat) (q : A.Carrier × Nat)
    (hp : y τ₂ = Quot.mk _ p) (hq : b i₂ = Quot.mk _ q) :
    (cechCoface A f M (m + 2) r.castSucc).toFun
      ((cechStepIso A f M (m + 1)).toFun
        (@tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod y b)) σ =
      Quot.mk _ (M.act (ringPow A (f (σ r.castSucc)) (p.2 + q.2))
        (M.act (A.mul q.1 (A.mul (ringPow A (tupleProd A f (m + 1) τ₂) q.2)
          (ringPow A (f i₂) p.2))) p.1), p.2 + q.2) := by
  cases hτ; cases hi; cases h1; cases h2
  change (locModCast M (tupleProd_omit A f (m + 2) r.castSucc σ).down).toFun
      ((locResHom M (tupleProd A f (m + 2) (fun j => σ (omitIdx r.castSucc j))) (f (σ r.castSucc))).toFun
        ((locMulTensor (tupleProd A f (m + 1) (fun j => σ (omitIdx r.castSucc j.castSucc)))
            (f (σ (omitIdx r.castSucc (Fin.last (m + 1))))) M).toFun
          (@tensorPure A _ _
            (y (fun j => σ (omitIdx r.castSucc j.castSucc)))
            (b (σ (omitIdx r.castSucc (Fin.last (m + 1)))))))) = _
  rw [hp, hq]
  change (locModCast M _).toFun ((locResHom M _ (f (σ r.castSucc))).toFun (Quot.mk _ _)) = _
  change (locModCast M _).toFun (Quot.mk _ _) = _
  rw [locModCast_mk]

lemma cechCoface_zero_eval {A : CommRing} {k : Nat} (f : Fin k → A.Carrier) (M : Mod A)
    (y : M.Carrier) (b : (ProdLocAlg A f).Carrier) (σ : Fin 2 → Fin k)
    (i₁ i₂ : Fin k) (hi : i₁ = i₂) (h1 : i₁ = σ (omitIdx (0 : Fin 1).castSucc (Fin.last 0)))
    (q : A.Carrier × Nat) (hq : b i₂ = Quot.mk _ q) :
    (cechCoface A f M 1 (0 : Fin 1).castSucc).toFun
      ((cechStepIso A f M 0).toFun (@tensorPure A M (ProdLocAlg A f).toMod y b)) σ =
      Quot.mk _ (M.act (ringPow A (f (σ 0)) q.2) (M.act q.1 y), q.2) := by
  cases hi; cases h1
  have hstep1 : (locModCast M (A.one_mul (f (σ (omitIdx (0 : Fin 1).castSucc (Fin.last 0))))).symm).toFun
      ((tensorToLoc (f (σ (omitIdx (0 : Fin 1).castSucc (Fin.last 0)))) M).toFun
        (@tensorPure A M (LocAlg A (f (σ (omitIdx (0 : Fin 1).castSucc (Fin.last 0))))).toMod
          y (b (σ (omitIdx (0 : Fin 1).castSucc (Fin.last 0)))))) =
      Quot.mk _ (M.act q.1 y, q.2) := by
    rw [hq]
    exact locModCast_mk M (A.one_mul (f (σ (omitIdx (0 : Fin 1).castSucc (Fin.last 0))))).symm (M.act q.1 y) q.2
  have hstep2 : (locResHom M (tupleProd A f 1 (fun j => σ (omitIdx (0 : Fin 1).castSucc j)))
        (f (σ (0 : Fin 1).castSucc))).toFun (Quot.mk _ (M.act q.1 y, q.2)) =
      Quot.mk _ (M.act (ringPow A (f (σ 0)) q.2) (M.act q.1 y), q.2) := rfl
  have hstep3 := locModCast_mk M (tupleProd_omit A f 1 (0 : Fin 1).castSucc σ).down
    (M.act (ringPow A (f (σ 0)) q.2) (M.act q.1 y)) q.2
  exact (congrArg (locModCast M (tupleProd_omit A f 1 (0 : Fin 1).castSucc σ).down).toFun
    ((congrArg (locResHom M (tupleProd A f 1 (fun j => σ (omitIdx (0 : Fin 1).castSucc j)))
      (f (σ (0 : Fin 1).castSucc))).toFun hstep1).trans hstep2)).trans hstep3

lemma cechStepIso_coface_cast (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ (n : Nat) (r : Fin (n + 1)) (y : (cechObj A f M n).Carrier) (b : (ProdLocAlg A f).Carrier),
      (cechStepIso A f M (n + 1)).toFun
          (@tensorPure A (cechObj A f M (n + 1)) (ProdLocAlg A f).toMod
            ((cechCoface A f M n r).toFun y) b) =
        (cechCoface A f M (n + 1) r.castSucc).toFun
          ((cechStepIso A f M n).toFun
            (@tensorPure A (cechObj A f M n) (ProdLocAlg A f).toMod y b)) := by
  intro n r y b
  funext σ
  cases n with
  | zero =>
    have hr : r = 0 := Fin.ext (by omega)
    subst hr
    have hb : ∃ q : A.Carrier × Nat, b (σ (Fin.last 1)) = Quot.mk _ q := by
      induction b (σ (Fin.last 1)) using Quot.ind with | _ q => exact ⟨q, rfl⟩
    rcases hb with ⟨q, hq⟩
    have hlhs : (cechStepIso A f M 1).toFun
        (@tensorPure A (cechObj A f M 1) (ProdLocAlg A f).toMod ((cechCoface A f M 0 0).toFun y) b) σ =
        Quot.mk _ (M.act (A.mul q.1 (A.mul (ringPow A (A.mul A.one (f (σ 0))) q.2) A.one)) y, 0 + q.2) := by
      change (locMulTensor (tupleProd A f 1 (fun j => σ j.castSucc)) (f (σ (Fin.last 1))) M).toFun
          (@tensorPure A _ _ (Quot.mk _ (y, 0)) (b (σ (Fin.last 1)))) = _
      rw [hq]
      rfl
    have homit : σ (Fin.last 1) = σ (omitIdx (0 : Fin 1).castSucc (Fin.last 0)) := rfl
    have hrhs := cechCoface_zero_eval f M y b σ
      (σ (omitIdx (0 : Fin 1).castSucc (Fin.last 0))) (σ (Fin.last 1)) homit.symm rfl q hq
    have heq : (Quot.mk (LocModRel A (tupleProd A f 2 σ) M)
          (M.act (A.mul q.1 (A.mul (ringPow A (A.mul A.one (f (σ 0))) q.2) A.one)) y, 0 + q.2) :
          (LocMod A (tupleProd A f 2 σ) M).Carrier) =
        Quot.mk _ (M.act (ringPow A (f (σ 0)) q.2) (M.act q.1 y), q.2) := by
      apply Quot.sound; refine ⟨0, ?_⟩
      change M.act A.one (M.add (M.act (ringPow A (tupleProd A f 2 σ) q.2)
          (M.act (A.mul q.1 (A.mul (ringPow A (A.mul A.one (f (σ 0))) q.2) A.one)) y))
        (M.neg (M.act (ringPow A (tupleProd A f 2 σ) (0 + q.2))
          (M.act (ringPow A (f (σ 0)) q.2) (M.act q.1 y))))) = M.zero
      have h0q : 0 + q.2 = q.2 := by omega
      rw [M.one_act, h0q, A.mul_one, A.one_mul,
          ← M.mul_act (ringPow A (f (σ 0)) q.2) q.1 y,
          A.mul_comm (ringPow A (f (σ 0)) q.2) q.1,
          ab_sub_self M.toAbGroup]
    exact hlhs.trans (heq.trans hrhs.symm)
  | succ m =>
    have hlast_omit : σ (Fin.last (m + 2)) = σ (omitIdx r.castSucc (Fin.last (m + 1))) := by
      congr 1; apply Fin.ext
      have hr := r.isLt
      dsimp only [omitIdx, Fin.castSucc, Fin.last]
      rw [dif_neg (by change ¬ (m + 1 < r.val); omega)]
    have hcast_omit : (fun j : Fin (m + 1) => (fun l => σ l.castSucc) (omitIdx r j)) =
        (fun j : Fin (m + 1) => σ (omitIdx r.castSucc j.castSucc)) := by
      funext j; apply congrArg σ; apply Fin.ext
      dsimp only [omitIdx, Fin.castSucc, Fin.castAdd, Fin.castLE]
      by_cases hj : j.val < r.val <;> simp [hj]
    let τ := fun j : Fin (m + 2) => σ j.castSucc
    let i := σ (Fin.last (m + 2))
    have hy0 : ∃ p : M.Carrier × Nat, y (fun j => τ (omitIdx r j)) = Quot.mk _ p := by
      induction y (fun j => τ (omitIdx r j)) using Quot.ind with | _ p => exact ⟨p, rfl⟩
    have hb0 : ∃ q : A.Carrier × Nat, b i = Quot.mk _ q := by
      induction b i using Quot.ind with | _ q => exact ⟨q, rfl⟩
    rcases hy0 with ⟨p, hp⟩
    rcases hb0 with ⟨q, hq⟩
    have hright := cechCoface_succ_cast_eval f M m r y b σ
      (fun j => σ (omitIdx r.castSucc j.castSucc)) (fun j => τ (omitIdx r j)) hcast_omit.symm
      (σ (omitIdx r.castSucc (Fin.last (m + 1)))) i hlast_omit.symm rfl rfl p q hp hq
    have hlhs : (cechStepIso A f M (m + 2)).toFun
        (@tensorPure A (cechObj A f M (m + 2)) (ProdLocAlg A f).toMod
          ((cechCoface A f M (m + 1) r).toFun y) b) σ =
        Quot.mk _ (M.act (A.mul q.1 (A.mul (ringPow A (tupleProd A f (m + 2) τ) q.2) (ringPow A (f i) p.2)))
          (M.act (ringPow A (f (τ r)) p.2) p.1), p.2 + q.2) := by
      change (locMulTensor (tupleProd A f (m + 2) τ) (f i) M).toFun
          (@tensorPure A _ _
            ((locModCast M (tupleProd_omit A f (m + 1) r τ).down).toFun
              ((locResHom M (tupleProd A f (m + 1) (fun j => τ (omitIdx r j))) (f (τ r))).toFun
                (y (fun j => τ (omitIdx r j)))))
            (b i)) = _
      rw [hp, hq]
      change (locMulTensor (tupleProd A f (m + 2) τ) (f i) M).toFun
          (@tensorPure A _ _
            ((locModCast M _).toFun (Quot.mk _ (M.act (ringPow A (f (τ r)) p.2) p.1, p.2)))
            (Quot.mk _ q)) = _
      rw [locModCast_mk]
      rfl
    have heq : (Quot.mk (LocModRel A (tupleProd A f (m + 3) σ) M)
          (M.act (A.mul q.1 (A.mul (ringPow A (tupleProd A f (m + 2) τ) q.2) (ringPow A (f i) p.2)))
            (M.act (ringPow A (f (τ r)) p.2) p.1), p.2 + q.2) :
          (LocMod A (tupleProd A f (m + 3) σ) M).Carrier) =
        Quot.mk _ (M.act (ringPow A (f (σ r.castSucc)) (p.2 + q.2))
          (M.act (A.mul q.1 (A.mul (ringPow A (tupleProd A f (m + 1) (fun j => τ (omitIdx r j))) q.2)
            (ringPow A (f i) p.2))) p.1), p.2 + q.2) := by
      apply Quot.sound; refine ⟨0, ?_⟩
      change M.act A.one (M.add (M.act (ringPow A (tupleProd A f (m + 3) σ) (p.2 + q.2))
          (M.act (A.mul q.1 (A.mul (ringPow A (tupleProd A f (m + 2) τ) q.2) (ringPow A (f i) p.2)))
            (M.act (ringPow A (f (τ r)) p.2) p.1)))
        (M.neg (M.act (ringPow A (tupleProd A f (m + 3) σ) (p.2 + q.2))
          (M.act (ringPow A (f (σ r.castSucc)) (p.2 + q.2))
            (M.act (A.mul q.1 (A.mul (ringPow A (tupleProd A f (m + 1) (fun j => τ (omitIdx r j))) q.2)
              (ringPow A (f i) p.2))) p.1))))) = M.zero
      rw [M.one_act, ringPow_add A (f (σ r.castSucc)) p.2 q.2]
      have homit_prod := (tupleProd_omit A f (m + 1) r τ).down
      have hτr : τ r = σ r.castSucc := rfl
      rw [← homit_prod, hτr, ringPow_mul]
      rw [← M.mul_act, ← M.mul_act, ← M.mul_act, ← M.mul_act]
      rw [A.mul_assoc (ringPow A (tupleProd A f (m + 3) σ) (p.2 + q.2)),
          A.mul_assoc (ringPow A (tupleProd A f (m + 3) σ) (p.2 + q.2))]
      have hcoeff : A.mul (A.mul q.1 (A.mul (A.mul (ringPow A (tupleProd A f (m + 1) (fun j => τ (omitIdx r j))) q.2)
            (ringPow A (f (σ r.castSucc)) q.2)) (ringPow A (f i) p.2)))
          (ringPow A (f (σ r.castSucc)) p.2) =
          A.mul (A.mul (ringPow A (f (σ r.castSucc)) p.2) (ringPow A (f (σ r.castSucc)) q.2))
            (A.mul q.1 (A.mul (ringPow A (tupleProd A f (m + 1) (fun j => τ (omitIdx r j))) q.2)
              (ringPow A (f i) p.2))) := by
        let X := ringPow A (tupleProd A f (m + 1) (fun j => τ (omitIdx r j))) q.2
        let Y := ringPow A (f (σ r.castSucc)) q.2
        let Z := ringPow A (f i) p.2
        let W := ringPow A (f (σ r.castSucc)) p.2
        change A.mul (A.mul q.1 (A.mul (A.mul X Y) Z)) W = A.mul (A.mul W Y) (A.mul q.1 (A.mul X Z))
        rw [A.mul_comm _ W, ← A.mul_assoc W q.1, A.mul_comm W q.1, A.mul_assoc q.1 W,
            A.mul_assoc X Y Z, A.mul_comm Y Z, ← A.mul_assoc X Z Y, A.mul_comm (A.mul X Z) Y,
            ← A.mul_assoc W Y, ← A.mul_assoc q.1 (A.mul W Y), A.mul_comm q.1 (A.mul W Y),
            A.mul_assoc (A.mul W Y) q.1]
      rw [hcoeff, ab_sub_self M.toAbGroup]
    exact hlhs.trans (heq.trans hright.symm)

lemma amitsurCechIso_coface (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A) :
    ∀ (n : Nat) (r : Fin (n + 1)) (x : (amitsurObj (ProdLocAlg A f) M n).Carrier),
      (amitsurCechIso A f M (n + 1)).toFun ((amitsurCoface (ProdLocAlg A f) M n r).toFun x) =
        (cechCoface A f M n r).toFun ((amitsurCechIso A f M n).toFun x) := by
  intro n
  induction n with
  | zero =>
    intro r m
    funext σ
    let m' : M.Carrier := m
    change (locModCast M (A.one_mul (f (σ (Fin.last 0)))).symm).toFun
        ((tensorToLoc (f (σ (Fin.last 0))) M).toFun
          (@tensorPure A M (LocAlg A (f (σ (Fin.last 0)))).toMod m' (Quot.mk _ (A.one, 0)))) =
      Quot.mk _ (m', 0)
    change (locModCast M _).toFun (Quot.mk _ (M.act A.one m', 0)) = Quot.mk _ (m', 0)
    rw [locModCast_mk, M.one_act]
  | succ m ih =>
    intro r x
    by_cases hr : r.val < m + 1
    · have hco : amitsurCoface (ProdLocAlg A f) M (m + 1) r =
          modTensorMap (amitsurCoface (ProdLocAlg A f) M m ⟨r.val, hr⟩) (ModHom.id (ProdLocAlg A f).toMod) :=
        dif_pos hr
      rw [hco]
      have hcomp : modHomComp (amitsurCechIso A f M (m + 2))
          (modTensorMap (amitsurCoface (ProdLocAlg A f) M m ⟨r.val, hr⟩) (ModHom.id (ProdLocAlg A f).toMod)) =
          modHomComp (cechCoface A f M (m + 1) r) (amitsurCechIso A f M (m + 1)) := by
        apply modHom_tensor_ext; intro u b
        change (cechStepIso A f M (m + 1)).toFun
            (@tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod
              ((amitsurCechIso A f M (m + 1)).toFun ((amitsurCoface (ProdLocAlg A f) M m ⟨r.val, hr⟩).toFun u)) b) =
          (cechCoface A f M (m + 1) r).toFun
            ((cechStepIso A f M m).toFun
              (@tensorPure A (cechObj A f M m) (ProdLocAlg A f).toMod ((amitsurCechIso A f M m).toFun u) b))
        have h1 := congrArg (fun z => (cechStepIso A f M (m + 1)).toFun
          (@tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod z b)) (ih ⟨r.val, hr⟩ u)
        have h2 := cechStepIso_coface_cast A f M m ⟨r.val, hr⟩ ((amitsurCechIso A f M m).toFun u) b
        have h3 : cechCoface A f M (m + 1) (⟨r.val, hr⟩ : Fin (m + 1)).castSucc =
            cechCoface A f M (m + 1) r :=
          congrArg (cechCoface A f M (m + 1)) (Fin.ext rfl)
        have h4 := congrArg (fun k => k.toFun ((cechStepIso A f M m).toFun
          (@tensorPure A (cechObj A f M m) (ProdLocAlg A f).toMod ((amitsurCechIso A f M m).toFun u) b))) h3
        exact h1.trans (h2.trans h4)
      exact congrArg (fun g => g.toFun x) hcomp
    · have hr_last : r = Fin.last (m + 1) := Fin.ext (by
        have hlt : r.val < m + 2 := r.isLt
        change r.val = m + 1; omega)
      subst hr_last
      have hco : amitsurCoface (ProdLocAlg A f) M (m + 1) (Fin.last (m + 1)) =
          insertOneRight (ProdLocAlg A f) (amitsurObj (ProdLocAlg A f) M (m + 1)) :=
        dif_neg hr
      rw [hco]
      change (cechStepIso A f M (m + 1)).toFun
          (@tensorPure A (cechObj A f M (m + 1)) (ProdLocAlg A f).toMod
            ((amitsurCechIso A f M (m + 1)).toFun x) (ProdLocAlg A f).one) = _
      exact cechStepIso_coface_last A f M m ((amitsurCechIso A f M (m + 1)).toFun x)

lemma amitsurCechIso_diff (A : CommRing) {k : Nat} (f : Fin k → A.Carrier) (M : Mod A)
    (n : Nat) (x : (amitsurObj (ProdLocAlg A f) M n).Carrier) :
    (amitsurCechIso A f M (n + 1)).toFun ((amitsurDiff (ProdLocAlg A f) M n).toFun x) =
      (cechDiff A f M n).toFun ((amitsurCechIso A f M n).toFun x) := by
  change (amitsurCechIso A f M (n + 1)).toFun (abFinSum (amitsurObj (ProdLocAlg A f) M (n + 1)).toAbGroup (n + 1)
      (fun r => applySign _ r.val ((amitsurCoface (ProdLocAlg A f) M n r).toFun x))) =
    abFinSum (cechObj A f M (n + 1)).toAbGroup (n + 1)
      (fun r => applySign _ r.val ((cechCoface A f M n r).toFun ((amitsurCechIso A f M n).toFun x)))
  rw [abFinSum_modHom (amitsurCechIso A f M (n + 1))]
  apply abFinSum_congr; intro r
  rw [applySign_modHom, amitsurCechIso_coface]

/-! ## Section G: Concrete Non-Faithful Flat Localization Witness (Part 4) -/

lemma zmod2_tensor_zero : IsZeroMod (ModTensor IntRing ZMod2 (LocAlg IntRing (2 : Int)).toMod) := by
  intro x
  have hloc0 : IsZeroMod (LocMod IntRing (2 : Int) ZMod2) := by
    intro y
    induction y using Quot.ind with | _ p =>
    exact Quot.sound (locModRel_zero (2 : Int) ZMod2 p.1 p.2 1 rfl)
  have h0 : (tensorToLoc (2 : Int) ZMod2).toFun x = (LocMod IntRing (2 : Int) ZMod2).zero :=
    hloc0 _
  have h1 := congrArg (locToTensor (2 : Int) ZMod2).toFun h0
  rw [(locToTensor (2 : Int) ZMod2).map_zero, (loc_tensor_iso (2 : Int) ZMod2).2] at h1
  exact h1

end OMA.P_mo_419793

theorem OMA.solution : type_of% @OMA.S_mo_419793.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_419793.split_amitsur_acyclicity
  · intro A B hff
    refine ⟨OMA.P_mo_419793.ff_amitsur_exact B hff, ?_⟩
    exact OMA.P_mo_419793.ff_descent_morphisms B hff
  · intro A k f hcov
    have hff := OMA.P_mo_419793.isFaithfullyFlat_prodLocAlg f hcov
    refine ⟨hff, fun M => ?_⟩
    have ham := OMA.P_mo_419793.ff_amitsur_exact (ProdLocAlg A f) hff M
    refine ⟨⟨OMA.P_mo_419793.amitsurCechIso A f M,
      OMA.P_mo_419793.amitsurCechIso_isIso A f M,
      OMA.P_mo_419793.amitsurCechIso_diff A f M⟩, ?_, ?_⟩
    · intro m₁ m₂ heq
      apply ham.1 m₁ m₂
      rcases OMA.P_mo_419793.amitsurCechIso_isIso A f M 1 with ⟨inv1, h1, _⟩
      have hd₁ : (cechDiff A f M 0).toFun m₁ =
          (OMA.P_mo_419793.amitsurCechIso A f M 1).toFun ((amitsurDiff (ProdLocAlg A f) M 0).toFun m₁) :=
        (OMA.P_mo_419793.amitsurCechIso_diff A f M 0 m₁).symm
      have hd₂ : (cechDiff A f M 0).toFun m₂ =
          (OMA.P_mo_419793.amitsurCechIso A f M 1).toFun ((amitsurDiff (ProdLocAlg A f) M 0).toFun m₂) :=
        (OMA.P_mo_419793.amitsurCechIso_diff A f M 0 m₂).symm
      have h2 := congrArg inv1.toFun ((hd₁.symm.trans heq).trans hd₂)
      rw [h1, h1] at h2
      exact h2
    · intro n
      exact OMA.P_mo_419793.isModExactAt_comp_iso
        (amitsurDiff (ProdLocAlg A f) M n)
        (amitsurDiff (ProdLocAlg A f) M (n + 1))
        (cechDiff A f M n)
        (cechDiff A f M (n + 1))
        (OMA.P_mo_419793.amitsurCechIso A f M n)
        (OMA.P_mo_419793.amitsurCechIso A f M (n + 1))
        (OMA.P_mo_419793.amitsurCechIso A f M (n + 2))
        (OMA.P_mo_419793.amitsurCechIso_isIso A f M n)
        (OMA.P_mo_419793.amitsurCechIso_isIso A f M (n + 1))
        (OMA.P_mo_419793.amitsurCechIso_isIso A f M (n + 2))
        (OMA.P_mo_419793.amitsurCechIso_diff A f M n)
        (OMA.P_mo_419793.amitsurCechIso_diff A f M (n + 1))
        (ham.2 n)
  · have hflat : IsFlat (LocAlg IntRing (2 : Int)) := OMA.P_mo_419793.isFlat_locAlg IntRing (2 : Int)
    have hnotzero : ¬ IsZeroMod ZMod2 := fun h => by
      have ht : true = false := h true
      cases ht
    have htensor0 : IsZeroMod (ModTensor IntRing ZMod2 (LocAlg IntRing (2 : Int)).toMod) :=
      OMA.P_mo_419793.zmod2_tensor_zero
    have hnotff : ¬ IsFaithfullyFlat (LocAlg IntRing (2 : Int)) := fun ⟨_, hff⟩ =>
      hnotzero (hff ZMod2 htensor0)
    have hnotinj : ¬ (∀ m₁ m₂ : ZMod2.Carrier,
        (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₁ =
        (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun m₂ → m₁ = m₂) := fun hinj => by
      have heq : (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun true =
          (amitsurDiff (LocAlg IntRing (2 : Int)) ZMod2 0).toFun false :=
        (htensor0 _).trans (htensor0 _).symm
      have htf := hinj true false heq
      cases htf
    exact ⟨hflat, hnotff, hnotzero, htensor0, hnotinj⟩
