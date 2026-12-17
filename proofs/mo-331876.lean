import OMAStatements.S_mo_331876

open OMA.S_mo_331876

namespace OMA.P_mo_331876

section Alg
variable (F : FieldData)

theorem add_zero' (a : F.Carrier) : F.add a F.zero = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem mul_one' (a : F.Carrier) : F.mul a F.one = a := by
  rw [F.mul_comm]; exact F.one_mul a

theorem mul_zero' (a : F.Carrier) : F.mul a F.zero = F.zero := by
  have h : F.mul a F.zero = F.add (F.mul a F.zero) (F.mul a F.zero) := by
    rw [← F.left_distrib, F.zero_add]
  have h2 : F.add (F.mul a F.zero) (F.neg (F.mul a F.zero)) =
      F.add (F.add (F.mul a F.zero) (F.mul a F.zero)) (F.neg (F.mul a F.zero)) :=
    congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h
  rw [F.add_neg, F.add_assoc, F.add_neg, add_zero'] at h2
  exact h2.symm

theorem cancel1 (W P : F.Carrier) (hp : P ≠ F.zero) :
    F.add W (F.mul (F.mul (F.neg W) (F.inv P)) P) = F.zero := by
  rw [F.mul_assoc, F.mul_comm (F.inv P) P, F.mul_inv P hp, mul_one', F.add_neg]

theorem cancel2 (W D X : F.Carrier) :
    F.add (F.add W (F.mul D X)) (F.mul (F.neg D) X) = W := by
  rw [F.add_assoc, F.mul_comm D X, F.mul_comm (F.neg D) X, ← F.left_distrib, F.add_neg,
    mul_zero', add_zero']

def ev (n : Nat) (t : Nat) : Fin n → F.Carrier := fun s => if s.val = t then F.one else F.zero

def ext' {n : Nat} (u : Fin n → F.Carrier) (j : Nat) : F.Carrier :=
  if h : j < n then u ⟨j, h⟩ else F.zero

theorem ext'_val {n : Nat} (u : Fin n → F.Carrier) (t : Fin n) : ext' F u t.val = u t := by
  unfold ext'
  rw [dif_pos t.isLt]

theorem flc_zero {n : Nat} (g : Nat → Nat) (s : Fin n) :
    ∀ (k : Nat) (c : Fin k → F.Carrier), (∀ i, i < k → g i ≠ s.val) →
      finLinComb F c (fun i => ev F n (g i.val)) s = F.zero := by
  intro k
  induction k with
  | zero => intro c _; rfl
  | succ k ih =>
    intro c h
    show F.add (finLinComb F (fun i => c i.castSucc) (fun i => ev F n (g i.val)) s)
      (F.mul (c ⟨k, Nat.lt_succ_self k⟩) (ev F n (g k) s)) = F.zero
    rw [ih _ (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    have : ev F n (g k) s = F.zero := by
      show (if s.val = g k then F.one else F.zero) = F.zero
      exact if_neg (fun e => h k (Nat.lt_succ_self k) e.symm)
    rw [this, mul_zero', F.zero_add]

theorem flc_one {n : Nat} (g : Nat → Nat) (s : Fin n) :
    ∀ (k : Nat) (c : Fin k → F.Carrier) (i : Nat) (hi : i < k), g i = s.val →
      (∀ j, j < k → g j = s.val → j = i) →
      finLinComb F c (fun i => ev F n (g i.val)) s = c ⟨i, hi⟩ := by
  intro k
  induction k with
  | zero => intro c i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro c i hi hgi huniq
    show F.add (finLinComb F (fun i => c i.castSucc) (fun i => ev F n (g i.val)) s)
      (F.mul (c ⟨k, Nat.lt_succ_self k⟩) (ev F n (g k) s)) = c ⟨i, hi⟩
    by_cases hik : i = k
    · rw [flc_zero F g s k _ (fun j hj e => absurd (huniq j (Nat.lt_succ_of_lt hj) e) (by omega))]
      have : ev F n (g k) s = F.one := by
        show (if s.val = g k then F.one else F.zero) = F.one
        exact if_pos (by rw [← hik]; exact hgi.symm)
      rw [this, mul_one', F.zero_add]
      exact congrArg c (Fin.ext hik.symm)
    · have hik' : i < k := by omega
      rw [ih (fun i => c i.castSucc) i hik' hgi (fun j hj e => huniq j (Nat.lt_succ_of_lt hj) e)]
      have : ev F n (g k) s = F.zero := by
        show (if s.val = g k then F.one else F.zero) = F.zero
        exact if_neg (fun e => hik (huniq k (Nat.lt_succ_self k) e.symm).symm)
      rw [this, mul_zero', add_zero']
      all_goals rfl

def boxSub (n : Nat) (S : Nat → Prop) : Subspace F n where
  mem := fun v => ∀ t : Fin n, ¬ S t.val → v t = F.zero
  zero_mem := fun _ _ => rfl
  add_mem := by
    intro u v hu hv t ht
    show F.add (u t) (v t) = F.zero
    rw [hu t ht, hv t ht, F.zero_add]
  smul_mem := by
    intro c v hv t ht
    show F.mul c (v t) = F.zero
    rw [hv t ht, mul_zero']

def boxFlag {n : Nat} (N : (Fin n → F.Carrier) → (Fin n → F.Carrier))
    (S : Nat → Nat → Prop) (g : Nat → Nat → Nat)
    (h0 : ∀ t, ¬ S 0 t) (htop : ∀ t, t < n → S n t)
    (hmono : ∀ m, m < n → ∀ t, S m t → S (m+1) t)
    (hst : ∀ k, k < n → ∀ v : Fin n → F.Carrier, (∀ t : Fin n, ¬ S (k+1) t.val → v t = F.zero) →
       ∀ t : Fin n, ¬ S k t.val → N v t = F.zero)
    (hg_lt : ∀ m, m ≤ n → ∀ i, i < m → g m i < n)
    (hg_S : ∀ m, m ≤ n → ∀ i, i < m → S m (g m i))
    (hg_inj : ∀ m, m ≤ n → ∀ i j, i < m → j < m → g m i = g m j → i = j)
    (hg_surj : ∀ m, m ≤ n → ∀ t, t < n → S m t → ∃ i, i < m ∧ g m i = t) :
    CompleteSpringerFlag F N where
  space := fun m => boxSub F n (S m.val)
  bot := by
    intro v hv; funext t; exact hv t (h0 t.val)
  top := by
    intro v t ht; exact absurd (htop t.val t.isLt) ht
  mono := by
    intro k hk v hv t ht; exact hv t (fun h => ht (hmono k hk t.val h))
  n_stable := by
    intro k hk v hv; exact hst k hk v hv
  has_basis := by
    intro k hk
    refine ⟨fun i => ev F n (g k i.val), ?_, ?_⟩
    · intro c hc i
      have := flc_one F (g k) ⟨g k i.val, hg_lt k hk i.val i.isLt⟩ k c i.val i.isLt rfl
        (fun j hj e => hg_inj k hk j i.val hj i.isLt e)
      rw [hc] at this
      exact this.symm
    · intro v
      constructor
      · intro hv
        refine ⟨fun i => v ⟨g k i.val, hg_lt k hk i.val i.isLt⟩, ?_⟩
        funext s
        by_cases hs : S k s.val
        · obtain ⟨i, hi, hgi⟩ := hg_surj k hk s.val s.isLt hs
          rw [flc_one F (g k) s k _ i hi hgi (fun j hj e => hg_inj k hk j i hj hi (e.trans hgi.symm))]
          exact congrArg v (Fin.ext hgi)
        · rw [flc_zero F (g k) s k _ (fun i hi e => hs (by rw [← e]; exact hg_S k hk i hi))]
          exact (hv s hs).symm
      · rintro ⟨c, rfl⟩ t ht
        exact flc_zero F (g k) t k c (fun i hi e => ht (by rw [← e]; exact hg_S k hk i hi))

theorem hook_iter (a b : Nat) (u : Fin (a+b) → F.Carrier) :
    ∀ (q : Nat) (t : Fin (a+b)), iterN (hookN F a b) (q+1) u t =
      if t.val + (q+1) < a then ext' F u (t.val + (q+1)) else F.zero := by
  intro q
  induction q with
  | zero =>
    intro t
    show hookN F a b u t = _
    simp only [hookN]
    split <;> (try split) <;> (try (unfold ext'; split)) <;> first | rfl | (exfalso; omega)
  | succ q ih =>
    intro t
    show hookN F a b (iterN (hookN F a b) (q+1) u) t = _
    simp only [hookN]
    split
    · rw [ih]
      dsimp only
      split <;> (try split) <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega)
    · split
      · exfalso; omega
      · rfl

theorem two_iter (k : Nat) (u : Fin (2*k) → F.Carrier) :
    ∀ (q : Nat) (t : Fin (2*k)), iterN (twoRowN F k) q u t =
      if t.val + 2*q < 2*k then ext' F u (t.val + 2*q) else F.zero := by
  intro q
  induction q with
  | zero =>
    intro t
    have := t.isLt
    show u t = _
    split
    · unfold ext'
      split
      · rfl
      · exfalso; omega
    · exfalso; omega
  | succ q ih =>
    intro t
    show twoRowN F k (iterN (twoRowN F k) q u) t = _
    simp only [twoRowN]
    split
    · rw [ih]
      dsimp only
      split <;> (try split) <;> first | rfl | (exfalso; omega) | (congr 1 <;> omega)
    · split
      · exfalso; omega
      · rfl

theorem hookN_zero (a b : Nat) : hookN F a b (vecZero F (a+b)) = vecZero F (a+b) := by
  funext t
  simp only [hookN]
  split <;> rfl

theorem iter_add {α : Type} (N : α → α) (v : α) :
    ∀ q r, iterN N q (iterN N r v) = iterN N (q + r) v := by
  intro q r
  induction q with
  | zero => rw [Nat.zero_add]; rfl
  | succ q ih =>
    rw [Nat.succ_add]
    show N (iterN N q (iterN N r v)) = N (iterN N (q + r) v)
    rw [ih]

theorem ext'_ev (n i j : Nat) (hj : j < n) (hij : j = i) : ext' F (ev F n i) j = F.one := by
  unfold ext' ev
  rw [dif_pos hj]
  exact if_pos hij

section FlagLemmas
variable {n : Nat} {N : (Fin n → F.Carrier) → (Fin n → F.Carrier)}

theorem memc (fl : CompleteSpringerFlag F N) {m m' : Nat} (h : m < n+1) (h' : m' < n+1)
    (e : m = m') (v : Fin n → F.Carrier) :
    (fl.space ⟨m, h⟩).mem v → (fl.space ⟨m', h'⟩).mem v := by
  subst e; exact id

theorem mono_le (fl : CompleteSpringerFlag F N) {m m' : Nat} (h : m < n+1) (h' : m' < n+1)
    (hle : m ≤ m') (v : Fin n → F.Carrier) (hv : (fl.space ⟨m, h⟩).mem v) :
    (fl.space ⟨m', h'⟩).mem v := by
  induction m' with
  | zero => exact memc F fl h h' (by omega) v hv
  | succ m' ih =>
    by_cases hm : m = m' + 1
    · exact memc F fl h h' hm v hv
    · exact fl.mono m' (by omega) v (ih (by omega) (by omega))

theorem stab1 (fl : CompleteSpringerFlag F N) (hN : N (vecZero F n) = vecZero F n)
    {m : Nat} (h : m < n+1) (h' : m - 1 < n+1) (v : Fin n → F.Carrier)
    (hv : (fl.space ⟨m, h⟩).mem v) : (fl.space ⟨m - 1, h'⟩).mem (N v) := by
  cases m with
  | zero =>
    have := fl.bot v hv
    rw [this, hN]; exact (fl.space _).zero_mem
  | succ m => exact memc F fl _ h' (by omega) _ (fl.n_stable m (by omega) v hv)

theorem stabIter (fl : CompleteSpringerFlag F N) (hN : N (vecZero F n) = vecZero F n)
    {m : Nat} (h : m < n+1) (v : Fin n → F.Carrier) (hv : (fl.space ⟨m, h⟩).mem v) :
    ∀ s (hs : m - s < n+1), (fl.space ⟨m - s, hs⟩).mem (iterN N s v) := by
  intro s
  induction s with
  | zero => intro hs; exact memc F fl h hs (by omega) v hv
  | succ s ih =>
    intro hs
    exact memc F fl (by omega) hs (by omega) _ (stab1 F fl hN (by omega) (by omega) _ (ih (by omega)))

end FlagLemmas

theorem part1 (a b : Nat) (_ha : 1 ≤ a) (T : HookSYT a b)
    (fl : CompleteSpringerFlag F (hookN F a b))
    (hs : InHookStratum T fl) : InHookComponent T fl := by
  obtain ⟨h1, hL, v, hv, hne⟩ := hs
  refine ⟨h1, ?_⟩
  intro r hr1 hra hsub w hw
  obtain ⟨u, hu⟩ := hw
  subst hu
  have e : a - 1 = (a - 2) + 1 := by omega
  rw [e] at hne
  have hp : ext' F v (a-1) ≠ F.zero := by
    intro hz; apply hne
    funext t
    rw [hook_iter]
    split
    · have e3 : t.val + (a - 2 + 1) = a - 1 := by omega
      rw [e3]; exact hz
    · rfl
  have key : ∀ j, j ≤ a - r → ∀ w : Fin (a+b) → F.Carrier,
      (∀ t : Fin (a+b), j ≤ t.val → w t = F.zero) →
      (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).mem w := by
    intro j
    induction j with
    | zero =>
      intro _ w hw
      have : w = vecZero F (a+b) := funext (fun t => hw t (Nat.zero_le _))
      rw [this]; exact (fl.space _).zero_mem
    | succ j ih =>
      intro hj w hw
      have hx : (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).mem
          (iterN (hookN F a b) ((a - 2 - j) + 1) v) := by
        have := stabIter F fl (hookN_zero F a b) (Nat.lt_succ_of_le hL) v hv ((a-2-j)+1) (by omega)
        exact mono_le F fl _ _ (by omega) _ this
      have hxf := hook_iter F a b v (a - 2 - j)
      have hw' : (fl.space ⟨hookLastRow T - r, Nat.lt_succ_of_le hsub⟩).mem
          (vecAdd F w (vecSmul F (F.mul (F.neg (ext' F w j)) (F.inv (ext' F v (a-1))))
            (iterN (hookN F a b) ((a - 2 - j) + 1) v))) := by
        apply ih (by omega)
        intro t ht
        show F.add (w t) (F.mul (F.mul (F.neg (ext' F w j)) (F.inv (ext' F v (a-1))))
          (iterN (hookN F a b) ((a - 2 - j) + 1) v t)) = F.zero
        rw [hxf]
        split
        · by_cases htj : t.val = j
          · have e1 : t.val + (a-2-j+1) = a - 1 := by omega
            rw [e1]
            have e2 : w t = ext' F w j := by rw [← htj, ext'_val]
            rw [e2]
            exact cancel1 F _ _ hp
          · exfalso; omega
        · rw [hw t (by omega), mul_zero', F.zero_add]
      have hrec : w = vecAdd F (vecAdd F w (vecSmul F (F.mul (F.neg (ext' F w j)) (F.inv (ext' F v (a-1))))
            (iterN (hookN F a b) ((a - 2 - j) + 1) v)))
          (vecSmul F (F.neg (F.mul (F.neg (ext' F w j)) (F.inv (ext' F v (a-1)))))
            (iterN (hookN F a b) ((a - 2 - j) + 1) v)) :=
        funext (fun t => (cancel2 F _ _ _).symm)
      rw [hrec]
      exact (fl.space _).add_mem hw' ((fl.space _).smul_mem _ hx)
  apply key (a - r) (Nat.le_refl _)
  intro t ht
  have e4 : r = (r - 1) + 1 := by omega
  rw [e4, hook_iter]
  split
  · exfalso; omega
  · rfl

section Hook
variable {a b : Nat}

def rcN (T : HookSYT a b) (m : Nat) : Nat :=
  if h : m < a + b + 1 then T.rowCount ⟨m, h⟩ else a

theorem rc_eq (T : HookSYT a b) (m : Nat) (h : m < a + b + 1) : T.rowCount ⟨m, h⟩ = rcN T m := by
  unfold rcN; rw [dif_pos h]

theorem rc_zero (T : HookSYT a b) : rcN T 0 = 0 := by
  rw [← rc_eq T 0 (Nat.zero_lt_succ _)]; exact T.zero_val

theorem rc_top (T : HookSYT a b) : rcN T (a+b) = a := by
  rw [← rc_eq T (a+b) (Nat.lt_succ_self _)]; exact T.top_val

theorem rc_step (T : HookSYT a b) (m : Nat) (hm : m < a + b) :
    rcN T (m+1) = rcN T m ∨ rcN T (m+1) = rcN T m + 1 := by
  rw [← rc_eq T (m+1) (Nat.succ_lt_succ hm), ← rc_eq T m (Nat.lt_succ_of_lt hm)]
  exact T.step m hm

theorem rc_col (T : HookSYT a b) (m : Nat) (hm : m ≤ a + b) : m ≤ rcN T m + b := by
  rw [← rc_eq T m (Nat.lt_succ_of_le hm)]; exact T.col_bound m hm

theorem rc_le_m (T : HookSYT a b) : ∀ m, m ≤ a + b → rcN T m ≤ m := by
  intro m
  induction m with
  | zero => intro _; rw [rc_zero]; exact Nat.le_refl 0
  | succ m ih =>
    intro hm
    have := rc_step T m (by omega)
    have := ih (by omega)
    omega

theorem rc_mono (T : HookSYT a b) (m : Nat) : ∀ m', m ≤ m' → m' ≤ a + b → rcN T m ≤ rcN T m' := by
  intro m'
  induction m' with
  | zero => intro h _; have : m = 0 := by omega
            rw [this]; exact Nat.le_refl _
  | succ m' ih =>
    intro h1 h2
    by_cases hm : m = m' + 1
    · rw [hm]; exact Nat.le_refl _
    · have := ih (by omega) (by omega)
      have := rc_step T m' (by omega)
      omega

theorem rc_le_a (T : HookSYT a b) (m : Nat) (hm : m ≤ a + b) : rcN T m ≤ a := by
  have := rc_mono T m (a+b) hm (Nat.le_refl _)
  rw [rc_top] at this; exact this

theorem aux_le (T : HookSYT a b) : ∀ m, hookLastRowAux T m ≤ m := by
  intro m
  induction m with
  | zero => simp only [hookLastRowAux]; exact Nat.le_refl 0
  | succ m ih =>
    simp only [hookLastRowAux]
    split
    · split <;> omega
    · omega

theorem last_le (T : HookSYT a b) : hookLastRow T ≤ a + b := aux_le T (a+b)

/-- the min count -/
def cc (T1 T2 : HookSYT a b) (m : Nat) : Nat := min (rcN T1 m) (rcN T2 m)

theorem cc_spec (T1 T2 : HookSYT a b) (m : Nat) :
    cc T1 T2 m ≤ rcN T1 m ∧ cc T1 T2 m ≤ rcN T2 m ∧ (cc T1 T2 m = rcN T1 m ∨ cc T1 T2 m = rcN T2 m) := by
  unfold cc; omega

def hS (T1 T2 : HookSYT a b) (m t : Nat) : Prop :=
  (t < a ∧ t < cc T1 T2 m) ∨ (a ≤ t ∧ t < a + (m - cc T1 T2 m))

def hg (T1 T2 : HookSYT a b) (m i : Nat) : Nat :=
  if i < cc T1 T2 m then i else a + (i - cc T1 T2 m)

end Hook

theorem hook_cc_facts {a b : Nat} (T1 T2 : HookSYT a b) (m : Nat) (hm : m ≤ a + b) :
    cc T1 T2 m ≤ a ∧ cc T1 T2 m ≤ m ∧ m ≤ cc T1 T2 m + b := by
  have := cc_spec T1 T2 m
  have := rc_le_a T1 m hm
  have := rc_le_a T2 m hm
  have := rc_le_m T1 m hm
  have := rc_le_m T2 m hm
  have := rc_col T1 m hm
  have := rc_col T2 m hm
  omega

def hookFlag (a b : Nat) (T1 T2 : HookSYT a b) : CompleteSpringerFlag F (hookN F a b) :=
  boxFlag F (hookN F a b) (hS T1 T2) (hg T1 T2)
    (by intro t; have := cc_spec T1 T2 0; unfold hS; rw [rc_zero, rc_zero] at this; omega)
    (by intro t ht; have := cc_spec T1 T2 (a+b); unfold hS; rw [rc_top, rc_top] at this; omega)
    (by
      intro m hm t
      have := cc_spec T1 T2 m
      have := cc_spec T1 T2 (m+1)
      unfold hS
      have := rc_step T1 m hm
      have := rc_step T2 m hm
      omega)
    (by
      intro k hk v hv t ht
      show (if h : t.val + 1 < a then v ⟨t.val + 1, _⟩ else F.zero) = F.zero
      split
      · apply hv
        show ¬ hS T1 T2 (k+1) (t.val + 1)
        have ht' : ¬ hS T1 T2 k t.val := ht
        have := cc_spec T1 T2 k
        have := cc_spec T1 T2 (k+1)
        unfold hS at ht' ⊢
        have := rc_step T1 k hk
        have := rc_step T2 k hk
        omega
      · rfl)
    (by
      intro m hm i hi
      have := hook_cc_facts T1 T2 m hm
      unfold hg; split <;> omega)
    (by
      intro m hm i hi
      have := hook_cc_facts T1 T2 m hm
      unfold hg hS; split <;> omega)
    (by
      intro m hm i j hi hj
      have := hook_cc_facts T1 T2 m hm
      unfold hg; split <;> split <;> omega)
    (by
      intro m hm t ht hS'
      have := hook_cc_facts T1 T2 m hm
      unfold hS at hS'
      rcases hS' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨t, by omega, by unfold hg; rw [if_pos h2]⟩
      · refine ⟨cc T1 T2 m + (t - a), by omega, ?_⟩
        unfold hg
        rw [if_neg (by omega)]
        omega)

theorem cc_mono {a b : Nat} (T1 T2 : HookSYT a b) (m m' : Nat) (h : m ≤ m') (h' : m' ≤ a + b) :
    cc T1 T2 m ≤ cc T1 T2 m' := by
  have := cc_spec T1 T2 m
  have := cc_spec T1 T2 m'
  have := rc_mono T1 m m' h h'
  have := rc_mono T2 m m' h h'
  omega

theorem rc_one {a b : Nat} (ha : 1 ≤ a) (T : HookSYT a b) : rcN T 1 = 1 := by
  rw [← rc_eq T 1 (by omega)]; exact T.first_in_row (by omega)

theorem hookFlag_comp (a b : Nat) (ha : 1 ≤ a) (T1 T2 : HookSYT a b) (hc : HookInterCrit T1 T2)
    (T : HookSYT a b) (hT : T = T1 ∨ T = T2) :
    InHookComponent T (hookFlag F a b T1 T2) := by
  constructor
  · intro m hm v hv
    funext t
    have hcs := cc_spec T1 T2 m
    have hcf := hook_cc_facts T1 T2 m hm
    cases hq : T.rowCount ⟨m, Nat.lt_succ_of_le hm⟩ with
    | zero =>
      show v t = F.zero
      apply hv
      show ¬ hS T1 T2 m t.val
      unfold hS
      have : rcN T m = 0 := by rw [← rc_eq]; exact hq
      have : cc T1 T2 m = 0 := by
        rcases hT with rfl | rfl <;> omega
      have hm0 : m = 0 := by
        by_cases hm1 : 1 ≤ m
        · have := rc_mono T 1 m hm1 hm
          rw [rc_one ha] at this
          omega
        · omega
      omega
    | succ q =>
      rw [hook_iter]
      split
      · rename_i hlt
        unfold ext'
        rw [dif_pos (by omega)]
        apply hv
        show ¬ hS T1 T2 m (t.val + (q + 1))
        unfold hS
        have : rcN T m = q + 1 := by rw [← rc_eq]; exact hq
        have : cc T1 T2 m ≤ q + 1 := by
          rcases hT with rfl | rfl <;> omega
        omega
      · rfl
  · intro r hr1 hra hsub w hw t ht0
    have ht : ¬ hS T1 T2 (hookLastRow T - r) t.val := ht0
    obtain ⟨u, rfl⟩ := hw
    have e4 : r = (r - 1) + 1 := by omega
    rw [e4, hook_iter]
    split
    · exfalso
      have hL1 := last_le T1
      have hL2 := last_le T2
      have hcr := hc r hr1 hra
      dsimp only at hcr
      have hcr2 := hcr (by omega)
      rw [rc_eq, rc_eq] at hcr2
      have hmon := cc_mono T1 T2 (min (hookLastRow T1) (hookLastRow T2) - r) (hookLastRow T - r)
        (by rcases hT with rfl | rfl <;> omega) (by rcases hT with rfl | rfl <;> omega)
      have hcf := hook_cc_facts T1 T2 (hookLastRow T - r) hsub
      have hcs1 := cc_spec T1 T2 (min (hookLastRow T1) (hookLastRow T2) - r)
      unfold hS at ht
      omega
    · rfl

theorem part2_fwd (a b : Nat) (ha : 1 ≤ a) (T1 T2 : HookSYT a b)
    (fl : CompleteSpringerFlag F (hookN F a b))
    (hc1 : InHookComponent T1 fl) (hc2 : InHookComponent T2 fl) : HookInterCrit T1 T2 := by
  intro r hr1 hra
  dsimp only
  intro hL
  have hL1 := last_le T1
  have hL2 := last_le T2
  let E := iterN (hookN F a b) r (ev F (a+b) (a-1))
  have hE1 := hc1.2 r hr1 hra (by omega) E ⟨_, rfl⟩
  have hE2 := hc2.2 r hr1 hra (by omega) E ⟨_, rfl⟩
  have hE : (fl.space ⟨min (hookLastRow T1) (hookLastRow T2) - r, Nat.lt_succ_of_le hL⟩).mem E := by
    by_cases hle : hookLastRow T1 ≤ hookLastRow T2
    · exact memc F fl _ _ (by omega) _ hE1
    · exact memc F fl _ _ (by omega) _ hE2
  -- nonvanishing
  have nz : ∀ p, p < a → iterN (hookN F a b) p (ev F (a+b) (a-1)) ≠ vecZero F (a+b) := by
    intro p hp hz
    have := congrFun hz ⟨a - 1 - p, by omega⟩
    cases p with
    | zero =>
      have h2 : ext' F (ev F (a+b) (a-1)) (a - 1 - 0) = F.one := ext'_ev F _ _ _ (by omega) (by omega)
      have h3 : ext' F (ev F (a+b) (a-1)) (a-1-0) = ev F (a+b) (a-1) ⟨a-1-0, by omega⟩ :=
        ext'_val F _ ⟨a-1-0, by omega⟩
      have h4 : F.one = F.zero := h2.symm.trans (h3.trans this)
      exact F.zero_ne_one h4.symm
    | succ p =>
      rw [hook_iter] at this
      dsimp only at this
      split at this
      · have h2 := ext'_ev F (a+b) (a-1) (a - 1 - (p+1) + (p+1)) (by omega) (by omega)
        rw [h2] at this
        exact F.zero_ne_one this.symm
      · omega
  have key : ∀ q, iterN (hookN F a b) q E = vecZero F (a+b) → a ≤ r + q := by
    intro q hq
    rw [iter_add] at hq
    by_cases hlt : a ≤ r + q
    · exact hlt
    · exact absurd hq (nz (q + r) (by omega))
  have k1 := key _ (hc1.1 _ hL E hE)
  have k2 := key _ (hc2.1 _ hL E hE)
  omega

theorem part2_bwd (a b : Nat) (ha : 1 ≤ a) (T1 T2 : HookSYT a b) (hc : HookInterCrit T1 T2) :
    ∃ fl : CompleteSpringerFlag F (hookN F a b), InHookComponent T1 fl ∧ InHookComponent T2 fl :=
  ⟨hookFlag F a b T1 T2, hookFlag_comp F a b ha T1 T2 hc T1 (Or.inl rfl),
    hookFlag_comp F a b ha T1 T2 hc T2 (Or.inr rfl)⟩

def twoFlag (k : Nat) : CompleteSpringerFlag F (twoRowN F k) :=
  boxFlag F (twoRowN F k) (fun m t => t < m) (fun _ i => i)
    (by intro t; omega)
    (by intro t ht; exact ht)
    (by intro m _ t h; omega)
    (by
      intro j hj v hv t ht
      show (if h : t.val + 2 < 2 * k then v ⟨t.val + 2, h⟩ else F.zero) = F.zero
      split
      · apply hv; show ¬ (t.val + 2 < j + 1); omega
      · rfl)
    (by intro m hm i hi; omega)
    (by intro m hm i hi; exact hi)
    (by intro m hm i j _ _ h; exact h)
    (by intro m hm t _ h; exact ⟨t, h, rfl⟩)

theorem part4 (k : Nat) : ∀ (cups : List (Cup k)), InTwoRowComponent cups (twoFlag F k) := by
  intro cups c _ v hv t ht
  have hodd := c.odd_diff
  have hlr := c.lt_lr
  rw [two_iter]
  split
  · unfold ext'
    rw [dif_pos (by omega)]
    apply hv
    show ¬ (t.val + 2 * ((c.right - c.left + 1) / 2) < c.right + 1)
    have : ¬ (t.val < c.left) := ht
    omega
  · rfl

end Alg

def T31a : HookSYT 3 1 where
  rowCount := fun m => match m.val with
    | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | _ => 3
  zero_val := rfl
  top_val := rfl
  first_in_row := fun _ => rfl
  step := by
    intro m hm
    match m, hm with
    | 0, _ => exact Or.inr rfl
    | 1, _ => exact Or.inl rfl
    | 2, _ => exact Or.inr rfl
    | 3, _ => exact Or.inr rfl
  col_bound := by
    intro m hm
    match m, hm with
    | 0, _ => exact Nat.le_of_ble_eq_true rfl
    | 1, _ => exact Nat.le_of_ble_eq_true rfl
    | 2, _ => exact Nat.le_of_ble_eq_true rfl
    | 3, _ => exact Nat.le_of_ble_eq_true rfl
    | 4, _ => exact Nat.le_of_ble_eq_true rfl

def T31b : HookSYT 3 1 where
  rowCount := fun m => match m.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | _ => 3
  zero_val := rfl
  top_val := rfl
  first_in_row := fun _ => rfl
  step := by
    intro m hm
    match m, hm with
    | 0, _ => exact Or.inr rfl
    | 1, _ => exact Or.inr rfl
    | 2, _ => exact Or.inl rfl
    | 3, _ => exact Or.inr rfl
  col_bound := by
    intro m hm
    match m, hm with
    | 0, _ => exact Nat.le_of_ble_eq_true rfl
    | 1, _ => exact Nat.le_of_ble_eq_true rfl
    | 2, _ => exact Nat.le_of_ble_eq_true rfl
    | 3, _ => exact Nat.le_of_ble_eq_true rfl
    | 4, _ => exact Nat.le_of_ble_eq_true rfl

def T31c : HookSYT 3 1 where
  rowCount := fun m => match m.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => 3
  zero_val := rfl
  top_val := rfl
  first_in_row := fun _ => rfl
  step := by
    intro m hm
    match m, hm with
    | 0, _ => exact Or.inr rfl
    | 1, _ => exact Or.inr rfl
    | 2, _ => exact Or.inr rfl
    | 3, _ => exact Or.inl rfl
  col_bound := by
    intro m hm
    match m, hm with
    | 0, _ => exact Nat.le_of_ble_eq_true rfl
    | 1, _ => exact Nat.le_of_ble_eq_true rfl
    | 2, _ => exact Nat.le_of_ble_eq_true rfl
    | 3, _ => exact Nat.le_of_ble_eq_true rfl
    | 4, _ => exact Nat.le_of_ble_eq_true rfl

theorem crit_ab : HookInterCrit T31a T31b := by
  intro r h1 h2
  have : r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl <;> dsimp only <;> intro hL <;> exact Nat.le_of_ble_eq_true rfl

theorem crit_bc : HookInterCrit T31b T31c := by
  intro r h1 h2
  have : r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl <;> dsimp only <;> intro hL <;> exact Nat.le_of_ble_eq_true rfl

theorem crit_ac_false : ¬ HookInterCrit T31a T31c := by
  intro h
  have := h 1 (Nat.le_refl 1) (by decide) (by decide)
  revert this
  decide

end OMA.P_mo_331876

theorem OMA.solution : type_of% @OMA.S_mo_331876.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F a b ha T fl hs
    exact OMA.P_mo_331876.part1 F a b ha T fl hs
  · intro F a b ha T1 T2
    constructor
    · rintro ⟨fl, h1, h2⟩
      exact OMA.P_mo_331876.part2_fwd F a b ha T1 T2 fl h1 h2
    · intro hc
      exact OMA.P_mo_331876.part2_bwd F a b ha T1 T2 hc
  · refine ⟨OMA.P_mo_331876.T31a, OMA.P_mo_331876.T31b, OMA.P_mo_331876.T31c, ?_⟩
    intro F
    refine ⟨OMA.P_mo_331876.part2_bwd F 3 1 (by decide) _ _ OMA.P_mo_331876.crit_ab,
      OMA.P_mo_331876.part2_bwd F 3 1 (by decide) _ _ OMA.P_mo_331876.crit_bc, ?_⟩
    rintro ⟨fl, h1, h3⟩
    exact OMA.P_mo_331876.crit_ac_false
      (OMA.P_mo_331876.part2_fwd F 3 1 (by decide) _ _ fl h1 h3)
  · intro F k
    exact ⟨OMA.P_mo_331876.twoFlag F k, OMA.P_mo_331876.part4 F k⟩
