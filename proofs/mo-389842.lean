import OMAStatements.S_mo_389842

open OMA.S_mo_389842

namespace OMA.P_mo_389842

theorem bridge (P : Poset) (a : P.D) (φ : PosetInfFormula) :
    ∀ ρ : Nat → (lowerConePoset P a).D,
      (Sat (lowerConePoset P a) ρ φ ↔ PSat P a (fun i => (ρ i).1) (relativize φ)) := by
  induction φ with
  | eq i j =>
    intro ρ
    show ρ i = ρ j ↔ (ρ i).1 = (ρ j).1
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  | le i j => intro ρ; exact Iff.rfl
  | bot => intro ρ; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro ρ
    show (Sat (lowerConePoset P a) ρ φ → Sat (lowerConePoset P a) ρ ψ) ↔
      (PSat P a (fun i => (ρ i).1) (relativize φ) → PSat P a (fun i => (ρ i).1) (relativize ψ))
    rw [ihφ ρ, ihψ ρ]
  | bigConj f ih =>
    intro ρ
    show (∀ n, Sat (lowerConePoset P a) ρ (f n)) ↔
      (∀ n, PSat P a (fun i => (ρ i).1) (relativize (f n)))
    exact forall_congr' fun n => ih n ρ
  | all φ ih =>
    intro ρ
    show (∀ y : (lowerConePoset P a).D, Sat (lowerConePoset P a) (consEnv y ρ) φ) ↔
      (∀ x : P.D, P.le (consEnv x (fun i => (ρ i).1) 0) a →
        PSat P a (consEnv x (fun i => (ρ i).1)) (relativize φ))
    have e : ∀ y : (lowerConePoset P a).D,
        (fun i => (consEnv y ρ i).1) = consEnv y.1 (fun i => (ρ i).1) := by
      intro y; funext i; cases i <;> rfl
    constructor
    · intro h x hx
      have h' := (ih (consEnv ⟨x, hx⟩ ρ)).1 (h ⟨x, hx⟩)
      exact Eq.mp (congrArg (fun r => PSat P a r (relativize φ)) (e ⟨x, hx⟩)) h'
    · intro h y
      apply (ih (consEnv y ρ)).2
      rw [e]
      exact h y.1 y.2

theorem sat_congr (M : Poset) (φ : PosetInfFormula) : ∀ (k : Nat) (ρ ρ' : Nat → M.D),
    ClosedAt k φ → (∀ i, i < k → ρ i = ρ' i) → (Sat M ρ φ ↔ Sat M ρ' φ) := by
  induction φ with
  | eq i j =>
    intro k ρ ρ' hc h
    have hc' : i < k ∧ j < k := hc
    show ρ i = ρ j ↔ ρ' i = ρ' j
    rw [h i hc'.1, h j hc'.2]
  | le i j =>
    intro k ρ ρ' hc h
    have hc' : i < k ∧ j < k := hc
    show M.le (ρ i) (ρ j) ↔ M.le (ρ' i) (ρ' j)
    rw [h i hc'.1, h j hc'.2]
  | bot => intro k ρ ρ' _ _; exact Iff.rfl
  | imp φ ψ ihφ ihψ =>
    intro k ρ ρ' hc h
    have hc' : ClosedAt k φ ∧ ClosedAt k ψ := hc
    show (Sat M ρ φ → Sat M ρ ψ) ↔ (Sat M ρ' φ → Sat M ρ' ψ)
    rw [ihφ k ρ ρ' hc'.1 h, ihψ k ρ ρ' hc'.2 h]
  | bigConj f ih =>
    intro k ρ ρ' hc h
    have hc' : ∀ n, ClosedAt k (f n) := hc
    show (∀ n, Sat M ρ (f n)) ↔ (∀ n, Sat M ρ' (f n))
    exact forall_congr' fun n => ih n k ρ ρ' (hc' n) h
  | all φ ih =>
    intro k ρ ρ' hc h
    have hc' : ClosedAt (k + 1) φ := hc
    show (∀ a, Sat M (consEnv a ρ) φ) ↔ (∀ a, Sat M (consEnv a ρ') φ)
    refine forall_congr' fun a => ih (k + 1) _ _ hc' ?_
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact h i (by omega)

def Rel (M N : Poset) (k : Nat) (ρM : Nat → M.D) (ρN : Nat → N.D) : Prop :=
  ∀ φ, ClosedAt k φ → (Sat M ρM φ ↔ Sat N ρN φ)

theorem forth (M N : Poset) (eN : Nat → N.D) (heN : ∀ y, ∃ n, eN n = y) (k : Nat)
    (ρM : Nat → M.D) (ρN : Nat → N.D) (h : Rel M N k ρM ρN) (a : M.D) :
    ∃ b, Rel M N (k + 1) (consEnv a ρM) (consEnv b ρN) := by
  apply Classical.byContradiction
  intro hne
  have hall : ∀ n, ∃ ψ, ClosedAt (k + 1) ψ ∧ Sat M (consEnv a ρM) ψ ∧
      ¬ Sat N (consEnv (eN n) ρN) ψ := by
    intro n
    apply Classical.byContradiction
    intro hn
    apply hne
    refine ⟨eN n, ?_⟩
    intro φ hc
    constructor
    · intro hM
      apply Classical.byContradiction
      intro hN
      exact hn ⟨φ, hc, hM, hN⟩
    · intro hN
      apply Classical.byContradiction
      intro hM
      exact hn ⟨PosetInfFormula.imp φ PosetInfFormula.bot, ⟨hc, trivial⟩, hM, fun h' => h' hN⟩
  let ψ : Nat → PosetInfFormula := fun n => Classical.choose (hall n)
  have hψ : ∀ n, ClosedAt (k + 1) (ψ n) ∧ Sat M (consEnv a ρM) (ψ n) ∧
      ¬ Sat N (consEnv (eN n) ρN) (ψ n) := fun n => Classical.choose_spec (hall n)
  let Φ : PosetInfFormula :=
    PosetInfFormula.imp
      (PosetInfFormula.all (PosetInfFormula.imp (PosetInfFormula.bigConj ψ) PosetInfFormula.bot))
      PosetInfFormula.bot
  have hcΦ : ClosedAt k Φ := ⟨⟨fun n => (hψ n).1, trivial⟩, trivial⟩
  have hMΦ : Sat M ρM Φ := fun hx => hx a (fun n => (hψ n).2.1)
  have hNΦ : Sat N ρN Φ := (h Φ hcΦ).1 hMΦ
  apply hNΦ
  intro y hy
  obtain ⟨n, rfl⟩ := heN y
  exact (hψ n).2.2 (hy n)

theorem rel_symm {M N : Poset} {k : Nat} {ρM : Nat → M.D} {ρN : Nat → N.D}
    (h : Rel M N k ρM ρN) : Rel N M k ρN ρM := fun φ hc => (h φ hc).symm

theorem scott (M N : Poset) (hM : IsCountable M.D) (hN : IsCountable N.D)
    (hE : PosetElemEquiv M N) : Nonempty (PosetIso M N) := by
  obtain ⟨eM, heM⟩ := hM
  obtain ⟨eN, heN⟩ := hN
  let S : Nat → Type := fun m => { p : (Nat → M.D) × (Nat → N.D) // Rel M N m p.1 p.2 }
  have hstep : ∀ m (p : S m), ∃ q : S (m + 1),
      q.1.1 = consEnv (q.1.1 0) p.1.1 ∧ q.1.2 = consEnv (q.1.2 0) p.1.2 ∧
      (m % 2 = 0 → q.1.1 0 = eM (m / 2)) ∧ (m % 2 = 1 → q.1.2 0 = eN (m / 2)) := by
    intro m p
    by_cases hm : m % 2 = 0
    · obtain ⟨b, hb⟩ := forth M N eN heN m p.1.1 p.1.2 p.2 (eM (m / 2))
      exact ⟨⟨(consEnv (eM (m / 2)) p.1.1, consEnv b p.1.2), hb⟩, rfl, rfl,
        fun _ => rfl, fun h => absurd h (by omega)⟩
    · obtain ⟨a, ha⟩ := forth N M eM heM m p.1.2 p.1.1 (rel_symm p.2) (eN (m / 2))
      exact ⟨⟨(consEnv a p.1.1, consEnv (eN (m / 2)) p.1.2), rel_symm ha⟩, rfl, rfl,
        fun h => absurd h hm, fun _ => rfl⟩
  let st : (m : Nat) → S m → S (m + 1) := fun m p => Classical.choose (hstep m p)
  have hst : ∀ m p, (st m p).1.1 = consEnv ((st m p).1.1 0) p.1.1 ∧
      (st m p).1.2 = consEnv ((st m p).1.2 0) p.1.2 ∧
      (m % 2 = 0 → (st m p).1.1 0 = eM (m / 2)) ∧ (m % 2 = 1 → (st m p).1.2 0 = eN (m / 2)) :=
    fun m p => Classical.choose_spec (hstep m p)
  let s0 : S 0 := ⟨(fun _ => eM 0, fun _ => eN 0), fun φ hc => hE φ hc _ _⟩
  let seq : (m : Nat) → S m := fun m => Nat.rec (motive := fun m => S m) s0 (fun m p => st m p) m
  have hseq : ∀ m, seq (m + 1) = st m (seq m) := fun m => rfl
  let X : Nat → Nat → M.D := fun m => (seq m).1.1
  let Y : Nat → Nat → N.D := fun m => (seq m).1.2
  have hrel : ∀ m, Rel M N m (X m) (Y m) := fun m => (seq m).2
  have hXs : ∀ m i, X (m + 1) (i + 1) = X m i := by
    intro m i
    show (seq (m + 1)).1.1 (i + 1) = (seq m).1.1 i
    rw [hseq, (hst m (seq m)).1]
    rfl
  have hYs : ∀ m i, Y (m + 1) (i + 1) = Y m i := by
    intro m i
    show (seq (m + 1)).1.2 (i + 1) = (seq m).1.2 i
    rw [hseq, (hst m (seq m)).2.1]
    rfl
  let xs : Nat → M.D := fun t => X (t + 1) 0
  let ys : Nat → N.D := fun t => Y (t + 1) 0
  have hXj : ∀ j t, X (t + 1 + j) j = xs t := by
    intro j
    induction j with
    | zero => intro t; rfl
    | succ j ih => intro t; exact (hXs (t + 1 + j) j).trans (ih t)
  have hYj : ∀ j t, Y (t + 1 + j) j = ys t := by
    intro j
    induction j with
    | zero => intro t; rfl
    | succ j ih => intro t; exact (hYs (t + 1 + j) j).trans (ih t)
  have hxe : ∀ n, xs (2 * n) = eM n := by
    intro n
    show (seq (2 * n + 1)).1.1 0 = eM n
    rw [hseq, (hst (2 * n) (seq (2 * n))).2.2.1 (by omega)]
    congr 1
    omega
  have hye : ∀ n, ys (2 * n + 1) = eN n := by
    intro n
    show (seq (2 * n + 1 + 1)).1.2 0 = eN n
    rw [hseq, (hst (2 * n + 1) (seq (2 * n + 1))).2.2.2 (by omega)]
    congr 1
    omega
  have key : ∀ t u, (M.le (xs t) (xs u) ↔ N.le (ys t) (ys u)) ∧ (xs t = xs u ↔ ys t = ys u) := by
    intro t u
    have e1 : u + 1 + t = t + 1 + u := by omega
    have hx1 := hXj u t
    have hx2 := hXj t u
    have hy1 := hYj u t
    have hy2 := hYj t u
    rw [e1] at hx2 hy2
    have hc : u < t + 1 + u ∧ t < t + 1 + u := ⟨by omega, by omega⟩
    have r1 := hrel (t + 1 + u) (PosetInfFormula.le u t) hc
    have r2 := hrel (t + 1 + u) (PosetInfFormula.eq u t) hc
    change M.le (X (t + 1 + u) u) (X (t + 1 + u) t) ↔ N.le (Y (t + 1 + u) u) (Y (t + 1 + u) t) at r1
    change X (t + 1 + u) u = X (t + 1 + u) t ↔ Y (t + 1 + u) u = Y (t + 1 + u) t at r2
    rw [hx1, hx2, hy1, hy2] at r1 r2
    exact ⟨r1, r2⟩
  let iM : M.D → Nat := fun a => Classical.choose (heM a)
  have hiM : ∀ a, eM (iM a) = a := fun a => Classical.choose_spec (heM a)
  let iN : N.D → Nat := fun b => Classical.choose (heN b)
  have hiN : ∀ b, eN (iN b) = b := fun b => Classical.choose_spec (heN b)
  have hxa : ∀ a, xs (2 * iM a) = a := fun a => (hxe _).trans (hiM a)
  have hyb : ∀ b, ys (2 * iN b + 1) = b := fun b => (hye _).trans (hiN b)
  refine ⟨{ toFun := fun a => ys (2 * iM a)
            invFun := fun b => xs (2 * iN b + 1)
            left_inv := ?_
            right_inv := ?_
            map_le := ?_ }⟩
  · intro a
    show xs (2 * iN (ys (2 * iM a)) + 1) = a
    have h1 : ys (2 * iN (ys (2 * iM a)) + 1) = ys (2 * iM a) := hyb _
    have h2 := (key (2 * iN (ys (2 * iM a)) + 1) (2 * iM a)).2.2 h1
    rw [h2, hxa]
  · intro b
    show ys (2 * iM (xs (2 * iN b + 1))) = b
    have h1 : xs (2 * iM (xs (2 * iN b + 1))) = xs (2 * iN b + 1) := hxa _
    have h2 := (key (2 * iM (xs (2 * iN b + 1))) (2 * iN b + 1)).2.1 h1
    rw [h2, hyb]
  · intro x y
    show M.le x y ↔ N.le (ys (2 * iM x)) (ys (2 * iM y))
    have := (key (2 * iM x) (2 * iM y)).1
    rw [hxa, hxa] at this
    exact this

theorem strong_iso (P : Poset) (c : P.D)
    (hcnt : ∀ a : P.D, IsCountable (lowerConePoset P a).D)
    (hc : IsStrongConeBase P c) (d : P.D) (hd : P.le c d) :
    Nonempty (PosetIso (lowerConePoset P c) (lowerConePoset P d)) := by
  apply scott _ _ (hcnt c) (hcnt d)
  intro φ hφ ρM ρN
  have h1 := sat_congr (lowerConePoset P c) φ 0 ρM (fun _ => (⟨c, P.le_refl c⟩ : (lowerConePoset P c).D)) hφ
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  have h2 := sat_congr (lowerConePoset P d) φ 0 ρN (fun _ => (⟨d, P.le_refl d⟩ : (lowerConePoset P d).D)) hφ
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  exact h1.trans ((bridge P c φ _).trans ((hc d hd (relativize φ)).trans
    ((bridge P d φ _).symm.trans h2.symm)))

theorem nat_no_iso (c : Nat)
    (f : PosetIso (lowerConePoset natPoset c) (lowerConePoset natPoset (c + 1))) : False := by
  have hmono : ∀ (y y' : (lowerConePoset natPoset (c + 1)).D),
      natPoset.le y.1 y'.1 → natPoset.le (f.invFun y).1 (f.invFun y').1 := by
    intro y y' h
    have := (f.map_le (f.invFun y) (f.invFun y')).2
    rw [f.right_inv, f.right_inv] at this
    exact this h
  have key : ∀ (x : Nat) (hx : x ≤ c + 1), x ≤ @id Nat (f.invFun ⟨x, hx⟩).1 := by
    intro x
    induction x with
    | zero => intro _; exact Nat.zero_le _
    | succ x ih =>
      intro hx
      have hx' : x ≤ c + 1 := Nat.le_of_succ_le hx
      have h1 := ih hx'
      have h2 : @id Nat (f.invFun ⟨x, hx'⟩).1 ≤ @id Nat (f.invFun ⟨x + 1, hx⟩).1 :=
        hmono ⟨x, hx'⟩ ⟨x + 1, hx⟩ (Nat.le_succ x)
      have h3 : @id Nat (f.invFun ⟨x, hx'⟩).1 ≠ @id Nat (f.invFun ⟨x + 1, hx⟩).1 := by
        intro heq
        have e : f.invFun ⟨x, hx'⟩ = f.invFun ⟨x + 1, hx⟩ := Subtype.ext heq
        have e2 := congrArg f.toFun e
        have e4 := (f.right_inv _).symm.trans (e2.trans (f.right_inv _))
        have e3 : x = x + 1 := congrArg Subtype.val e4
        omega
      omega
  have h1 := key (c + 1) (Nat.le_refl _)
  have h2 : @id Nat (f.invFun ⟨c + 1, Nat.le_refl _⟩).1 ≤ c := (f.invFun _).2
  omega

end OMA.P_mo_389842

open OMA.P_mo_389842
theorem OMA.solution : type_of% @OMA.S_mo_389842.main := by
  have p4 : ∀ (P : Poset),
      (∀ a : P.D, IsCountable (lowerConePoset P a).D) →
      (∀ c : P.D, ∃ d : P.D, P.le c d ∧
        ¬ Nonempty (PosetIso (lowerConePoset P c) (lowerConePoset P d))) →
      ¬ ∃ c : P.D, IsStrongConeBase P c := by
    intro P hcnt hobs ⟨c, hc⟩
    obtain ⟨d, hd, hni⟩ := hobs c
    exact hni (strong_iso P c hcnt hc d hd)
  have pnat : ∀ a : natPoset.D, IsCountable (lowerConePoset natPoset a).D := by
    intro a
    refine ⟨fun n => ⟨Nat.min n a, Nat.min_le_right n a⟩, fun x => ⟨x.1, ?_⟩⟩
    apply Subtype.ext
    exact Nat.min_eq_left x.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, pnat, ?_⟩
  · intro P S h
    let cn : Nat → P.base.D := fun n => Classical.choose (h n)
    have hcn : ∀ n d, P.base.le (cn n) d → S n d := fun n => Classical.choose_spec (h n)
    refine ⟨P.cbound cn, fun d hd n => hcn n d ?_⟩
    exact P.base.le_trans _ _ _ (P.le_cbound cn n) hd
  · intro P A h
    have h' : ∀ n, ∃ c : P.base.D, ∀ d e, P.base.le c d → P.base.le c e →
        (PSat P.base d (fun _ => d) (A n) ↔ PSat P.base e (fun _ => e) (A n)) := by
      intro n
      rcases h n with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨c, fun d e hd he => ⟨fun _ => hc e he, fun _ => hc d hd⟩⟩
      · exact ⟨c, fun d e hd he => ⟨fun x => absurd x (hc d hd), fun x => absurd x (hc e he)⟩⟩
    let cn : Nat → P.base.D := fun n => Classical.choose (h' n)
    have hcn := fun n => Classical.choose_spec (h' n)
    refine ⟨P.cbound cn, fun d hd n => ?_⟩
    have hle := P.le_cbound cn n
    exact hcn n _ _ hle (P.base.le_trans _ _ _ hle hd)
  · intro P a φ
    exact bridge P a φ _
  · exact scott
  · exact strong_iso
  · exact p4
  · constructor
    · intro n h
      exact h.elim
    · intro h
      exact h 0 rfl
  · apply p4 natPoset pnat
    intro c
    refine ⟨Nat.succ c, Nat.le_succ c, ?_⟩
    intro ⟨f⟩
    exact nat_no_iso c f
