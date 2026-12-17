import OMAStatements.S_mo_302977

open OMA.S_mo_302977

namespace OMA.P_mo_302977

theorem p1a (κ : Type) (A : Real → Prop) :
    IsKappaSuslin κ A ↔ ∃ F : Real → (Nat → κ) → Prop,
      IsClosedProd κ F ∧ ∀ x, A x ↔ ∃ f, F x f := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨fun x f => IsBranch T x f, ?_, fun x => hT x⟩
    intro x f h n
    obtain ⟨y, g, hyg, hb⟩ := h n
    have e : (fun i : Fin n => (x i.val, f i.val)) = (fun i : Fin n => (y i.val, g i.val)) := by
      funext i; rw [(hyg i).1, (hyg i).2]
    show T.mem n (fun i => (x i.val, f i.val))
    rw [e]; exact hb n
  · rintro ⟨F, hF, hA⟩
    refine ⟨⟨fun n s => ∃ (y : Real) (g : Nat → κ), (∀ i : Fin n, s i = (y i.val, g i.val)) ∧ F y g, ?_⟩, ?_⟩
    · rintro n s ⟨y, g, h1, h2⟩
      exact ⟨y, g, fun i => h1 (Fin.castSucc i), h2⟩
    · intro x
      rw [hA]
      constructor
      · rintro ⟨f, hf⟩
        exact ⟨f, fun n => ⟨x, f, fun i => rfl, hf⟩⟩
      · rintro ⟨f, hf⟩
        refine ⟨f, hF x f fun n => ?_⟩
        obtain ⟨y, g, h1, h2⟩ := hf n
        refine ⟨y, g, fun i => ?_, h2⟩
        obtain ⟨e1, e2⟩ := Prod.mk.inj (h1 i)
        exact ⟨e1.symm, e2.symm⟩

theorem p1b (κ μ : Type) (ι : κ → μ) (ρ : μ → κ) (hρ : ∀ a, ρ (ι a) = a)
    (A : Real → Prop) (hA : IsKappaSuslin κ A) : IsKappaSuslin μ A := by
  obtain ⟨T, hT⟩ := hA
  refine ⟨⟨fun n s => T.mem n (fun i => ((s i).1, ρ (s i).2)), fun n s h => T.prefix_closed n _ h⟩, fun x => ?_⟩
  rw [hT]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun k => ι (f k), fun n => ?_⟩
    show T.mem n (fun i => (x i.val, ρ (ι (f i.val))))
    simp only [hρ]; exact hf n
  · rintro ⟨g, hg⟩
    exact ⟨fun k => ρ (g k), fun n => hg n⟩

theorem p1c (κ1 κ2 : Type) (A B : Real → Prop) (hA : IsKappaSuslin κ1 A) (hB : IsKappaSuslin κ2 B) :
    IsKappaSuslin (κ1 × κ2) (fun x => A x ∧ B x) ∧
    IsKappaSuslin (Sum κ1 κ2) (fun x => A x ∨ B x) := by
  obtain ⟨T1, h1⟩ := hA
  obtain ⟨T2, h2⟩ := hB
  constructor
  · refine ⟨⟨fun n s => T1.mem n (fun i => ((s i).1, (s i).2.1)) ∧ T2.mem n (fun i => ((s i).1, (s i).2.2)),
      fun n s h => ⟨T1.prefix_closed n _ h.1, T2.prefix_closed n _ h.2⟩⟩, fun x => ?_⟩
    show (A x ∧ B x) ↔ _
    rw [h1 x, h2 x]
    constructor
    · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
      exact ⟨fun k => (f k, g k), fun n => ⟨hf n, hg n⟩⟩
    · rintro ⟨f, hf⟩
      exact ⟨⟨fun k => (f k).1, fun n => (hf n).1⟩, ⟨fun k => (f k).2, fun n => (hf n).2⟩⟩
  · refine ⟨⟨fun n s => (∃ t : Fin n → κ1, (∀ i, (s i).2 = Sum.inl (t i)) ∧ T1.mem n (fun i => ((s i).1, t i))) ∨
        (∃ t : Fin n → κ2, (∀ i, (s i).2 = Sum.inr (t i)) ∧ T2.mem n (fun i => ((s i).1, t i))), ?_⟩, fun x => ?_⟩
    · rintro n s (⟨t, ht, hm⟩ | ⟨t, ht, hm⟩)
      · exact Or.inl ⟨fun i => t (Fin.castSucc i), fun i => ht _, T1.prefix_closed n _ hm⟩
      · exact Or.inr ⟨fun i => t (Fin.castSucc i), fun i => ht _, T2.prefix_closed n _ hm⟩
    · show (A x ∨ B x) ↔ _
      rw [h1 x, h2 x]
      constructor
      · rintro (⟨f, hf⟩ | ⟨f, hf⟩)
        · exact ⟨fun k => Sum.inl (f k), fun n => Or.inl ⟨fun i => f i.val, fun i => rfl, hf n⟩⟩
        · exact ⟨fun k => Sum.inr (f k), fun n => Or.inr ⟨fun i => f i.val, fun i => rfl, hf n⟩⟩
      · rintro ⟨f, hf⟩
        cases h0 : f 0 with
        | inl a =>
          left
          refine ⟨fun k => Sum.elim id (fun _ => a) (f k), fun n => ?_⟩
          rcases hf (n+1) with ⟨t, ht, hm⟩ | ⟨t, ht, hm⟩
          · have e : ∀ i : Fin n, Sum.elim id (fun _ => a) (f i.val) = t (Fin.castSucc i) := by
              intro i
              have h' : f i.val = Sum.inl (t (Fin.castSucc i)) := ht (Fin.castSucc i)
              rw [h']; rfl
            show T1.mem n (fun i => (x i.val, Sum.elim id (fun _ => a) (f i.val)))
            simp only [e]
            exact T1.prefix_closed n _ hm
          · exfalso
            have h' : f 0 = Sum.inr (t ⟨0, Nat.succ_pos n⟩) := ht ⟨0, Nat.succ_pos n⟩
            rw [h0] at h'; cases h'
        | inr b =>
          right
          refine ⟨fun k => Sum.elim (fun _ => b) id (f k), fun n => ?_⟩
          rcases hf (n+1) with ⟨t, ht, hm⟩ | ⟨t, ht, hm⟩
          · exfalso
            have h' : f 0 = Sum.inl (t ⟨0, Nat.succ_pos n⟩) := ht ⟨0, Nat.succ_pos n⟩
            rw [h0] at h'; cases h'
          · have e : ∀ i : Fin n, Sum.elim (fun _ => b) id (f i.val) = t (Fin.castSucc i) := by
              intro i
              have h' : f i.val = Sum.inr (t (Fin.castSucc i)) := ht (Fin.castSucc i)
              rw [h']; rfl
            show T2.mem n (fun i => (x i.val, Sum.elim (fun _ => b) id (f i.val)))
            simp only [e]
            exact T2.prefix_closed n _ hm

theorem p1d (κ : Type) (A : Real → Prop) (hA : IsWellOrderedIndexed κ A) : IsKappaSuslin κ A := by
  obtain ⟨enum, he⟩ := hA
  refine ⟨⟨fun n s => ∃ α : κ, ∀ i : Fin n, s i = (enum α i.val, α),
    fun n s ⟨α, h⟩ => ⟨α, fun i => h _⟩⟩, fun x => ?_⟩
  rw [he]
  constructor
  · rintro ⟨α, rfl⟩
    exact ⟨fun _ => α, fun n => ⟨α, fun i => rfl⟩⟩
  · rintro ⟨f, hf⟩
    refine ⟨f 0, funext fun k => ?_⟩
    obtain ⟨α, h⟩ := hf (k+1)
    obtain ⟨hk1, _⟩ := Prod.mk.inj (h ⟨k, Nat.lt_succ_self k⟩)
    obtain ⟨_, h02⟩ := Prod.mk.inj (h ⟨0, Nat.succ_pos k⟩)
    have h02' : f 0 = α := h02
    have hk1' : x k = enum α k := hk1
    rw [h02', hk1']

theorem p1e (κ : Type) (h : ∃ enum : κ → Real, ∀ x : Real, ∃ α : κ, enum α = x) (A : Real → Prop) :
    IsKappaSuslin κ A := by
  obtain ⟨enum, he⟩ := h
  refine ⟨⟨fun n s => ∃ α : κ, A (enum α) ∧ ∀ i : Fin n, s i = (enum α i.val, α),
    fun n s ⟨α, hA, h⟩ => ⟨α, hA, fun i => h _⟩⟩, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨α, rfl⟩ := he x
    exact ⟨fun _ => α, fun n => ⟨α, hx, fun i => rfl⟩⟩
  · rintro ⟨f, hf⟩
    have key : ∀ k, x k = enum (f 0) k ∧ A (enum (f 0)) := by
      intro k
      obtain ⟨α, hA, h⟩ := hf (k+1)
      obtain ⟨hk1, _⟩ := Prod.mk.inj (h ⟨k, Nat.lt_succ_self k⟩)
      obtain ⟨_, h02⟩ := Prod.mk.inj (h ⟨0, Nat.succ_pos k⟩)
      have h02' : f 0 = α := h02
      rw [h02']; exact ⟨hk1, hA⟩
    have : x = enum (f 0) := funext fun k => (key k).1
    rw [this]; exact (key 0).2

theorem mk3 (P : ∀ n, (Fin n → Nat × Nat × Nat) → Prop)
    (hP : ∀ n s, P (n+1) s → P n (fun i => s (Fin.castSucc i))) :
    ∃ T : DecTree3, ∀ n s, T.mem n s = true ↔ P n s := by
  classical
  exact ⟨⟨fun n s => decide (P n s), fun n s h => decide_eq_true (hP n s (of_decide_eq_true h))⟩,
    fun n s => ⟨of_decide_eq_true, decide_eq_true⟩⟩

theorem p2a (A : Real → Prop) (hA : IsSigma11 A) : IsSigma12 A := by
  obtain ⟨T, hT⟩ := hA
  obtain ⟨T3, h3⟩ := mk3 (fun n s => ∀ (h0 : 0 < n) (h : (s ⟨0, h0⟩).2.2 ≤ n),
      T.mem (s ⟨0, h0⟩).2.2 (fun j => ((s ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩).1,
        (s ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩).2.1)) = false)
    (fun n s hs h0 h => hs (Nat.lt_succ_of_lt h0) (Nat.le_succ_of_le h))
  refine ⟨T3, fun x => ?_⟩
  rw [hT]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rintro ⟨z, hz⟩
    have h1 := (h3 _ _).1 (hz (z 0 + 1)) (Nat.succ_pos _) (Nat.le_succ _)
    have h2 : T.mem (z 0) (fun j => (x j.val, y j.val)) = false := h1
    rw [hy (z 0)] at h2
    cases h2
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    intro n
    apply Classical.byContradiction
    intro hn
    apply hy
    refine ⟨fun _ => n, fun m => (h3 _ _).2 (fun h0 h => ?_)⟩
    show T.mem n (fun j => (x j.val, y j.val)) = false
    simpa using hn

theorem p2b (A : Real → Prop) (hA : IsPi11 A) : IsSigma12 A := by
  obtain ⟨B, ⟨T, hT⟩, hAB⟩ := hA
  obtain ⟨T3, h3⟩ := mk3 (fun n s => T.mem n (fun i => ((s i).1, (s i).2.2)) = true)
    (fun n s hs => T.prefix_closed n _ hs)
  refine ⟨T3, fun x => ?_⟩
  rw [hAB, hT]
  constructor
  · intro h
    refine ⟨fun _ => 0, ?_⟩
    rintro ⟨z, hz⟩
    exact h ⟨z, fun n => (h3 _ _).1 (hz n)⟩
  · rintro ⟨y, hy⟩ ⟨z, hz⟩
    exact hy ⟨z, fun n => (h3 _ _).2 (hz n)⟩

/-! pairing -/

theorem tri (s : Nat) : (s+1)*(s+1+1)/2 = s*(s+1)/2 + (s+1) := by
  have h : (s+1)*(s+1+1) = s*(s+1) + 2*(s+1) := by
    rw [Nat.mul_comm (s+1) (s+1+1), Nat.add_mul (s+1) 1 (s+1), Nat.add_mul s 1 (s+1)]
    omega
  rw [h, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

theorem pair_succ_zero (b : Nat) : pair (b+1) 0 = pair 0 b + 1 := by
  unfold pair
  rw [Nat.zero_add]
  show (b+1)*(b+1+1)/2 + 0 = b*(b+1)/2 + b + 1
  rw [tri]; omega

theorem pair_swap (a b : Nat) : pair a (b+1) = pair (a+1) b + 1 := by
  unfold pair
  rw [show a + (b + 1) = a + 1 + b by omega]
  generalize (a + 1 + b) * (a + 1 + b + 1) / 2 = q
  omega

theorem unpair_succ_zero {n b : Nat} (h : unpair n = (0, b)) : unpair (n+1) = (b+1, 0) := by
  simp only [unpair, h]

theorem unpair_succ_succ {n a b : Nat} (h : unpair n = (a+1, b)) : unpair (n+1) = (a, b+1) := by
  simp only [unpair, h]

theorem pair_unpair : ∀ n, pair (unpair n).1 (unpair n).2 = n
  | 0 => rfl
  | n+1 => by
    have ih := pair_unpair n
    rcases h : unpair n with ⟨_ | a, b⟩
    · rw [unpair_succ_zero h, pair_succ_zero]
      have ih' : pair 0 b = n := by rw [h] at ih; exact ih
      omega
    · rw [unpair_succ_succ h]
      show pair a (b+1) = n + 1
      rw [pair_swap]
      have ih' : pair (a+1) b = n := by rw [h] at ih; exact ih
      omega

theorem unpair_surj_aux : ∀ s b, b ≤ s → ∃ m, unpair m = (s - b, b)
  | 0, 0, _ => ⟨0, rfl⟩
  | 0, b+1, h => absurd h (by omega)
  | s+1, 0, _ => by
    obtain ⟨m, hm⟩ := unpair_surj_aux s s (Nat.le_refl s)
    rw [Nat.sub_self] at hm
    exact ⟨m+1, unpair_succ_zero hm⟩
  | s+1, b+1, h => by
    obtain ⟨m, hm⟩ := unpair_surj_aux (s+1) b (by omega)
    have e : s + 1 - b = (s - b) + 1 := by omega
    rw [e] at hm
    refine ⟨m+1, ?_⟩
    rw [unpair_succ_succ hm]
    congr 1
    omega

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  obtain ⟨m, hm⟩ := unpair_surj_aux (a+b) b (by omega)
  rw [Nat.add_sub_cancel] at hm
  have h := pair_unpair m
  rw [hm] at h
  have h' : pair a b = m := h
  rw [h', hm]

theorem pair_inj {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have h1 := unpair_pair a b
  rw [h, unpair_pair] at h1
  obtain ⟨e1, e2⟩ := Prod.mk.inj h1
  exact ⟨e1.symm, e2.symm⟩

theorem snd_le_pair (a b : Nat) : b ≤ pair a b := by
  unfold pair; exact Nat.le_add_left _ _

theorem aux_codeSeq : ∀ (l : List Nat) (fuel : Nat), codeSeq l ≤ fuel → uncodeSeqAux fuel (codeSeq l) = l
  | [], fuel, _ => by cases fuel <;> rfl
  | x :: xs, fuel, h => by
    have hc : codeSeq (x :: xs) = pair x (codeSeq xs) + 1 := rfl
    have hp := snd_le_pair x (codeSeq xs)
    cases fuel with
    | zero => omega
    | succ f =>
      have h' : codeSeq xs ≤ f := by omega
      rw [hc]
      simp only [uncodeSeqAux, unpair_pair]
      rw [aux_codeSeq xs f h']

theorem uncodeSeq_codeSeq (l : List Nat) : uncodeSeq (codeSeq l) = l :=
  aux_codeSeq l _ (Nat.le_refl _)

theorem codeSeq_inj {l l' : List Nat} (h : codeSeq l = codeSeq l') : l = l' := by
  rw [← uncodeSeq_codeSeq l, h, uncodeSeq_codeSeq]

theorem codePrefix3_inj {k k' : Nat} {t : Fin k → Nat × Nat × Nat} {t' : Fin k' → Nat × Nat × Nat}
    (h : codePrefix3 k t = codePrefix3 k' t') :
    (⟨k, t⟩ : (n : Nat) × (Fin n → Nat × Nat × Nat)) = ⟨k', t'⟩ := by
  unfold codePrefix3 at h
  have h1 := codeSeq_inj h
  have hk : k = k' := by simpa using congrArg List.length h1
  subst hk
  suffices t = t' by rw [this]
  funext i
  have h3 : pair (t i).1 (pair (t i).2.1 (t i).2.2) = pair (t' i).1 (pair (t' i).2.1 (t' i).2.2) := by
    have := congrArg (fun l => l[i.val]?) h1
    simpa using this
  obtain ⟨e1, e2⟩ := pair_inj h3
  obtain ⟨e3, e4⟩ := pair_inj e2
  exact Prod.ext e1 (Prod.ext e3 e4)

theorem univ (A : Real → Prop) (hA : IsSigma12 A) : ∃ c : Real, ∀ x, A x ↔ univSigma12 c x := by
  classical
  obtain ⟨T, hT⟩ := hA
  obtain ⟨c, hc⟩ : ∃ c : Real, ∀ k t, c (codePrefix3 k t) = 0 ↔ T.mem k t = true := by
    refine ⟨fun m => if ∃ k t, codePrefix3 k t = m ∧ T.mem k t = false then 1 else 0, fun k t => ?_⟩
    dsimp only
    by_cases h : ∃ k' t', codePrefix3 k' t' = codePrefix3 k t ∧ T.mem k' t' = false
    · rw [if_pos h]
      obtain ⟨k', t', he, hm⟩ := h
      have h2 := codePrefix3_inj he
      cases h2
      simp [hm]
    · rw [if_neg h]
      simp only [true_iff]
      cases e : T.mem k t
      · exact absurd ⟨k, t, rfl, e⟩ h
      · rfl
  refine ⟨c, fun x => ?_⟩
  have hbr : ∀ y z, IsDecBranch3 (decTree3OfReal c) x y z ↔ IsDecBranch3 T x y z := by
    intro y z
    constructor
    · intro h n
      have h1 := List.all_eq_true.1 (h n) (Fin.last n) (List.mem_finRange _)
      exact (hc n _).1 (of_decide_eq_true h1)
    · intro h n
      exact List.all_eq_true.2 (fun k _ => decide_eq_true ((hc k.val _).2 (h k.val)))
  rw [hT]
  unfold univSigma12
  simp only [hbr]

theorem diag : ¬ IsSigma12 diagPi12 := by
  intro h
  obtain ⟨c, hc⟩ := univ _ h
  have h1 := hc c
  unfold diagPi12 at h1
  exact iff_not_self h1.symm

/-! WOrd -/

def Imm (p b : WOrd) : Prop := b = WOrd.succ p ∨ ∃ f n, b = WOrd.lim f ∧ p = f n

theorem lt_imm {a b : WOrd} (h : WOrdLt a b) : ∃ p, Imm p b ∧ (a = p ∨ WOrdLt a p) := by
  induction h with
  | step_succ a => exact ⟨a, Or.inl rfl, Or.inl rfl⟩
  | step_lim f n => exact ⟨f n, Or.inr ⟨f, n, rfl, rfl⟩, Or.inl rfl⟩
  | @trans a b c h1 h2 ih1 ih2 =>
    obtain ⟨p, hp, hb⟩ := ih2
    refine ⟨p, hp, Or.inr ?_⟩
    rcases hb with rfl | hb
    · exact h1
    · exact WOrdLt.trans h1 hb

theorem wf_WOrdLt : WellFounded WOrdLt := by
  have key : ∀ b, ∀ a, WOrdLt a b → Acc WOrdLt a := by
    intro b
    induction b with
    | zero =>
      intro a h
      obtain ⟨p, hp, _⟩ := lt_imm h
      rcases hp with h | ⟨f, n, h, _⟩ <;> cases h
    | succ c ih =>
      intro a h
      obtain ⟨p, hp, ha⟩ := lt_imm h
      have hpc : p = c := by
        rcases hp with h | ⟨f, n, h, _⟩
        · cases h; rfl
        · cases h
      subst hpc
      have accp : Acc WOrdLt p := Acc.intro p ih
      rcases ha with rfl | ha
      · exact accp
      · exact accp.inv ha
    | lim f ih =>
      intro a h
      obtain ⟨p, hp, ha⟩ := lt_imm h
      obtain ⟨n, rfl⟩ : ∃ n, p = f n := by
        rcases hp with h | ⟨g, n, h, rfl⟩
        · cases h
        · cases h; exact ⟨n, rfl⟩
      have accp : Acc WOrdLt (f n) := Acc.intro _ (ih n)
      rcases ha with rfl | ha
      · exact accp
      · exact accp.inv ha
  exact ⟨fun a => Acc.intro a (key a)⟩

/-! Shoenfield -/

def accL (T : DecTree3) (x y : Real) (l : List Nat) : Prop :=
  T.mem l.length (fun k => (x k.val, y k.val, l.get k)) = true

theorem mem_cast (T : DecTree3) (x y : Real) (l : List Nat) (m : Nat) (h : l.length = m) :
    T.mem m (fun i => (x i.val, y i.val, l.get ⟨i.val, by rw [h]; exact i.isLt⟩)) =
      T.mem l.length (fun k => (x k.val, y k.val, l.get k)) := by
  subst h; rfl

theorem mem_cast2 (T : DecTree3) (x y z : Real) (l : List Nat) (m : Nat) (h : l.length = m)
    (hz : ∀ k (hk : k < l.length), l.get ⟨k, hk⟩ = z k) :
    T.mem l.length (fun k => (x k.val, y k.val, l.get k)) = T.mem m (fun i => (x i.val, y i.val, z i.val)) := by
  subst h
  congr 1
  funext k
  rw [← hz k.val k.isLt]

theorem treeStep_iff (T : DecTree3) (x y : Real) (v u : List Nat) :
    treeStep T x y v u ↔ ∃ a, v = u ++ [a] ∧ accL T x y v := by
  constructor
  · rintro ⟨a, rfl, h⟩
    refine ⟨a, rfl, ?_⟩
    unfold accL
    rw [← mem_cast T x y (u ++ [a]) (u.length + 1) (by simp)]
    exact h
  · rintro ⟨a, rfl, h⟩
    refine ⟨a, rfl, ?_⟩
    unfold accL at h
    rw [← mem_cast T x y (u ++ [a]) (u.length + 1) (by simp)] at h
    exact h

theorem wf_nobranch (T : DecTree3) (x y : Real) (hwf : WellFounded (treeStep T x y)) :
    ¬ ∃ z : Real, IsDecBranch3 T x y z := by
  rintro ⟨z, hz⟩
  have key : ∀ u, Acc (treeStep T x y) u → ∀ n, u = (List.range n).map z → False := by
    intro u hu
    induction hu with
    | intro u _ ih =>
      intro n hn
      refine ih ((List.range (n+1)).map z) ?_ (n+1) rfl
      refine (treeStep_iff T x y _ _).2 ⟨z n, by simp [hn, List.range_succ], ?_⟩
      unfold accL
      rw [mem_cast2 T x y z ((List.range (n+1)).map z) (n+1) (by simp) (by intro k hk; simp)]
      exact hz (n+1)
  exact key _ (hwf.apply _) 0 rfl

theorem sh_fwd (T : DecTree3) (x : Real) (f : Nat → Nat × WOrd)
    (hb : IsBranch (shoenfieldTree T) x f) :
    WellFounded (treeStep T x (fun k => (f k).1)) := by
  have hlt : ∀ v b, accL T x (fun k => (f k).1) (v ++ [b]) →
      WOrdLt (f (codeSeq (v ++ [b]))).2 (f (codeSeq v)).2 := by
    intro v b hacc
    have h := hb (codeSeq (v ++ [b]) + codeSeq v + (v ++ [b]).length + 1)
      ⟨codeSeq v, by omega⟩ ⟨codeSeq (v ++ [b]), by omega⟩ b
    dsimp only at h
    generalize hL : uncodeSeq (codeSeq (v ++ [b])) = L at h
    generalize hU : uncodeSeq (codeSeq v) = U at h
    rw [uncodeSeq_codeSeq] at hL hU
    subst hL hU
    exact h rfl (by omega) hacc
  have acc_of : ∀ w : WOrd, ∀ v, accL T x (fun k => (f k).1) v → (f (codeSeq v)).2 = w →
      Acc (treeStep T x (fun k => (f k).1)) v := by
    intro w
    have hw0 := wf_WOrdLt.apply w
    induction hw0 with
    | intro w _ ih =>
    intro v hv hw
    constructor
    intro u hu
    obtain ⟨b, rfl, hacc⟩ := (treeStep_iff T x _ u v).1 hu
    exact ih _ (by rw [← hw]; exact hlt v b hacc) _ hacc rfl
  refine ⟨fun u => Acc.intro u fun v hv => ?_⟩
  obtain ⟨b, rfl, hacc⟩ := (treeStep_iff T x _ v u).1 hv
  exact acc_of _ _ hacc rfl

theorem sh_bwd (T : DecTree3) (x y : Real) (hwf : WellFounded (treeStep T x y)) :
    treeProj (shoenfieldTree T) x := by
  classical
  let F : ∀ u : List Nat, (∀ v, treeStep T x y v u → WOrd) → WOrd := fun u IH =>
    WOrd.lim (fun a => if h : accL T x y (u ++ [a]) then
      WOrd.succ (IH (u ++ [a]) ((treeStep_iff T x y _ _).2 ⟨a, rfl, h⟩)) else WOrd.zero)
  let rank : List Nat → WOrd := hwf.fix F
  have hrank : ∀ u a, accL T x y (u ++ [a]) → WOrdLt (rank (u ++ [a])) (rank u) := by
    intro u a h
    have e : rank u = WOrd.lim (fun a => if h : accL T x y (u ++ [a]) then
        WOrd.succ (rank (u ++ [a])) else WOrd.zero) :=
      WellFounded.fix_eq hwf F u
    rw [e]
    have h2 := WOrdLt.step_lim (fun a => if h : accL T x y (u ++ [a]) then
        WOrd.succ (rank (u ++ [a])) else WOrd.zero) a
    simp only [dif_pos h] at h2
    exact WOrdLt.trans (WOrdLt.step_succ _) h2
  refine ⟨fun k => (y k, rank (uncodeSeq k)), fun n i j a heq hlt hmem => ?_⟩
  have h2 : accL T x y (uncodeSeq j.val) := hmem
  show WOrdLt (rank (uncodeSeq j.val)) (rank (uncodeSeq i.val))
  rw [heq] at h2 ⊢
  exact hrank _ a h2

theorem part3 (T : DecTree3) (x : Real) :
    (treeProj (shoenfieldTree T) x ↔ ∃ y : Real, WellFounded (treeStep T x y)) ∧
    (treeProj (shoenfieldTree T) x → ∃ y : Real, ¬ ∃ z : Real, IsDecBranch3 T x y z) := by
  have fwd : treeProj (shoenfieldTree T) x → ∃ y : Real, WellFounded (treeStep T x y) :=
    fun ⟨f, hf⟩ => ⟨_, sh_fwd T x f hf⟩
  refine ⟨⟨fwd, fun ⟨y, hy⟩ => sh_bwd T x y hy⟩, fun h => ?_⟩
  obtain ⟨y, hy⟩ := fwd h
  exact ⟨y, wf_nobranch T x y hy⟩

end OMA.P_mo_302977

theorem OMA.solution : type_of% @OMA.S_mo_302977.main := by
  refine ⟨⟨OMA.P_mo_302977.p1a, OMA.P_mo_302977.p1b, OMA.P_mo_302977.p1c, OMA.P_mo_302977.p1d,
      OMA.P_mo_302977.p1e⟩,
    ⟨OMA.P_mo_302977.p2a, OMA.P_mo_302977.p2b, OMA.P_mo_302977.univ, OMA.P_mo_302977.diag,
      fun κ hS hE => OMA.P_mo_302977.diag (hS _ (OMA.P_mo_302977.p1e κ hE _)),
      fun κ hS A hA hI => hA (hS A (OMA.P_mo_302977.p1d κ A hI))⟩,
    ⟨OMA.P_mo_302977.wf_WOrdLt, OMA.P_mo_302977.part3⟩,
    ⟨fun T => OMA.P_mo_302977.p2a _ ⟨T, fun x => Iff.rfl⟩,
      fun hS => OMA.P_mo_302977.diag (hS _ (OMA.P_mo_302977.p1e _ ⟨id, fun x => ⟨x, rfl⟩⟩ _))⟩⟩
