import OMAStatements.S_mo_407021
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Find

open OMA.S_mo_407021

namespace OMA.P_mo_407021

theorem noDesc {D : Type 0} (W : OMA.S_mo_407021.WellOrder D) (f : D → D)
    (hf : ∀ {x y}, W.lt x y → W.lt (f x) (f y)) : ∀ x, ¬ W.lt (f x) x := by
  intro x
  refine W.wf.induction (C := fun x => ¬ W.lt (f x) x) x ?_
  intro x ih h
  exact ih (f x) h (hf h)

theorem noEmb {D : Type 0} (W : OMA.S_mo_407021.WellOrder D) (b c : D) (hcb : W.lt c b)
    (e : OrderEmbed (initSeg W b) (initSeg W c)) : False :=
  noDesc (initSeg W b) (fun x => ⟨(e.toFun x).val, W.trans (e.toFun x).property hcb⟩)
    (fun h => e.strictMono h) ⟨c, hcb⟩ (e.toFun ⟨c, hcb⟩).property

theorem part1 {D : Type 0} (W : OMA.S_mo_407021.WellOrder D) : ¬ ProperInitEmbed W W := by
  rintro ⟨b, ⟨e⟩⟩
  exact noDesc W (fun x => (e.toFun x).val) (fun h => e.strictMono h) b (e.toFun b).property

theorem reflectIso {D₁ D₂ : Type 0} {W₁ : OMA.S_mo_407021.WellOrder D₁}
    {W₂ : OMA.S_mo_407021.WellOrder D₂} (f : OMA.S_mo_407021.OrderIso W₁ W₂) (u v : D₁)
    (h : W₂.lt (f.toFun u) (f.toFun v)) : W₁.lt u v := by
  rcases W₁.trichotomy u v with h' | rfl | h'
  · exact h'
  · exact absurd h (W₂.irrefl _)
  · exact absurd (W₂.trans h (f.strictMono h')) (W₂.irrefl _)

theorem isoUnique {D₁ D₂ : Type 0} {W₁ : OMA.S_mo_407021.WellOrder D₁}
    {W₂ : OMA.S_mo_407021.WellOrder D₂} (f g : OMA.S_mo_407021.OrderIso W₁ W₂) (x : D₁) :
    f.toFun x = g.toFun x := by
  refine W₁.wf.induction (C := fun x => f.toFun x = g.toFun x) x ?_
  intro x ih
  rcases W₂.trichotomy (f.toFun x) (g.toFun x) with h | h | h
  · have hy : g.toFun (g.invFun (f.toFun x)) = f.toFun x := g.right_inv _
    have hyx : W₁.lt (g.invFun (f.toFun x)) x := reflectIso g _ _ (by rw [hy]; exact h)
    have e1 := ih _ hyx
    rw [hy] at e1
    have : g.invFun (f.toFun x) = x := by
      rw [← f.left_inv (g.invFun (f.toFun x)), e1, f.left_inv]
    rw [this] at hyx
    exact absurd hyx (W₁.irrefl _)
  · exact h
  · have hy : f.toFun (f.invFun (g.toFun x)) = g.toFun x := f.right_inv _
    have hyx : W₁.lt (f.invFun (g.toFun x)) x := reflectIso f _ _ (by rw [hy]; exact h)
    have e1 := ih _ hyx
    rw [hy] at e1
    have : f.invFun (g.toFun x) = x := by
      rw [← g.left_inv (f.invFun (g.toFun x)), ← e1, g.left_inv]
    rw [this] at hyx
    exact absurd hyx (W₁.irrefl _)

/-! Lex orders -/

def lexLt (p q : Nat × Nat) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem lexLt_wf : WellFounded lexLt := by
  have hw := (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  refine Subrelation.wf ?_ hw
  intro p q h
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  rcases h with h | ⟨h1, h2⟩
  · exact Prod.Lex.left _ _ h
  · simp only at h1
    subst h1
    exact Prod.Lex.right _ h2

def ofKey {D : Type 0} (k : D → Nat × Nat) (hk : ∀ x y, k x = k y → x = y) :
    OMA.S_mo_407021.WellOrder D where
  lt := fun x y => lexLt (k x) (k y)
  irrefl := fun x => by unfold lexLt; omega
  trans := fun {x y z} h1 h2 => by unfold lexLt at *; omega
  trichotomy := fun x y => by
    unfold lexLt
    rcases Nat.lt_trichotomy (k x).1 (k y).1 with h | h | h
    · left; left; exact h
    · rcases Nat.lt_trichotomy (k x).2 (k y).2 with h' | h' | h'
      · left; right; exact ⟨h, h'⟩
      · right; left; exact hk _ _ (Prod.ext h h')
      · right; right; right; exact ⟨h.symm, h'⟩
    · right; right; left; exact h
  wf := InvImage.wf k lexLt_wf

def key (k x : Nat) : Nat × Nat := if x < k then (1, x) else (0, x)

theorem key_snd (k x : Nat) : (key k x).2 = x := by unfold key; split <;> rfl

def Wk (k : Nat) : OMA.S_mo_407021.WellOrder Nat :=
  ofKey (key k) (fun x y h => by
    have h2 : (key k x).2 = (key k y).2 := by rw [h]
    rwa [key_snd, key_snd] at h2)

theorem Wk_lt (k x y : Nat) : (Wk k).lt x y ↔
    ((x < k ∧ y < k ∧ x < y) ∨ (k ≤ x ∧ y < k) ∨ (k ≤ x ∧ k ≤ y ∧ x < y)) := by
  show lexLt (key k x) (key k y) ↔ _
  unfold key lexLt
  split_ifs <;> simp <;> omega

def A1 : OMA.S_mo_407021.WellOrder Nat :=
  ofKey (fun n => (n % 2, n / 2)) (fun x y h => by
    simp only [Prod.mk.injEq] at h
    omega)

theorem A1_lt (x y : Nat) : A1.lt x y ↔ (x % 2 < y % 2 ∨ (x % 2 = y % 2 ∧ x / 2 < y / 2)) :=
  Iff.rfl

def A2 : OMA.S_mo_407021.WellOrder (Nat × Nat) := ofKey id (fun _ _ h => h)

def RecW (W : OMA.S_mo_407021.WellOrder Nat) : Prop := ∃ k, ∀ x y, W.lt x y ↔ (Wk k).lt x y

theorem rec_base : RecW natWO := ⟨0, fun x y => by rw [Wk_lt]; show x < y ↔ _; omega⟩

theorem rec_succ : ∀ W, RecW W → ∃ W', RecW W' ∧ ProperInitEmbed W W' := by
  rintro W ⟨k, hk⟩
  refine ⟨Wk (k + 1), ⟨k + 1, fun _ _ => Iff.rfl⟩, k,
    ⟨⟨fun x => ⟨if x < k then x else x + 1, ?_⟩, ?_⟩⟩⟩
  · rw [Wk_lt]; split_ifs <;> omega
  · intro x y h
    rw [hk, Wk_lt] at h
    show (Wk (k+1)).lt _ _
    rw [Wk_lt]
    dsimp only
    split_ifs <;> omega

def S1 : AdmRecSystem where
  baseDom := Nat
  base := natWO
  nextDom := Nat
  nextAdm := A1
  base_lt_next := ⟨1, ⟨⟨fun x => ⟨2 * x, by rw [A1_lt]; omega⟩, by
    intro x y h
    show A1.lt (2 * x) (2 * y)
    rw [A1_lt]
    have : x < y := h
    omega⟩⟩⟩
  RecWO := RecW
  rec_base := rec_base
  rec_lt_next := by
    rintro W ⟨k, hk⟩
    refine ⟨2 * k + 1, ⟨⟨fun x => ⟨if x < k then 2 * x + 1 else 2 * x, ?_⟩, ?_⟩⟩⟩
    · rw [A1_lt]; split_ifs <;> omega
    · intro x y h
      rw [hk, Wk_lt] at h
      show A1.lt _ _
      rw [A1_lt]
      dsimp only
      split_ifs <;> omega
  rec_closed_succ := rec_succ

theorem S1_gandy' : ∀ b : Nat, ∃ W : OMA.S_mo_407021.WellOrder Nat,
    RecW W ∧ Nonempty (OrderEmbed (initSeg A1 b) W) := by
  intro b
  refine ⟨Wk (b / 2), ⟨b / 2, fun _ _ => Iff.rfl⟩,
    ⟨⟨fun x => if x.val % 2 = 0 then x.val / 2 + b / 2 else x.val / 2, ?_⟩⟩⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  have hx' : A1.lt x b := hx
  have hy' : A1.lt y b := hy
  have h' : A1.lt x y := h
  rw [A1_lt] at hx' hy' h'
  show (Wk _).lt _ _
  rw [Wk_lt]
  dsimp only
  split_ifs <;> omega

theorem S1_gandy : IsGandy S1 := S1_gandy'

theorem emb2 (W : OMA.S_mo_407021.WellOrder Nat) (hW : RecW W) :
    Nonempty (OrderEmbed W (initSeg A2 (2, 0))) := by
  obtain ⟨k, hk⟩ := hW
  refine ⟨⟨fun x => ⟨key k x, ?_⟩, ?_⟩⟩
  · show lexLt (key k x) (2, 0)
    unfold key lexLt; split_ifs <;> simp
  · intro x y h
    exact (hk x y).1 h

def S2 : AdmRecSystem where
  baseDom := Nat
  base := natWO
  nextDom := Nat × Nat
  nextAdm := A2
  base_lt_next := ⟨(1, 0), ⟨⟨fun x => ⟨(0, x), by show lexLt _ _; simp [lexLt]⟩, by
    intro x y h
    show lexLt _ _
    have : x < y := h
    simp [lexLt]; omega⟩⟩⟩
  RecWO := RecW
  rec_base := rec_base
  rec_lt_next := fun W hW => ⟨(2, 0), emb2 W hW⟩
  rec_closed_succ := rec_succ

theorem S2_bound : ∃ b : S2.nextDom, ∀ W, S2.RecWO W →
    Nonempty (OrderEmbed W (initSeg S2.nextAdm b)) := ⟨(2, 0), fun W hW => emb2 W hW⟩

theorem S2_not_gandy : ¬ IsGandy S2 := by
  intro hG
  obtain ⟨W, hW, ⟨e⟩⟩ := hG ((3, 0) : Nat × Nat)
  obtain ⟨e2⟩ := emb2 W hW
  exact noEmb A2 (3, 0) (2, 0) (by show lexLt _ _; simp [lexLt])
    ⟨fun x => e2.toFun (e.toFun x), fun h => e2.strictMono (e.strictMono h)⟩

/-! Part 3 -/

theorem p3a {α : Type 0} (S : AlphaCompSystem α) (X Y : α → Bool) :
    ∀ n, S.degEq X Y → S.degEq (iterJump S X (finNot n)) (iterJump S Y (finNot n))
  | 0, h => h
  | n + 1, h => ⟨S.jump_mono (p3a S X Y n h).1, S.jump_mono (p3a S X Y n h).2⟩

theorem notLt_le {α : Type 0} (S : AlphaCompSystem α) (X : α → Bool) {a b : OrdNot}
    (h : NotLt a b) : S.le (iterJump S X a) (iterJump S X b) := by
  induction h with
  | succ_self a => exact S.le_jump _
  | succ_trans _ ih => exact S.le_trans ih (S.le_jump _)
  | lim_mem f i => exact S.join_ub (fun i => iterJump S X (f i)) i
  | @lim_trans a f i _ ih => exact S.le_trans ih (S.join_ub (fun i => iterJump S X (f i)) i)

theorem strictJ {α : Type 0} (S : AlphaCompSystem α) (X : α → Bool) :
    ∀ b, IsValidNot b → ∀ a, NotLt a b → ¬ S.le (iterJump S X b) (iterJump S X a)
  | .zero, _, a, h => by cases h
  | .succ c, _, a, h => by
    cases h with
    | succ_self => exact S.jump_strict _
    | succ_trans h' => intro hle; exact S.jump_strict _ (S.le_trans hle (notLt_le S X h'))
  | .lim f, hv, a, h => by
    have hv' : (∀ i, IsValidNot (f i)) ∧ (∀ i, NotLt (f i) (f (i + 1))) := hv
    have key : ∀ i, S.le (iterJump S X a) (iterJump S X (f i)) →
        ¬ S.le (iterJump S X (.lim f)) (iterJump S X a) := fun i hai hle =>
      strictJ S X (f (i + 1)) (hv'.1 (i + 1)) (f i) (hv'.2 i)
        (S.le_trans (S.join_ub (fun j => iterJump S X (f j)) (i + 1)) (S.le_trans hle hai))
    cases h with
    | lim_mem _ i => exact key i (S.le_refl _)
    | lim_trans i h' => exact key i (notLt_le S X h')

theorem effLe_le {α : Type 0} (S : AlphaCompSystem α) {a b : OrdNot} (h : EffLe S a b) :
    ∀ X, S.le (iterJump S X a) (iterJump S X b) := by
  induction h with
  | zero => intro X; exact S.le_refl _
  | succ _ ih => intro X; exact S.jump_mono (ih X)
  | @lim f g r hr hU =>
    intro X
    exact S.le_trans (S.join_uni_mono (hU X)) (S.join_reindex (fun i => iterJump S X (g i)) hr)

/-! Part 4 -/

def code (f : Nat → Nat) : Nat → Bool := fun m => decide ((Nat.unpair m).2 < f (Nat.unpair m).1)

noncomputable def dec (X : Nat → Bool) (n : Nat) : Nat := by
  classical
  exact if h : ∃ j, X (Nat.pair n j) = false then Nat.find h else 0

theorem dec_code (f : Nat → Nat) : dec (code f) = f := by
  funext n
  have h : ∃ j, code f (Nat.pair n j) = false := ⟨f n, by simp [code]⟩
  unfold dec
  rw [dif_pos h, Nat.find_eq_iff]
  refine ⟨by simp [code], fun j hj => by simp [code]; exact hj⟩

def dmax (h : Nat → Nat) : Nat → Nat
  | 0 => h 0
  | k + 1 => max (dmax h k) (h (k + 1))

theorem le_dmax (h : Nat → Nat) : ∀ {i k : Nat}, i ≤ k → h i ≤ dmax h k
  | i, 0, hi => by
    have : i = 0 := by omega
    subst this; exact Nat.le_refl _
  | i, k + 1, hi => by
    show h i ≤ max (dmax h k) (h (k + 1))
    rcases Nat.lt_or_ge i (k + 1) with h1 | h1
    · have := le_dmax h (i := i) (k := k) (by omega); omega
    · have : i = k + 1 := by omega
      subst this; omega

theorem dmax_mono (h h' : Nat → Nat) (H : ∀ i, h i ≤ h' i) : ∀ k, dmax h k ≤ dmax h' k
  | 0 => H 0
  | k + 1 => by
    show max (dmax h k) (h (k + 1)) ≤ max (dmax h' k) (h' (k + 1))
    have := dmax_mono h h' H k; have := H (k + 1); omega

theorem dmax_succ (h : Nat → Nat) : ∀ k, dmax (fun i => h i + 1) k = dmax h k + 1
  | 0 => rfl
  | k + 1 => by
    show max (dmax (fun i => h i + 1) k) (h (k + 1) + 1) = max (dmax h k) (h (k + 1)) + 1
    rw [dmax_succ h k]; omega

noncomputable def S4 : AlphaCompSystem Nat where
  le X Y := ∃ N, ∀ n, N ≤ n → dec X n ≤ dec Y n
  le_refl := fun X => ⟨0, fun n _ => Nat.le_refl _⟩
  le_trans := by
    rintro X Y Z ⟨N1, h1⟩ ⟨N2, h2⟩
    exact ⟨max N1 N2, fun n hn => Nat.le_trans (h1 n (by omega)) (h2 n (by omega))⟩
  UniLe F G := ∃ N, ∀ i n, N ≤ n → dec (F i) n ≤ dec (G i) n
  uniLe_refl := fun F => ⟨0, fun _ n _ => Nat.le_refl _⟩
  uniLe_trans := by
    rintro F G H ⟨N1, h1⟩ ⟨N2, h2⟩
    exact ⟨max N1 N2, fun i n hn => Nat.le_trans (h1 i n (by omega)) (h2 i n (by omega))⟩
  uniLe_const := by
    rintro X Y ⟨N, h⟩
    exact ⟨N, fun _ n hn => h n hn⟩
  CompFn r := ∀ i, r i = i
  compFn_id := fun _ => rfl
  compFn_comp := by
    intro f g hf hg i
    simp only [hf, hg]
  jump X := code (fun n => dec X n + 1)
  le_jump := fun X => ⟨0, fun n _ => by simp only [dec_code]; omega⟩
  jump_strict := by
    rintro X ⟨N, h⟩
    have := h N (Nat.le_refl _)
    simp only [dec_code] at this
    omega
  jump_mono := by
    rintro X Y ⟨N, h⟩
    exact ⟨N, fun n hn => by simp only [dec_code]; have := h n hn; omega⟩
  uniLe_jump := by
    rintro F G ⟨N, h⟩
    exact ⟨N, fun i n hn => by simp only [dec_code]; have := h i n hn; omega⟩
  join F := code (fun n => dmax (fun i => dec (F i) n) n)
  join_ub := fun F i => ⟨i, fun n hn => by
    simp only [dec_code]
    exact le_dmax (fun i => dec (F i) n) hn⟩
  join_uni_mono := by
    rintro F G ⟨N, h⟩
    exact ⟨N, fun n hn => by
      simp only [dec_code]
      exact dmax_mono _ _ (fun i => h i n hn) n⟩
  join_reindex := by
    intro F r hr
    have : (fun i => F (r i)) = F := funext (fun i => by rw [hr i])
    rw [this]
    exact ⟨0, fun _ _ => Nat.le_refl _⟩

theorem dec_iter (X : Nat → Bool) : ∀ i n, dec (iterJump S4 X (finNot i)) n = dec X n + i
  | 0, n => rfl
  | i + 1, n => by
    show dec (code (fun n => dec (iterJump S4 X (finNot i)) n + 1)) n = _
    rw [dec_code]
    simp only [dec_iter X i n]
    omega

theorem valid_fin : ∀ n, IsValidNot (finNot n)
  | 0 => trivial
  | n + 1 => valid_fin n

theorem rep_fin : ∀ (n : Nat) {D : Type 0} (W : OMA.S_mo_407021.WellOrder D) (g : D → Nat),
    (∀ x y, W.lt x y ↔ g x < g y) → (∀ x, g x < n) → (∀ m, m < n → ∃ x, g x = m) →
    Represents (finNot n) W
  | 0, D, W, g, _, hb, _ => fun x => absurd (hb x) (Nat.not_lt_zero _)
  | n + 1, D, W, g, hlt, hb, hs => by
    obtain ⟨m, hm⟩ := hs n (Nat.lt_succ_self n)
    show ∃ (m : D), (∀ x, x ≠ m → W.lt x m) ∧ Represents (finNot n) (initSeg W m)
    refine ⟨m, fun x hx => ?_, rep_fin n (initSeg W m) (fun x => g x.val)
      (fun x y => hlt x.val y.val) ?_ ?_⟩
    · rcases W.trichotomy x m with h | h | h
      · exact h
      · exact absurd h hx
      · have := (hlt m x).1 h; have := hb x; omega
    · intro x
      have := (hlt x.val m).1 x.property
      omega
    · intro k hk
      obtain ⟨x, hx⟩ := hs k (by omega)
      exact ⟨⟨x, (hlt x m).2 (by omega)⟩, hx⟩

theorem rep_nat (k : Nat) : Represents (finNot k) (initSeg natWO k) :=
  rep_fin k _ (fun x => x.val) (fun _ _ => Iff.rfl) (fun x => x.property)
    (fun m hm => ⟨⟨m, hm⟩, rfl⟩)

theorem part4 : ∃ (S : AlphaCompSystem Nat) (X : Nat → Bool) (a b : OrdNot),
      IsValidNot a ∧ IsValidNot b ∧
      Represents a natWO ∧ Represents b natWO ∧
      ¬ S.degEq (iterJump S X a) (iterJump S X b) := by
  refine ⟨S4, fun _ => false, .lim (fun i => finNot i), .lim (fun i => finNot (i + 1)),
    ⟨fun i => valid_fin i, fun i => NotLt.succ_self _⟩,
    ⟨fun i => valid_fin (i + 1), fun i => NotLt.succ_self _⟩,
    ⟨fun i => ⟨i, rep_nat i⟩, fun x => ⟨x + 1, x + 1, Nat.lt_succ_self x, rep_nat (x + 1)⟩⟩,
    ⟨fun i => ⟨i + 1, rep_nat (i + 1)⟩, fun x => ⟨x, x + 1, Nat.lt_succ_self x, rep_nat (x + 1)⟩⟩,
    ?_⟩
  rintro ⟨_, ⟨N, h⟩⟩
  have h1 := h N (Nat.le_refl _)
  change dec (code (fun n => dmax (fun i => dec (iterJump S4 (fun _ => false) (finNot (i + 1))) n) n)) N
    ≤ dec (code (fun n => dmax (fun i => dec (iterJump S4 (fun _ => false) (finNot i)) n) n)) N at h1
  rw [dec_code, dec_code] at h1
  simp only [dec_iter] at h1
  have e : (fun i => dec (fun _ => false) N + (i + 1)) = (fun i => (dec (fun _ => false) N + i) + 1) := rfl
  rw [e, dmax_succ] at h1
  exact Nat.not_succ_le_self _ h1

end OMA.P_mo_407021

theorem OMA.solution : type_of% @OMA.S_mo_407021.main := by
  refine ⟨fun W => OMA.P_mo_407021.part1 W, fun f g x => OMA.P_mo_407021.isoUnique f g x,
    ⟨OMA.P_mo_407021.S1, OMA.P_mo_407021.S1_gandy⟩,
    ⟨OMA.P_mo_407021.S2, OMA.P_mo_407021.S2_not_gandy, OMA.P_mo_407021.S2_bound⟩,
    fun S X Y n h => OMA.P_mo_407021.p3a S X Y n h,
    fun S X a b hb hab => ⟨OMA.P_mo_407021.notLt_le S X hab,
      OMA.P_mo_407021.strictJ S X b hb a hab⟩,
    fun S X a b h => ⟨OMA.P_mo_407021.effLe_le S h.1 X, OMA.P_mo_407021.effLe_le S h.2 X⟩,
    OMA.P_mo_407021.part4⟩
