import OMAStatements.S_mo_394205
import Mathlib

open OMA.S_mo_394205

namespace OMA.P_mo_394205

theorem snoc_comp {α β : Type} {n : Nat} (g : α → β) (v : Fin n → α) (a : α) :
    (fun i => g (snocVal v a i)) = snocVal (fun i => g (v i)) (g a) := by
  funext i; unfold snocVal; split_ifs <;> rfl

theorem eval_cast {Sg : RelSig} (M : RelStruct Sg) {m m' : Nat} (h : m = m') (φ : Form Sg m)
    (v : Fin m' → M.Carrier) :
    evalForm M (h ▸ φ) v ↔ evalForm M φ (fun i => v (Fin.cast h i)) := by
  subst h; rfl

theorem iso_eval {Sg : RelSig} {M N : RelStruct Sg} (e : StructIso M N) :
    ∀ {m : Nat} (φ : Form Sg m) (v : Fin m → N.Carrier),
      evalForm N φ v ↔ evalForm M φ (fun i => e.invFun (v i)) := by
  intro m φ
  induction φ with
  | eq i j =>
    intro v
    show v i = v j ↔ e.invFun (v i) = e.invFun (v j)
    constructor
    · intro h; rw [h]
    · intro h; have := congrArg e.toFun h; rwa [e.right_inv, e.right_inv] at this
  | rel r args =>
    intro v
    show N.interp r (fun k => v (args k)) ↔ M.interp r (fun k => e.invFun (v (args k)))
    rw [e.map_rel]; simp only [e.right_inv]
  | bot => intro v; exact Iff.rfl
  | imp φ ψ ih1 ih2 =>
    intro v
    exact imp_congr (ih1 v) (ih2 v)
  | ex φ ih =>
    intro v
    show (∃ a, evalForm N φ (snocVal v a)) ↔
      ∃ b, evalForm M φ (snocVal (fun i => e.invFun (v i)) b)
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨e.invFun a, ?_⟩
      have h1 := (ih _).mp ha
      rw [snoc_comp e.invFun v a] at h1
      exact h1
    · rintro ⟨b, hb⟩
      refine ⟨e.toFun b, ?_⟩
      rw [ih, snoc_comp e.invFun v (e.toFun b), e.left_inv]
      exact hb

theorem reassoc {α β : Type} {k m n p : Nat} (hm : 0 < m) (hn : 0 < n) (hmn : 0 < m * n)
    (h : k * m * n + p = k * (m * n) + p) (f : β → Fin n → α) (T : Fin k → Fin m → β)
    (c : Fin p → α) (x : Fin (k * m * n + p)) :
    appendVal (flattenTuple hmn (fun i => flattenTuple hn (fun j => f (T i j)))) c (Fin.cast h x)
      = appendVal (flattenTuple hn (fun i => f (flattenTuple hm T i))) c x := by
  have e1 : k * (m * n) = k * m * n := by ring
  have e2 : x.val / (m * n) = x.val / n / m := by
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm n m]
  have e3 : x.val % (m * n) / n = x.val / n % m := by
    rw [Nat.mul_comm m n, Nat.mod_mul_right_div_self]
  have e4 : x.val % (m * n) % n = x.val % n := Nat.mod_mul_left_mod _ _ _
  unfold appendVal flattenTuple
  simp only [Fin.val_cast]
  by_cases hx : x.val < k * m * n
  · have hx' : x.val < k * (m * n) := by rw [e1]; exact hx
    rw [dif_pos hx, dif_pos hx']
    simp only [e2, e3, e4]
  · have hx' : ¬ x.val < k * (m * n) := by rw [e1]; exact hx
    rw [dif_neg hx, dif_neg hx']
    simp only [e1]

theorem flat_inj {α : Type} {m n : Nat} (hn : 0 < n) (s t : Fin m → Fin n → α)
    (h : flattenTuple hn s = flattenTuple hn t) : s = t := by
  funext i j
  have hlt : i.val * n + j.val < m * n := by
    have := i.isLt; have := j.isLt
    calc i.val * n + j.val < i.val * n + n := by omega
      _ = (i.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right _ i.isLt
  have := congrFun h ⟨i.val * n + j.val, hlt⟩
  unfold flattenTuple at this
  have e1 : (i.val * n + j.val) / n = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have e2 : (i.val * n + j.val) % n = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  simp only [e1, e2] at this
  exact this

theorem td_wtip {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN) :
    TraceDefines M N → WeaklyTraceInterpretsParam M N := by
  rintro ⟨n, hn, f, hf, H⟩
  refine ⟨n, hn, f, hf, fun r => ?_⟩
  obtain ⟨pM, cM, φ, hφ⟩ :=
    H (SgN.arity r) 0 Fin.elim0 (Form.rel r (fun k => Fin.castAdd 0 k))
  refine ⟨pM, cM, φ, fun t => ?_⟩
  rw [← hφ t]
  show N.interp r t ↔ N.interp r (fun k => appendVal t Fin.elim0 (Fin.castAdd 0 k))
  have : (fun k => appendVal t (Fin.elim0 : Fin 0 → N.Carrier) (Fin.castAdd 0 k)) = t := by
    funext k; simp [appendVal]
  rw [this]

theorem wti_wtip {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN) :
    WeaklyTraceInterprets M N → WeaklyTraceInterpretsParam M N := by
  rintro ⟨n, hn, f, hf, H⟩
  refine ⟨n, hn, f, hf, fun r => ?_⟩
  obtain ⟨φ, hφ⟩ := H r
  refine ⟨0, Fin.elim0, φ, fun t => ?_⟩
  rw [hφ t]
  have : appendVal (flattenTuple hn (fun i => f (t i))) (Fin.elim0 : Fin 0 → M.Carrier)
      = flattenTuple hn (fun i => f (t i)) := by
    funext x; simp [appendVal]
  rw [this]

theorem iso_td {Sg : RelSig} {M N : RelStruct Sg} (e : StructIso M N) :
    TraceDefines M N ∧ WeaklyTraceInterprets M N := by
  have hinj : ∀ a b : N.Carrier,
      (fun _ : Fin 1 => e.invFun a) = (fun _ => e.invFun b) → a = b := by
    intro a b h
    have := congrArg e.toFun (congrFun h 0)
    simpa [e.right_inv] using this
  refine ⟨⟨1, Nat.one_pos, fun y _ => e.invFun y, hinj, ?_⟩,
    ⟨1, Nat.one_pos, fun y _ => e.invFun y, hinj, ?_⟩⟩
  · intro k pN cN ψ
    refine ⟨pN, fun i => e.invFun (cN i), (show k + pN = k * 1 + pN by simp) ▸ ψ, fun t => ?_⟩
    rw [eval_cast, iso_eval e]
    apply iff_of_eq; congr 1; funext x
    by_cases hx : x.val < k
    · simp [appendVal, flattenTuple, hx]
    · simp [appendVal, flattenTuple, hx]
  · intro r
    refine ⟨Form.rel r (fun k => Fin.cast (Nat.mul_one _).symm k), fun t => ?_⟩
    show N.interp r t ↔ M.interp r (fun k => flattenTuple Nat.one_pos
      (fun i => fun _ : Fin 1 => e.invFun (t i)) (Fin.cast (Nat.mul_one _).symm k))
    rw [e.map_rel]
    simp [flattenTuple, e.right_inv]

theorem td_trans {Sg1 Sg2 Sg3 : RelSig}
    (M1 : RelStruct Sg1) (M2 : RelStruct Sg2) (M3 : RelStruct Sg3) :
    TraceDefines M1 M2 → TraceDefines M2 M3 → TraceDefines M1 M3 := by
  rintro ⟨n, hn, f, hf, H12⟩ ⟨m, hm, g, hg, H23⟩
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  refine ⟨m * n, hmn, fun z => flattenTuple hn (fun j => f (g z j)), ?_, ?_⟩
  · intro a b hab
    apply hg; funext j; apply hf
    exact congrFun (flat_inj hn _ _ hab) j
  · intro k pN cN ψ
    obtain ⟨p2, c2, φ2, h2⟩ := H23 k pN cN ψ
    obtain ⟨p1, c1, φ1, h1⟩ := H12 (k * m) p2 c2 φ2
    have e : k * m * n + p1 = k * (m * n) + p1 := by ring
    refine ⟨p1, c1, e ▸ φ1, fun t => ?_⟩
    rw [h2 t, h1, eval_cast]
    apply iff_of_eq; congr 1; funext x
    exact (reassoc hm hn hmn e f (fun i j => g (t i) j) c1 x).symm

theorem td_stable {SgM SgN : RelSig} (M : RelStruct SgM) (N : RelStruct SgN) :
    TraceDefines M N → IsStable M → IsStable N := by
  rintro ⟨n, hn, f, hf, H⟩ hM ⟨m, hm, p, c, φ, a, ha⟩
  apply hM
  obtain ⟨pM, cM, φ', h'⟩ := H (2 * m) p c φ
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  have e : 2 * m * n + pM = 2 * (m * n) + pM := by ring
  refine ⟨m * n, hmn, pM, cM, e ▸ φ', fun i => flattenTuple hn (fun j => f (a i j)),
    fun u w => ?_⟩
  rw [ha u w, h', eval_cast]
  apply iff_of_eq; congr 1; funext x
  rw [← reassoc hm hn hmn e f (fun k : Fin 2 => if k.val = 0 then a u else a w) cM x]
  have hT : (fun s : Fin 2 => flattenTuple hn
      (fun j => f ((fun k : Fin 2 => if k.val = 0 then a u else a w) s j)))
      = (fun s : Fin 2 => if s.val = 0 then flattenTuple hn (fun j => f (a u j))
          else flattenTuple hn (fun j => f (a w j))) := by
    funext s; by_cases hs : s.val = 0 <;> simp [hs]
  rw [hT]

theorem op_iff {Sg : RelSig} (M : RelStruct Sg) :
    HasOrderProperty M ↔ WeaklyTraceInterpretsParam M NatOrderStruct := by
  constructor
  · rintro ⟨n, hn, p, c, φ, a, ha⟩
    refine ⟨n, hn, a, ?_, fun r => ⟨p, c, φ, fun t => ?_⟩⟩
    · intro i j hij
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h1 := (ha i j).mp h; rw [hij] at h1; exact Nat.lt_irrefl j ((ha j j).mpr h1)
      · have h1 := (ha j i).mp h; rw [← hij] at h1; exact Nat.lt_irrefl i ((ha i i).mpr h1)
    · refine (ha (t ⟨0, Nat.zero_lt_succ 1⟩) (t ⟨1, Nat.lt_succ_self 1⟩)).trans (iff_of_eq ?_)
      have hT : (fun k : Fin 2 => if k.val = 0 then a (t ⟨0, Nat.zero_lt_succ 1⟩)
          else a (t ⟨1, Nat.lt_succ_self 1⟩)) = fun i => a (t i) := by
        funext k; fin_cases k <;> rfl
      exact congrArg (fun F => evalForm M φ (appendVal (flattenTuple hn F) c)) hT
  · rintro ⟨n, hn, f, hf, H⟩
    obtain ⟨p, c, φ, hφ⟩ := H ()
    refine ⟨n, hn, p, c, φ, f, fun i j => ?_⟩
    have := hφ (fun k : Fin 2 => if k.val = 0 then i else j)
    refine this.trans (iff_of_eq ?_)
    have hT : (fun x : Fin 2 => f (if x.val = 0 then i else j))
        = (fun k : Fin 2 => if k.val = 0 then f i else f j) := by
      funext k; by_cases hk : k.val = 0 <;> simp [hk]
    exact congrArg (fun F => evalForm M φ (appendVal (flattenTuple hn F) c)) hT

/-! Quantifier elimination for the pure set. -/

def ren {Sg : RelSig} {n m : Nat} (ρ : Fin n → Fin m) : Form Sg n → Form Sg m
  | Form.eq i j => Form.eq (ρ i) (ρ j)
  | Form.rel r args => Form.rel r (fun k => ρ (args k))
  | Form.bot => Form.bot
  | Form.imp φ ψ => Form.imp (ren ρ φ) (ren ρ ψ)
  | Form.ex _ => Form.bot

theorem ren_qf {Sg : RelSig} {n m : Nat} (ρ : Fin n → Fin m) :
    ∀ φ : Form Sg n, IsQF φ → IsQF (ren ρ φ)
  | Form.eq _ _, _ => trivial
  | Form.rel _ _, _ => trivial
  | Form.bot, _ => trivial
  | Form.imp φ ψ, h => ⟨ren_qf ρ φ h.1, ren_qf ρ ψ h.2⟩
  | Form.ex _, h => h.elim

theorem ren_eval {Sg : RelSig} (M : RelStruct Sg) {n m : Nat} (ρ : Fin n → Fin m) :
    ∀ φ : Form Sg n, IsQF φ → ∀ v : Fin m → M.Carrier,
      (evalForm M (ren ρ φ) v ↔ evalForm M φ (fun i => v (ρ i)))
  | Form.eq _ _, _, _ => Iff.rfl
  | Form.rel _ _, _, _ => Iff.rfl
  | Form.bot, _, _ => Iff.rfl
  | Form.imp φ ψ, h, v => imp_congr (ren_eval M ρ φ h.1 v) (ren_eval M ρ ψ h.2 v)
  | Form.ex _, h, _ => h.elim

def elimLast {Sg : RelSig} {m : Nat} (n : Nat) : Form Sg m → Form Sg n
  | Form.eq i j =>
    if hi : i.val < n then (if hj : j.val < n then Form.eq ⟨i.val, hi⟩ ⟨j.val, hj⟩ else Form.bot)
    else (if j.val < n then Form.bot else Form.imp Form.bot Form.bot)
  | Form.rel _ _ => Form.bot
  | Form.bot => Form.bot
  | Form.imp φ ψ => Form.imp (elimLast n φ) (elimLast n ψ)
  | Form.ex _ => Form.bot

theorem elim_qf {Sg : RelSig} {m : Nat} (n : Nat) : ∀ φ : Form Sg m, IsQF (elimLast n φ)
  | Form.eq i j => by
    unfold elimLast
    split_ifs <;> first | trivial | exact ⟨trivial, trivial⟩
  | Form.rel _ _ => trivial
  | Form.bot => trivial
  | Form.imp φ ψ => ⟨elim_qf n φ, elim_qf n ψ⟩
  | Form.ex _ => trivial

theorem elim_eval {m : Nat} (n : Nat) (v : Fin n → ℕ) (a : ℕ) (w : Fin m → ℕ)
    (hlt : ∀ j : Fin m, ∀ h : j.val < n, w j = v ⟨j.val, h⟩)
    (hge : ∀ j : Fin m, ¬ j.val < n → w j = a) (hfresh : ∀ i, v i ≠ a) :
    ∀ φ : Form EmptySig m, IsQF φ →
      (evalForm PureInfSet (elimLast n φ) v ↔ evalForm PureInfSet φ w)
  | Form.eq i j, _ => by
    show _ ↔ w i = w j
    unfold elimLast
    by_cases hi : i.val < n
    · by_cases hj : j.val < n
      · rw [dif_pos hi, dif_pos hj, hlt i hi, hlt j hj]; exact Iff.rfl
      · rw [dif_pos hi, dif_neg hj, hlt i hi, hge j hj]; exact ⟨False.elim, hfresh _⟩
    · by_cases hj : j.val < n
      · rw [dif_neg hi, if_pos hj, hge i hi, hlt j hj]
        exact ⟨False.elim, fun h => hfresh _ h.symm⟩
      · rw [dif_neg hi, if_neg hj, hge i hi, hge j hj]; exact ⟨fun _ => rfl, fun _ h => h⟩
  | Form.rel r _, _ => Empty.elim r
  | Form.bot, _ => Iff.rfl
  | Form.imp φ ψ, h =>
    imp_congr (elim_eval n v a w hlt hge hfresh φ h.1) (elim_eval n v a w hlt hge hfresh ψ h.2)
  | Form.ex _, h => h.elim

def fOr {Sg : RelSig} {m : Nat} (φ ψ : Form Sg m) : Form Sg m :=
  Form.imp (Form.imp φ Form.bot) ψ

def bigOr {Sg : RelSig} {m : Nat} : (k : Nat) → (Fin k → Form Sg m) → Form Sg m
  | 0, _ => Form.bot
  | k + 1, F => fOr (F 0) (bigOr k (fun i => F i.succ))

theorem bigOr_qf {Sg : RelSig} {m : Nat} :
    ∀ (k : Nat) (F : Fin k → Form Sg m), (∀ i, IsQF (F i)) → IsQF (bigOr k F)
  | 0, _, _ => trivial
  | k + 1, F, h => ⟨⟨h 0, trivial⟩, bigOr_qf k _ (fun i => h i.succ)⟩

theorem bigOr_eval {Sg : RelSig} (M : RelStruct Sg) {m : Nat} (v : Fin m → M.Carrier) :
    ∀ (k : Nat) (F : Fin k → Form Sg m), evalForm M (bigOr k F) v ↔ ∃ i, evalForm M (F i) v
  | 0, F => ⟨fun h => h.elim, fun ⟨i, _⟩ => i.elim0⟩
  | k + 1, F => by
    have ih := bigOr_eval M v k (fun i => F i.succ)
    show ((evalForm M (F 0) v → False) → evalForm M (bigOr k (fun i => F i.succ)) v) ↔ _
    rw [Fin.exists_fin_succ]
    constructor
    · intro h
      by_cases h0 : evalForm M (F 0) v
      · exact Or.inl h0
      · exact Or.inr (ih.mp (h h0))
    · rintro (h0 | h1) hn
      · exact absurd h0 hn
      · exact ih.mpr h1

theorem qe_ex {n : Nat} (ψ : Form EmptySig (n + 1)) (hψ : IsQF ψ) :
    ∃ χ : Form EmptySig n, IsQF χ ∧
      ∀ v : Fin n → ℕ, (evalForm PureInfSet (Form.ex ψ) v ↔ evalForm PureInfSet χ v) := by
  let ρ : Fin n → Fin (n + 1) → Fin n := fun i j => if h : j.val < n then ⟨j.val, h⟩ else i
  refine ⟨fOr (bigOr n (fun i => ren (ρ i) ψ)) (elimLast n ψ),
    ⟨⟨bigOr_qf n _ (fun i => ren_qf _ ψ hψ), trivial⟩, elim_qf n ψ⟩, fun v => ?_⟩
  have hsnoc : ∀ (a : ℕ), (∀ j : Fin (n + 1), ∀ h : j.val < n, snocVal v a j = v ⟨j.val, h⟩) ∧
      (∀ j : Fin (n + 1), ¬ j.val < n → snocVal v a j = a) := by
    intro a; constructor
    · intro j h; unfold snocVal; rw [dif_pos h]
    · intro j h; unfold snocVal; rw [dif_neg h]
  have hren : ∀ i, (fun j => v (ρ i j)) = snocVal v (v i) := by
    intro i; funext j; simp only [ρ, snocVal]; split_ifs <;> rfl
  show (∃ a, evalForm PureInfSet ψ (snocVal v a)) ↔
    ((evalForm PureInfSet (bigOr n (fun i => ren (ρ i) ψ)) v → False) →
      evalForm PureInfSet (elimLast n ψ) v)
  have hb := bigOr_eval PureInfSet v n (fun i => ren (ρ i) ψ)
  constructor
  · rintro ⟨a, ha⟩ hno
    have hfresh : ∀ i, v i ≠ a := by
      intro i hi; apply hno; apply hb.mpr; refine ⟨i, ?_⟩
      refine (ren_eval PureInfSet (ρ i) ψ hψ v).mpr ?_
      rw [hren i, hi]; exact ha
    exact (elim_eval n v a _ (hsnoc a).1 (hsnoc a).2 hfresh ψ hψ).mpr ha
  · intro h
    by_cases hex : ∃ i, evalForm PureInfSet (ren (ρ i) ψ) v
    · obtain ⟨i, hi⟩ := hex
      refine ⟨v i, ?_⟩
      have hi2 := (ren_eval PureInfSet (ρ i) ψ hψ v).mp hi
      rw [hren i] at hi2; exact hi2
    · have hel := h (fun hbo => hex (hb.mp hbo))
      obtain ⟨a, ha⟩ : ∃ a : ℕ, a = Finset.univ.sup (fun i => (v i : ℕ)) + 1 := ⟨_, rfl⟩
      have hfresh : ∀ i, v i ≠ a := by
        intro i hi
        have : (v i : ℕ) ≤ Finset.univ.sup (fun i => (v i : ℕ)) :=
          Finset.le_sup (f := fun i => (v i : ℕ)) (Finset.mem_univ i)
        have hi' : (v i : ℕ) = a := hi
        omega
      exact ⟨a, (elim_eval n v a _ (hsnoc a).1 (hsnoc a).2 hfresh ψ hψ).mp hel⟩

theorem qe : ∀ (n : Nat) (φ : Form EmptySig n), ∃ ψ : Form EmptySig n, IsQF ψ ∧
    ∀ v, evalForm PureInfSet φ v ↔ evalForm PureInfSet ψ v := by
  intro n φ
  induction φ with
  | eq i j => exact ⟨Form.eq i j, trivial, fun _ => Iff.rfl⟩
  | rel r _ => exact Empty.elim r
  | bot => exact ⟨Form.bot, trivial, fun _ => Iff.rfl⟩
  | imp φ ψ ih1 ih2 =>
    obtain ⟨φ', h1, e1⟩ := ih1
    obtain ⟨ψ', h2, e2⟩ := ih2
    exact ⟨Form.imp φ' ψ', ⟨h1, h2⟩, fun v => imp_congr (e1 v) (e2 v)⟩
  | ex φ ih =>
    obtain ⟨ψ, h, e⟩ := ih
    obtain ⟨χ, hχ, eχ⟩ := qe_ex ψ h
    refine ⟨χ, hχ, fun v => ?_⟩
    exact Iff.trans (b := evalForm PureInfSet (Form.ex ψ) v) (exists_congr (fun a => e _)) (eχ v)

theorem qf_pat : ∀ {n : Nat} (φ : Form EmptySig n), IsQF φ → ∀ v w : Fin n → ℕ,
    (∀ i j, v i = v j ↔ w i = w j) →
      (evalForm PureInfSet φ v ↔ evalForm PureInfSet φ w)
  | _, Form.eq i j, _, _, _, h => h i j
  | _, Form.rel r _, _, _, _, _ => Empty.elim r
  | _, Form.bot, _, _, _, _ => Iff.rfl
  | _, Form.imp φ ψ, hq, v, w, h => imp_congr (qf_pat φ hq.1 v w h) (qf_pat ψ hq.2 v w h)
  | _, Form.ex _, hq, _, _, _ => hq.elim

theorem pat1 {p : Nat} (c : Fin p → ℕ) (x0 x : ℕ) (h0 : ∀ l, c l ≠ x0) (h1 : ∀ l, c l ≠ x)
    (i j : Fin (1 + p)) :
    appendVal (fun _ : Fin 1 => x0) c i = appendVal (fun _ : Fin 1 => x0) c j ↔
      appendVal (fun _ : Fin 1 => x) c i = appendVal (fun _ : Fin 1 => x) c j := by
  have h0' : ∀ l, x0 ≠ c l := fun l h => h0 l h.symm
  have h1' : ∀ l, x ≠ c l := fun l h => h1 l h.symm
  by_cases hi : i.val < 1 <;> by_cases hj : j.val < 1 <;> simp [appendVal, hi, hj, h0, h1, h0', h1']

theorem sm : IsStronglyMinimal PureInfSet := by
  refine ⟨⟨(0 : ℕ)⟩, fun L => ?_, fun p c φ => ?_⟩
  · obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (α := ℕ) (@List.toFinset ℕ _ L)
    exact ⟨x, fun h => hx (List.mem_toFinset.mpr h)⟩
  · change Fin p → ℕ at c
    obtain ⟨ψ, hψ, e⟩ := qe (1 + p) φ
    refine ⟨List.ofFn c, ?_⟩
    by_cases hx : ∃ x : ℕ, x ∉ List.ofFn c ∧
        evalForm PureInfSet ψ (appendVal (fun _ => x) c)
    · obtain ⟨x0, hx0, hψ0⟩ := hx
      right; intro x hx
      rw [e]
      have h0 : ∀ l, c l ≠ x0 := fun l hl => hx0 (List.mem_ofFn.mpr ⟨l, hl⟩)
      have h1 : ∀ l, c l ≠ x := fun l hl => hx (List.mem_ofFn.mpr ⟨l, hl⟩)
      exact (qf_pat ψ hψ _ _ (pat1 c x0 x h0 h1)).mp hψ0
    · left; intro x hxe; by_contra hn; exact hx ⟨x, hn, (e _).mp hxe⟩

theorem tri {κ : Type} [Fintype κ] [DecidableEq κ] (col : ℕ → ℕ → κ) :
    ∀ (m : ℕ) (A : Finset κ), A.card ≤ m → ∀ S : Set ℕ, S.Infinite →
      (∀ x ∈ S, ∀ y ∈ S, x < y → col x y ∈ A) →
      ∃ x y z, x < y ∧ y < z ∧ col x y = col x z ∧ col x y = col y z := by
  intro m
  induction m with
  | zero =>
    intro A hA S hS hcol
    obtain ⟨x, hx⟩ := hS.nonempty
    obtain ⟨y, hy, hxy⟩ := hS.exists_gt x
    have := hcol x hx y hy hxy
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hA)] at this
    simp at this
  | succ m ih =>
    intro A hA S hS hcol
    obtain ⟨x, hx⟩ := hS.nonempty
    have hT0 : (S ∩ Set.Ioi x).Infinite := by
      have := hS.sdiff (Set.finite_Iic x)
      refine this.mono ?_
      intro y ⟨hy, hy'⟩; exact ⟨hy, by simpa using hy'⟩
    have : ∃ c, {y | y ∈ S ∩ Set.Ioi x ∧ col x y = c}.Infinite := by
      by_contra hno
      simp only [not_exists, Set.not_infinite] at hno
      apply hT0
      have : S ∩ Set.Ioi x = ⋃ c, {y | y ∈ S ∩ Set.Ioi x ∧ col x y = c} := by
        ext y; simp
      rw [this]
      exact Set.finite_iUnion hno
    obtain ⟨c, hc⟩ := this
    by_cases hex : ∃ y z, y ∈ {y | y ∈ S ∩ Set.Ioi x ∧ col x y = c} ∧
        z ∈ {y | y ∈ S ∩ Set.Ioi x ∧ col x y = c} ∧ y < z ∧ col y z = c
    · obtain ⟨y, z, hy, hz, hyz, hc'⟩ := hex
      exact ⟨x, y, z, hy.1.2, hyz, hy.2.trans hz.2.symm, hy.2.trans hc'.symm⟩
    · push Not at hex
      obtain ⟨y0, hy0⟩ := hc.nonempty
      have hcA : c ∈ A := by rw [← hy0.2]; exact hcol x hx y0 hy0.1.1 hy0.1.2
      refine ih (A.erase c) ?_ _ hc ?_
      · rw [Finset.card_erase_of_mem hcA]; omega
      · intro y hy z hz hyz
        exact Finset.mem_erase.mpr ⟨hex y z hy hz hyz, hcol y hy.1.1 z hz.1.1 hyz⟩

theorem pure_stable : IsStable PureInfSet := by
  rintro ⟨n, hn, p, c, φ, a, ha⟩
  change ℕ → Fin n → ℕ at a
  change Fin p → ℕ at c
  obtain ⟨ψ, hψ, e⟩ := qe _ φ
  let w : ℕ → ℕ → Fin (2 * n + p) → ℕ := fun i j =>
    appendVal (flattenTuple hn (fun k : Fin 2 => if k.val = 0 then a i else a j)) c
  have hcls : ∀ x, (∃ l, ∀ i j, w i j x = c l) ∨ (∃ k, ∀ i j, w i j x = a i k) ∨
      (∃ k, ∀ i j, w i j x = a j k) := by
    intro x
    have hxl := x.isLt
    by_cases hx : x.val < 2 * n
    · by_cases hq : x.val / n = 0
      · right; left; refine ⟨⟨x.val % n, Nat.mod_lt _ hn⟩, fun i j => ?_⟩
        simp [w, appendVal, flattenTuple, hx, hq] <;> rfl
      · right; right; refine ⟨⟨x.val % n, Nat.mod_lt _ hn⟩, fun i j => ?_⟩
        simp [w, appendVal, flattenTuple, hx, hq] <;> rfl
    · left; refine ⟨⟨x.val - 2 * n, by omega⟩, fun i j => ?_⟩
      simp [w, appendVal, hx] <;> rfl
  have hw0 : ∀ k : Fin n, ∃ x, ∀ i j, w i j x = a i k := by
    intro k
    have hk := k.isLt
    refine ⟨⟨k.val, by omega⟩, fun i j => ?_⟩
    have h2 : k.val < 2 * n := by omega
    simp [w, appendVal, flattenTuple, h2, Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk] <;> rfl
  have hw1 : ∀ k : Fin n, ∃ x, ∀ i j, w i j x = a j k := by
    intro k
    have hk := k.isLt
    refine ⟨⟨n + k.val, by omega⟩, fun i j => ?_⟩
    have h2 : n + k.val < 2 * n := by omega
    have h3 : (n + k.val) / n = 1 := by
      rw [Nat.add_div_left _ hn, Nat.div_eq_of_lt hk]
    have h4 : (n + k.val) % n = k.val := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hk]
    simp [w, appendVal, flattenTuple, h2, h3, h4] <;> rfl
  have hwc : ∀ l : Fin p, ∃ x, ∀ i j, w i j x = c l := by
    intro l
    have hl := l.isLt
    refine ⟨⟨2 * n + l.val, by omega⟩, fun i j => ?_⟩
    have h2 : ¬ (2 * n + l.val < 2 * n) := by omega
    simp [w, appendVal, h2] <;> rfl
  obtain ⟨i, j, l, hij, hjl, h1, h2⟩ :=
    tri (fun i j => fun x y => decide (w i j x = w i j y)) _ Finset.univ le_rfl Set.univ
      Set.infinite_univ (fun _ _ _ _ _ => Finset.mem_univ _)
  have H1 : ∀ x y, w i j x = w i j y ↔ w i l x = w i l y := fun x y => by
    have := congrFun (congrFun h1 x) y; simpa using this
  have H2 : ∀ x y, w i j x = w i j y ↔ w j l x = w j l y := fun x y => by
    have := congrFun (congrFun h2 x) y; simpa using this
  have U : ∀ k k', a i k = a i k' ↔ a j k = a j k' := by
    intro k k'; obtain ⟨x, hx⟩ := hw0 k; obtain ⟨y, hy⟩ := hw0 k'
    have := H2 x y; simp only [hx, hy] at this; exact this
  have Uc : ∀ k l', a i k = c l' ↔ a j k = c l' := by
    intro k l'; obtain ⟨x, hx⟩ := hw0 k; obtain ⟨y, hy⟩ := hwc l'
    have := H2 x y; simp only [hx, hy] at this; exact this
  have cross : ∀ k k', a i k = a j k' → a j k = a i k' := by
    intro k k' hkk
    obtain ⟨x, hx⟩ := hw0 k; obtain ⟨y, hy⟩ := hw1 k'
    have e1 := H1 x y; have e2 := H2 x y
    simp only [hx, hy] at e1 e2
    have q1 := e1.mp hkk; have q2 := e2.mp hkk
    have q3 : a j k = a j k' := by rw [q2, ← q1, hkk]
    have q4 := (U k k').mpr q3
    rw [q3, ← hkk, q4]
  have sym : ∀ x y, w j i x = w j i y ↔ w i j x = w i j y := by
    intro x y
    rcases hcls x with ⟨l1, hx⟩ | ⟨k1, hx⟩ | ⟨k1, hx⟩ <;>
    rcases hcls y with ⟨l2, hy⟩ | ⟨k2, hy⟩ | ⟨k2, hy⟩ <;>
    simp only [hx, hy] <;>
    first
      | exact Iff.rfl
      | exact U _ _
      | exact (U _ _).symm
      | exact Uc _ _
      | exact (Uc _ _).symm
      | exact ⟨fun h => ((Uc _ _).mpr h.symm).symm, fun h => ((Uc _ _).mp h.symm).symm⟩
      | exact ⟨fun h => ((Uc _ _).mp h.symm).symm, fun h => ((Uc _ _).mpr h.symm).symm⟩
      | exact ⟨fun h => (cross _ _ h.symm).symm, cross _ _⟩
      | exact ⟨cross _ _, fun h => (cross _ _ h.symm).symm⟩
  have key : evalForm PureInfSet ψ (w i j) ↔ evalForm PureInfSet ψ (w j i) :=
    qf_pat ψ hψ _ _ (fun x y => (sym x y).symm)
  have A1 : evalForm PureInfSet ψ (w i j) := (e _).mp ((ha i j).mp hij)
  have A2 := (ha j i).mpr ((e _).mpr (key.mp A1))
  exact absurd A2 (by omega)

/-! The examples. -/

def E2 : Form BinRelSig 2 :=
  Form.ex (Form.imp (Form.imp (Form.rel () (fun k => if k.val = 0 then 0 else 2))
    (Form.imp (Form.rel () (fun k => if k.val = 0 then 2 else 1)) Form.bot)) Form.bot)

theorem E2_eval (v : Fin 2 → PairOrderGraph.Carrier) :
    evalForm PairOrderGraph E2 v ↔ ∃ z : {p : ℕ × ℕ // p.1 < p.2},
      (Subtype.val (v ⟨0, by decide⟩)).2 = z.val.1 ∧ z.val.2 = (Subtype.val (v ⟨1, by decide⟩)).1 := by
  show (∃ z : {p : ℕ × ℕ // p.1 < p.2},
    (((Subtype.val (v ⟨0, by decide⟩)).2 = z.val.1) → (z.val.2 = (Subtype.val (v ⟨1, by decide⟩)).1) → False) → False) ↔ _
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z, by by_contra h; exact hz (fun h1 h2 => h ⟨h1, h2⟩)⟩
  · rintro ⟨z, h1, h2⟩; exact ⟨z, fun h => h h1 h2⟩

theorem wti_pure_pog : WeaklyTraceInterprets PureInfSet PairOrderGraph := by
  refine ⟨2, by norm_num, fun (q : {p : ℕ × ℕ // p.1 < p.2}) k =>
    if k.val = 0 then q.val.1 else q.val.2, ?_, fun r => ?_⟩
  · rintro ⟨⟨a1, a2⟩, ha⟩ ⟨⟨b1, b2⟩, hb⟩ h
    have h0 : a1 = b1 := congrFun h 0
    have h1 : a2 = b2 := congrFun h 1
    subst h0; subst h1; rfl
  · refine ⟨Form.eq ⟨1, by show 1 < 2 * 2; omega⟩ ⟨2, by show 2 < 2 * 2; omega⟩, fun t => ?_⟩
    change Fin 2 → PairOrderGraph.Carrier at t
    show (Subtype.val (t ⟨0, by decide⟩)).2 = (Subtype.val (t ⟨1, by decide⟩)).1 ↔ _
    simp [evalForm, flattenTuple]
    exact Iff.rfl

theorem op_pog : HasOrderProperty PairOrderGraph := by
  refine ⟨1, Nat.one_pos, 0, Fin.elim0, E2,
    fun i _ => (⟨(2 * i, 2 * i + 1), Nat.lt_succ_self _⟩ : {p : ℕ × ℕ // p.1 < p.2}),
    fun i j => ?_⟩
  refine Iff.trans ?_ (E2_eval _).symm
  show i < j ↔ ∃ z : {p : ℕ × ℕ // p.1 < p.2}, 2 * i + 1 = z.val.1 ∧ z.val.2 = 2 * j
  constructor
  · intro h; exact ⟨⟨(2 * i + 1, 2 * j), by show 2 * i + 1 < 2 * j; omega⟩, rfl, rfl⟩
  · rintro ⟨⟨⟨z1, z2⟩, hz⟩, h1, h2⟩
    have hz' : z1 < z2 := hz
    have e1 : 2 * i + 1 = z1 := h1
    have e2 : z2 = 2 * j := h2
    omega

theorem wti_pog_nat : WeaklyTraceInterprets PairOrderGraph NatOrderStruct := by
  refine ⟨1, Nat.one_pos,
    fun (i : ℕ) _ => (⟨(2 * i, 2 * i + 1), Nat.lt_succ_self _⟩ : {p : ℕ × ℕ // p.1 < p.2}),
    ?_, fun r => ⟨E2, fun t => ?_⟩⟩
  rotate_left
  · change Fin 2 → ℕ at t
    refine Iff.trans ?_ (E2_eval _).symm
    simp only [flattenTuple, Nat.div_one]
    constructor
    · intro h
      have h' : t ⟨0, by decide⟩ < t ⟨1, by decide⟩ := h
      exact ⟨⟨(2 * t ⟨0, by decide⟩ + 1, 2 * t ⟨1, by decide⟩), by
        show 2 * t ⟨0, by decide⟩ + 1 < 2 * t ⟨1, by decide⟩; omega⟩, rfl, rfl⟩
    · rintro ⟨⟨⟨z1, z2⟩, hz⟩, h1, h2⟩
      have hz' : z1 < z2 := hz
      have e1 : 2 * t ⟨0, by decide⟩ + 1 = z1 := h1
      have e2 : z2 = 2 * t ⟨1, by decide⟩ := h2
      show t ⟨0, by decide⟩ < t ⟨1, by decide⟩
      omega
  · intro a b h
    change ℕ at a b
    have h0 := congrArg (fun q : {p : ℕ × ℕ // p.1 < p.2} => q.val.1) (congrFun h 0)
    have h1 : 2 * a = 2 * b := h0
    show @Eq ℕ a b
    omega

end OMA.P_mo_394205

open OMA.P_mo_394205
theorem OMA.solution : type_of% @OMA.S_mo_394205.main := by
  have nt : ¬ TraceDefines PureInfSet PairOrderGraph :=
    fun h => td_stable _ _ h pure_stable op_pog
  refine ⟨⟨td_wtip, wti_wtip, fun M => ?_, td_trans, fun h => ?_⟩, ⟨td_stable, op_iff⟩,
    ⟨qe, sm, pure_stable⟩,
    ⟨wti_pure_pog, op_pog, nt, wti_pog_nat, fun h => pure_stable ((op_iff _).mpr h),
      _, _, PureInfSet, PairOrderGraph, sm, pure_stable, wti_pure_pog, fun h => h op_pog, nt⟩⟩
  · exact iso_td ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩
  · obtain ⟨e⟩ := h; exact iso_td e
