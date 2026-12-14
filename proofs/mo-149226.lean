import OMAStatements.S_mo_149226
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open OMA.S_mo_149226

namespace OMA.P_mo_149226

open FirstOrder Language

lemma realize_eqVars {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {α : Type} {n : ℕ} (f g : Fin n → α) (v : α → M) :
    (eqVars (L := L) f g).Realize v ↔ ∀ i : Fin n, v (f i) = v (g i) := by
  induction n with
  | zero => simp [eqVars, Fin.foldr_zero]
  | succ n ih =>
    simp only [eqVars, Fin.foldr_succ, Formula.realize_inf, Formula.realize_equal,
      Term.realize_var]
    have hih := ih (fun i => f i.succ) (fun i => g i.succ)
    change _ ∧ (eqVars (L := L) (fun i => f i.succ) (fun i => g i.succ)).Realize v ↔ _
    exact ⟨fun ⟨h0, hs⟩ => Fin.forall_fin_succ.2 ⟨h0, hih.1 hs⟩,
      fun h => ⟨h 0, hih.2 (fun i => h i.succ)⟩⟩

lemma realize_eqTuple {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {n : ℕ} (a x : Fin n → M) :
    (eqTuple (L := L) a).Realize (Sum.elim id x) ↔ x = a := by
  simp only [eqTuple, realize_eqVars, Function.comp_apply, Sum.elim_inr, Sum.elim_inl, id_eq]
  exact ⟨funext, fun h i => congrFun h i⟩

lemma tagZero_ne_tagOne {M : Type} [Nontrivial M] : (tagZero : M) ≠ tagOne :=
  Classical.choose_spec (Classical.choose_spec (exists_pair_ne M))

lemma mem_emptySet_iff {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x : Fin (emptySet L M).arity → M) : x ∈ (emptySet L M).ext ↔ False :=
  Iff.rfl

lemma mem_unitSet_iff {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x : Fin (unitSet L M).arity → M) : x ∈ (unitSet L M).ext ↔ True :=
  Formula.realize_top

lemma mem_univSet_iff {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (x : Fin (univSet L M).arity → M) : x ∈ (univSet L M).ext ↔ True :=
  Formula.realize_top

lemma mem_erasePoint_iff {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A : DefSet L M) (a x : Fin A.arity → M) :
    x ∈ (erasePoint A a).ext ↔ x ∈ A.ext ∧ x ≠ a := by
  change (A.formula ⊓ (eqTuple a).not).Realize (Sum.elim id x) ↔ _
  simp only [Formula.realize_inf, Formula.realize_not, realize_eqTuple]
  rfl

lemma mem_eraseTwoPoints_iff {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A : DefSet L M) (a b x : Fin A.arity → M) :
    x ∈ (eraseTwoPoints A a b).ext ↔ (x ∈ A.ext ∧ x ≠ a) ∧ x ≠ b := by
  change (A.formula ⊓ (eqTuple a).not ⊓ (eqTuple b).not).Realize (Sum.elim id x) ↔ _
  simp only [Formula.realize_inf, Formula.realize_not, realize_eqTuple]
  rfl

def disjLeft {m n : ℕ} {M : Type} (x : Fin (1 + (m + n)) → M) : Fin m → M :=
  fun i => x (Fin.natAdd 1 (Fin.castAdd n i))

def disjRight {m n : ℕ} {M : Type} (x : Fin (1 + (m + n)) → M) : Fin n → M :=
  fun j => x (Fin.natAdd 1 (Fin.natAdd m j))

def mkDisj {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    Fin (1 + (m + n)) → M :=
  fun i =>
    if h0 : i.1 = 0 then t
    else if h1 : i.1 - 1 < m then l ⟨i.1 - 1, h1⟩
    else r ⟨i.1 - 1 - m, by omega⟩

lemma mkDisj_zero {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    mkDisj t l r 0 = t := by
  simp [mkDisj]

lemma disjLeft_mkDisj {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    disjLeft (mkDisj t l r) = l := by
  ext i
  simp [disjLeft, mkDisj]

lemma disjRight_mkDisj {m n : ℕ} {M : Type} (t : M) (l : Fin m → M) (r : Fin n → M) :
    disjRight (mkDisj t l r) = r := by
  ext j
  have hj := j.isLt
  simp only [disjRight, mkDisj, Fin.natAdd, Fin.val_mk]
  split_ifs <;> try omega
  congr 1; exact Fin.ext (by dsimp; omega)

lemma mkDisj_eta {m n : ℕ} {M : Type} (x : Fin (1 + (m + n)) → M) :
    mkDisj (x 0) (disjLeft x) (disjRight x) = x := by
  ext i
  simp only [mkDisj, disjLeft, disjRight]
  split_ifs with h0 h1
  · congr 1; ext; exact h0.symm
  · congr 1; ext; simp [Fin.natAdd]; omega
  · congr 1; ext; simp [Fin.natAdd]; omega

lemma mem_disjUnion_iff {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) (x : Fin (1 + (A.arity + B.arity)) → M) :
    x ∈ (disjUnion A B).ext ↔
      (x 0 = tagZero ∧ disjLeft x ∈ A.ext ∧ ∀ j, disjRight x j = tagZero) ∨
      (x 0 = tagOne ∧ (∀ i, disjLeft x i = tagZero) ∧ disjRight x ∈ B.ext) := by
  change (disjUnion A B).formula.Realize (Sum.elim id x) ↔ _
  dsimp only [disjUnion]
  simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_equal,
    Term.realize_var, Formula.realize_relabel, realize_eqVars,
    Sum.elim_inr, Sum.elim_inl, id_eq]
  have hL : Sum.elim id x ∘ Sum.elim Sum.inl
      (fun i => Sum.inr (Fin.natAdd 1 (Fin.castAdd B.arity i))) = Sum.elim id (disjLeft x) := by
    ext s; rcases s with m | i <;> rfl
  have hR : Sum.elim id x ∘ Sum.elim Sum.inl
      (fun j => Sum.inr (Fin.natAdd 1 (Fin.natAdd A.arity j))) = Sum.elim id (disjRight x) := by
    ext s; rcases s with m | j <;> rfl
  rw [hL, hR]
  dsimp only [DefSet.ext]
  tauto

def prodLeft {m n : ℕ} {M : Type} (x : Fin (m + n) → M) : Fin m → M :=
  fun i => x (Fin.castAdd n i)

def prodRight {m n : ℕ} {M : Type} (x : Fin (m + n) → M) : Fin n → M :=
  fun j => x (Fin.natAdd m j)

def mkProd {m n : ℕ} {M : Type} (l : Fin m → M) (r : Fin n → M) : Fin (m + n) → M :=
  fun i => if h : i.1 < m then l ⟨i.1, h⟩ else r ⟨i.1 - m, by omega⟩

lemma prodLeft_mkProd {m n : ℕ} {M : Type} (l : Fin m → M) (r : Fin n → M) :
    prodLeft (mkProd l r) = l := by
  ext i
  simp [prodLeft, mkProd]

lemma prodRight_mkProd {m n : ℕ} {M : Type} (l : Fin m → M) (r : Fin n → M) :
    prodRight (mkProd l r) = r := by
  ext j
  have hj := j.isLt
  simp only [prodRight, mkProd, Fin.natAdd, Fin.val_mk]
  split_ifs <;> try omega
  congr 1; exact Fin.ext (by dsimp; omega)

lemma mkProd_eta {m n : ℕ} {M : Type} (x : Fin (m + n) → M) :
    mkProd (prodLeft x) (prodRight x) = x := by
  ext i
  simp only [mkProd, prodLeft, prodRight]
  split_ifs with h
  · rfl
  · congr 1; ext; simp [Fin.natAdd]; omega

lemma mem_prodSet_iff {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A B : DefSet L M) (x : Fin (A.arity + B.arity) → M) :
    x ∈ (prodSet A B).ext ↔ prodLeft x ∈ A.ext ∧ prodRight x ∈ B.ext := by
  change (prodSet A B).formula.Realize (Sum.elim id x) ↔ _
  dsimp only [prodSet]
  simp only [Formula.realize_inf, Formula.realize_relabel]
  have hL : Sum.elim id x ∘ Sum.elim Sum.inl (fun i => Sum.inr (Fin.castAdd B.arity i)) =
      Sum.elim id (prodLeft x) := by
    ext s; rcases s with m | i <;> rfl
  have hR : Sum.elim id x ∘ Sum.elim Sum.inl (fun j => Sum.inr (Fin.natAdd A.arity j)) =
      Sum.elim id (prodRight x) := by
    ext s; rcases s with m | j <;> rfl
  rw [hL, hR]
  rfl

noncomputable def defBijToEquiv {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {A B : DefSet L M} (f : DefBijection A B) : A.ext ≃ B.ext where
  toFun x := ⟨Classical.choose (f.left_unique x.1 x.2),
    f.graph_mem_right x.1 _ (Classical.choose_spec (f.left_unique x.1 x.2)).1⟩
  invFun y := ⟨Classical.choose (f.right_unique y.1 y.2),
    f.graph_mem_left _ y.1 (Classical.choose_spec (f.right_unique y.1 y.2)).1⟩
  left_inv x := by
    ext1
    have h1 := (Classical.choose_spec (f.left_unique x.1 x.2)).1
    have h2 := (Classical.choose_spec (f.right_unique _ (f.graph_mem_right x.1 _ h1))).2
    exact (h2 x.1 h1).symm
  right_inv y := by
    ext1
    have h1 := (Classical.choose_spec (f.right_unique y.1 y.2)).1
    have h2 := (Classical.choose_spec (f.left_unique _ (f.graph_mem_left _ y.1 h1))).2
    exact (h2 y.1 h1).symm

noncomputable def disjExtEquiv' {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) : (disjUnion A B).ext ≃ A.ext ⊕ B.ext := by
  classical
  refine
    { toFun := fun ⟨x, hx⟩ =>
        if h : x 0 = tagZero then
          Sum.inl ⟨disjLeft x, by
            rw [mem_disjUnion_iff] at hx
            rcases hx with ⟨_, hA, _⟩ | ⟨hx1, _⟩
            · exact hA
            · exact absurd (h.symm.trans hx1) tagZero_ne_tagOne⟩
        else
          Sum.inr ⟨disjRight x, by
            rw [mem_disjUnion_iff] at hx
            rcases hx with ⟨hx0, _⟩ | ⟨_, _, hB⟩
            · exact absurd hx0 h
            · exact hB⟩
      invFun := Sum.elim
        (fun a => ⟨mkDisj tagZero a.1 (fun _ => tagZero), by
          rw [mem_disjUnion_iff]; left
          exact ⟨mkDisj_zero _ _ _, by simp [disjLeft_mkDisj, a.2],
            fun j => congrFun (disjRight_mkDisj _ _ _) j⟩⟩)
        (fun b => ⟨mkDisj tagOne (fun _ => tagZero) b.1, by
          rw [mem_disjUnion_iff]; right
          exact ⟨mkDisj_zero _ _ _, fun i => congrFun (disjLeft_mkDisj _ _ _) i,
            by simp [disjRight_mkDisj, b.2]⟩⟩)
      left_inv := fun ⟨x, hx⟩ => by
        rw [mem_disjUnion_iff] at hx
        dsimp only
        split_ifs with h
        · rcases hx with ⟨_, _, hxr⟩ | ⟨hx1, _⟩
          · ext1; dsimp only; conv_rhs => rw [← mkDisj_eta x, h, funext hxr]
            rfl
          · exact absurd (h.symm.trans hx1) tagZero_ne_tagOne
        · rcases hx with ⟨hx0, _⟩ | ⟨hx1, hxl, _⟩
          · exact absurd hx0 h
          · ext1; dsimp only; conv_rhs => rw [← mkDisj_eta x, hx1, funext hxl]
            rfl
      right_inv := fun s => by
        rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
        · simp [mkDisj_zero, disjLeft_mkDisj]
        · simp [mkDisj_zero, tagZero_ne_tagOne.symm, disjRight_mkDisj] }

def prodExtEquiv' {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (A B : DefSet L M) : (prodSet A B).ext ≃ A.ext × B.ext where
  toFun x := ⟨⟨prodLeft x.1, (mem_prodSet_iff A B x.1).1 x.2 |>.1⟩,
    ⟨prodRight x.1, (mem_prodSet_iff A B x.1).1 x.2 |>.2⟩⟩
  invFun p := ⟨mkProd p.1.1 p.2.1, (mem_prodSet_iff A B _).2
    ⟨by simpa [prodLeft_mkProd] using p.1.2, by simpa [prodRight_mkProd] using p.2.2⟩⟩
  left_inv x := by ext1; exact mkProd_eta x.1
  right_inv p := by
    ext1
    · ext1; exact prodLeft_mkProd p.1.1 p.2.1
    · ext1; exact prodRight_mkProd p.1.1 p.2.1

def defBij_empty_of_isEmpty {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {A : DefSet L M} (hA : ∀ x, x ∉ A.ext) : DefBijection A (emptySet L M) where
  graph := ⊥
  graph_mem_left _ _ h := False.elim h
  graph_mem_right _ _ h := False.elim h
  left_unique x hx := False.elim (hA x hx)
  right_unique _ hy := False.elim hy

def defBij_of_same_ext {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {n : ℕ} {φ ψ : L.Formula (M ⊕ Fin n)}
    (h : ∀ x : Fin n → M, x ∈ (DefSet.mk n φ).ext ↔ x ∈ (DefSet.mk n ψ).ext) :
    DefBijection ⟨n, φ⟩ ⟨n, ψ⟩ where
  graph := φ.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
    eqVars (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i))
  graph_mem_left x y hxy := by
    have hcomp : Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) =
        Sum.elim id x := by ext s; rcases s with m | i <;> rfl
    simp only [Formula.realize_inf, Formula.realize_relabel, hcomp] at hxy
    exact hxy.1
  graph_mem_right x y hxy := by
    have hcomp : Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) =
        Sum.elim id x := by ext s; rcases s with m | i <;> rfl
    simp only [Formula.realize_inf, Formula.realize_relabel, realize_eqVars,
      Sum.elim_inr, Sum.elim_inl, hcomp] at hxy
    have hxy' : x = y := funext hxy.2
    rw [← hxy']
    exact (h x).1 hxy.1
  left_unique x hx := by
    refine ⟨x, ?_, fun y hy => ?_⟩
    · have hcomp : Sum.elim id (Sum.elim x x) ∘ Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) =
          Sum.elim id x := by ext s; rcases s with m | i <;> rfl
      simp only [Formula.realize_inf, Formula.realize_relabel, realize_eqVars,
        Sum.elim_inr, Sum.elim_inl, hcomp]
      exact ⟨hx, fun _ => trivial⟩
    · simp only [Formula.realize_inf, realize_eqVars, Sum.elim_inr, Sum.elim_inl] at hy
      exact (funext hy.2).symm
  right_unique y hy := by
    refine ⟨y, ?_, fun x hx => ?_⟩
    · have hcomp : Sum.elim id (Sum.elim y y) ∘ Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) =
          Sum.elim id y := by ext s; rcases s with m | i <;> rfl
      simp only [Formula.realize_inf, Formula.realize_relabel, realize_eqVars,
        Sum.elim_inr, Sum.elim_inl, hcomp]
      exact ⟨(h y).2 hy, fun _ => trivial⟩
    · simp only [Formula.realize_inf, realize_eqVars, Sum.elim_inr, Sum.elim_inl] at hx
      exact funext hx.2

noncomputable def defBij_disjUnion_empty_empty {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] :
    DefBijection (disjUnion (emptySet L M) (emptySet L M)) (emptySet L M) :=
  defBij_empty_of_isEmpty (fun x hx => by
    rw [mem_disjUnion_iff] at hx
    rcases hx with ⟨_, h1, _⟩ | ⟨_, _, h2⟩
    · exact h1
    · exact h2)

noncomputable def defBij_disjUnion_empty_right {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] (A : DefSet L M) :
    DefBijection (disjUnion A (emptySet L M)) A := by
  haveI : IsEmpty (emptySet L M).ext := ⟨fun ⟨_, h⟩ => h⟩
  exact DefBijection.ofEquiv
    ((disjExtEquiv' A (emptySet L M)).trans
      (Equiv.sumEmpty A.ext (emptySet L M).ext))
    ((Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagZero)) ⊓
      A.formula.relabel (Sum.elim Sum.inl
        (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd (emptySet L M).arity i))))) ⊓
      eqVars (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd A.arity j))))
        (fun _ => Sum.inl tagZero) ⊓
      eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd (emptySet L M).arity i))))
        (fun i => Sum.inr (Sum.inr i)))
    (fun x y => by
      simp only [Formula.realize_inf, Formula.realize_equal, Term.realize_var,
        Formula.realize_relabel, realize_eqVars, Sum.elim_inr, Sum.elim_inl, id_eq]
      have hAL : Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl
          (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd (emptySet L M).arity i)))) =
          Sum.elim id (disjLeft x) := by ext s; rcases s with m | i <;> rfl
      rw [hAL]
      constructor
      · rintro ⟨⟨⟨hx0, hA⟩, hxr⟩, heq⟩
        have hx : x ∈ (disjUnion A (emptySet L M)).ext := by
          rw [mem_disjUnion_iff]; left; exact ⟨hx0, hA, hxr⟩
        refine ⟨hx, ?_⟩
        dsimp only [Equiv.trans_apply, disjExtEquiv', Equiv.coe_fn_mk]
        rw [dif_pos hx0]
        exact (funext heq).symm
      · rintro ⟨hx, rfl⟩
        rw [mem_disjUnion_iff] at hx
        rcases hx with ⟨hx0, hA, hxr⟩ | ⟨_, _, hB⟩
        · dsimp only [Equiv.trans_apply, disjExtEquiv', Equiv.coe_fn_mk]
          rw [dif_pos hx0]
          exact ⟨⟨⟨hx0, hA⟩, hxr⟩, fun _ => rfl⟩
        · exact False.elim hB)

noncomputable def defBij_disjUnion_empty_left {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] (A : DefSet L M) :
    DefBijection (disjUnion (emptySet L M) A) A := by
  haveI : IsEmpty (emptySet L M).ext := ⟨fun ⟨_, h⟩ => h⟩
  exact DefBijection.ofEquiv
    ((disjExtEquiv' (emptySet L M) A).trans
      (Equiv.emptySum (emptySet L M).ext A.ext))
    ((Term.var (Sum.inr (Sum.inl 0))).equal (Term.var (Sum.inl tagOne)) ⊓
      eqVars (fun i => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.castAdd A.arity i))))
        (fun _ => Sum.inl tagZero) ⊓
      A.formula.relabel (Sum.elim Sum.inl
        (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd (emptySet L M).arity j))))) ⊓
      eqVars (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd (emptySet L M).arity j))))
        (fun j => Sum.inr (Sum.inr j)))
    (fun x y => by
      simp only [Formula.realize_inf, Formula.realize_equal, Term.realize_var,
        Formula.realize_relabel, realize_eqVars, Sum.elim_inr, Sum.elim_inl, id_eq]
      have hAR : Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl
          (fun j => Sum.inr (Sum.inl (Fin.natAdd 1 (Fin.natAdd (emptySet L M).arity j)))) =
          Sum.elim id (disjRight x) := by ext s; rcases s with m | j <;> rfl
      rw [hAR]
      constructor
      · rintro ⟨⟨⟨hx0, hxl⟩, hA⟩, heq⟩
        have hx : x ∈ (disjUnion (emptySet L M) A).ext := by
          rw [mem_disjUnion_iff]; right; exact ⟨hx0, hxl, hA⟩
        refine ⟨hx, ?_⟩
        dsimp only [Equiv.trans_apply, disjExtEquiv', Equiv.coe_fn_mk]
        rw [dif_neg (fun h => tagZero_ne_tagOne (h.symm.trans hx0))]
        exact (funext heq).symm
      · rintro ⟨hx, rfl⟩
        rw [mem_disjUnion_iff] at hx
        rcases hx with ⟨_, hE, _⟩ | ⟨hx0, hxl, hA⟩
        · exact False.elim hE
        · dsimp only [Equiv.trans_apply, disjExtEquiv', Equiv.coe_fn_mk]
          rw [dif_neg (fun h => tagZero_ne_tagOne (h.symm.trans hx0))]
          exact ⟨⟨⟨hx0, hxl⟩, hA⟩, fun _ => rfl⟩)

def defBij_prodSet_empty_empty {L : Language.{0, 0}} {M : Type} [L.Structure M] :
    DefBijection (prodSet (emptySet L M) (emptySet L M)) (emptySet L M) :=
  defBij_empty_of_isEmpty (fun x hx => by
    rw [mem_prodSet_iff] at hx
    exact hx.1)

noncomputable def defBij_disjUnion_prodSet_empty_left {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] (A B : DefSet L M) :
    DefBijection (disjUnion (prodSet A (emptySet L M)) (prodSet (emptySet L M) B))
      (emptySet L M) :=
  defBij_empty_of_isEmpty (fun x hx => by
    rw [mem_disjUnion_iff] at hx
    rcases hx with ⟨_, h1, _⟩ | ⟨_, _, h2⟩
    · rw [mem_prodSet_iff] at h1; exact h1.2
    · rw [mem_prodSet_iff] at h2; exact h2.1)

noncomputable def defBij_erasePoint_add_unit {L : Language.{0, 0}} {M : Type}
    [L.Structure M] [Nontrivial M] {A : DefSet L M} {a : Fin A.arity → M} (ha : a ∈ A.ext) :
    DefBijection A (disjUnion (erasePoint A a) (unitSet L M)) := by
  let g1 : L.Formula (M ⊕ (Fin A.arity ⊕ Fin (disjUnion (erasePoint A a) (unitSet L M)).arity)) :=
    A.formula.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
    (eqTuple a).not.relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
    (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagZero)) ⊓
    eqVars (fun i => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd 0 i))))
      (fun i => Sum.inr (Sum.inl i))
  let g2 : L.Formula (M ⊕ (Fin A.arity ⊕ Fin (disjUnion (erasePoint A a) (unitSet L M)).arity)) :=
    (eqTuple a).relabel (Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i))) ⊓
    (Term.var (Sum.inr (Sum.inr 0))).equal (Term.var (Sum.inl tagOne)) ⊓
    eqVars (fun i => Sum.inr (Sum.inr (Fin.natAdd 1 (Fin.castAdd 0 i))))
      (fun _ => Sum.inl tagZero)
  have hrelA : ∀ (x : Fin A.arity → M) (y : Fin (disjUnion (erasePoint A a) (unitSet L M)).arity → M),
      Sum.elim id (Sum.elim x y) ∘ Sum.elim Sum.inl (fun i => Sum.inr (Sum.inl i)) = Sum.elim id x := by
    intro x y; ext s; rcases s with m | i <;> rfl
  refine
    { graph := g1 ⊔ g2
      graph_mem_left := fun x y h => by
        dsimp only [g1, g2] at h
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
          Formula.realize_not, Formula.realize_equal, Term.realize_var, realize_eqVars,
          Sum.elim_inr, Sum.elim_inl, id_eq, hrelA, realize_eqTuple] at h
        rcases h with ⟨⟨⟨hxA, _⟩, _⟩, _⟩ | ⟨⟨hxa, _⟩, _⟩
        · exact hxA
        · rw [hxa]; exact ha
      graph_mem_right := fun x y h => by
        dsimp only [g1, g2] at h
        simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
          Formula.realize_not, Formula.realize_equal, Term.realize_var, realize_eqVars,
          Sum.elim_inr, Sum.elim_inl, id_eq, hrelA, realize_eqTuple] at h
        rw [mem_disjUnion_iff]
        rcases h with ⟨⟨⟨hxA, hxa⟩, hy0⟩, heq⟩ | ⟨⟨hxa, hy0⟩, heq⟩
        · left
          refine ⟨hy0, ?_, fun j => Fin.elim0 j⟩
          have hdl : disjLeft y = x := funext heq
          exact (mem_erasePoint_iff A a (disjLeft y)).2 ⟨hdl ▸ hxA, hdl ▸ hxa⟩
        · right
          refine ⟨hy0, heq, ?_⟩
          exact Formula.realize_top.2 trivial
      left_unique := fun x hx => by
        by_cases hxa : x = a
        · refine ⟨mkDisj tagOne (fun _ => tagZero) Fin.elim0, ?_, fun y hy => ?_⟩
          · dsimp only [g1, g2]
            simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
              Formula.realize_not, Formula.realize_equal, Term.realize_var, realize_eqVars,
              Sum.elim_inr, Sum.elim_inl, id_eq, hrelA, realize_eqTuple, mkDisj_zero]
            right
            exact ⟨⟨hxa, rfl⟩, fun i => congrFun (disjLeft_mkDisj tagOne (fun _ => tagZero) Fin.elim0) i⟩
          · dsimp only [g1, g2] at hy
            simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
              Formula.realize_not, Formula.realize_equal, Term.realize_var, realize_eqVars,
              Sum.elim_inr, Sum.elim_inl, id_eq, hrelA, realize_eqTuple] at hy
            rcases hy with ⟨⟨⟨_, hne⟩, _⟩, _⟩ | ⟨⟨_, hy0⟩, hdl⟩
            · exact absurd hxa hne
            · rw [← mkDisj_eta y, hy0, show disjLeft y = fun _ => tagZero from funext hdl,
                show disjRight y = Fin.elim0 from funext fun i => Fin.elim0 (Fin.cast rfl i)]
        · refine ⟨mkDisj tagZero x Fin.elim0, ?_, fun y hy => ?_⟩
          · dsimp only [g1, g2]
            simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
              Formula.realize_not, Formula.realize_equal, Term.realize_var, realize_eqVars,
              Sum.elim_inr, Sum.elim_inl, id_eq, hrelA, realize_eqTuple, mkDisj_zero]
            left
            exact ⟨⟨⟨hx, hxa⟩, rfl⟩, fun i => congrFun (disjLeft_mkDisj tagZero x Fin.elim0) i⟩
          · dsimp only [g1, g2] at hy
            simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
              Formula.realize_not, Formula.realize_equal, Term.realize_var, realize_eqVars,
              Sum.elim_inr, Sum.elim_inl, id_eq, hrelA, realize_eqTuple] at hy
            rcases hy with ⟨⟨⟨_, _⟩, hy0⟩, hdl⟩ | ⟨⟨heq, _⟩, _⟩
            · rw [← mkDisj_eta y, hy0, show disjLeft y = x from funext hdl,
                show disjRight y = Fin.elim0 from funext fun i => Fin.elim0 (Fin.cast rfl i)]
            · exact absurd heq hxa
      right_unique := fun y hy => by
        rw [mem_disjUnion_iff] at hy
        rcases hy with ⟨hy0, hyl, _⟩ | ⟨hy0, hyl, _⟩
        · have hyl' := (mem_erasePoint_iff A a (disjLeft y)).1 hyl
          refine ⟨disjLeft y, ?_, fun x hx => ?_⟩
          · dsimp only [g1, g2]
            simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
              Formula.realize_not, Formula.realize_equal, Term.realize_var, realize_eqVars,
              Sum.elim_inr, Sum.elim_inl, id_eq, hrelA, realize_eqTuple]
            left
            exact ⟨⟨⟨hyl'.1, hyl'.2⟩, hy0⟩, fun _ => rfl⟩
          · dsimp only [g1, g2] at hx
            simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
              Formula.realize_not, Formula.realize_equal, Term.realize_var, realize_eqVars,
              Sum.elim_inr, Sum.elim_inl, id_eq, hrelA, realize_eqTuple] at hx
            rcases hx with ⟨⟨⟨_, _⟩, _⟩, heq⟩ | ⟨⟨_, hy1⟩, _⟩
            · exact (funext heq).symm
            · exact absurd (hy0.symm.trans hy1) tagZero_ne_tagOne
        · refine ⟨a, ?_, fun x hx => ?_⟩
          · dsimp only [g1, g2]
            simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
              Formula.realize_not, Formula.realize_equal, Term.realize_var, realize_eqVars,
              Sum.elim_inr, Sum.elim_inl, id_eq, hrelA, realize_eqTuple]
            right
            exact ⟨⟨trivial, hy0⟩, hyl⟩
          · dsimp only [g1, g2] at hx
            simp only [Formula.realize_sup, Formula.realize_inf, Formula.realize_relabel,
              Formula.realize_not, Formula.realize_equal, Term.realize_var, realize_eqVars,
              Sum.elim_inr, Sum.elim_inl, id_eq, hrelA, realize_eqTuple] at hx
            rcases hx with ⟨⟨⟨_, _⟩, hy0'⟩, _⟩ | ⟨⟨hxa, _⟩, _⟩
            · exact absurd (hy0'.symm.trans hy0) tagZero_ne_tagOne
            · exact hxa }

lemma classOf_empty {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M] :
    classOf (emptySet L M) = 0 :=
  rfl

lemma classOf_unit {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M] :
    classOf (unitSet L M) = 1 :=
  rfl

lemma classOf_congr {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    {A B : DefSet L M} (h : Nonempty (DefBijection A B)) :
    classOf A = classOf B := by
  have hq : Quotient.mk (K0Setoid L M) A = Quotient.mk (K0Setoid L M) B := Quotient.sound h
  dsimp only [classOf]
  rw [hq]

lemma k0_mk_pair_eq_left {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (s : Setoid (K0Monoid L M × K0Monoid L M)) (a b₁ b₂ : K0Monoid L M) (hb : b₁ = b₂) :
    @Quotient.mk _ s (a, b₁) = @Quotient.mk _ s (a, b₂) :=
  hb ▸ rfl

lemma k0_mk_pair_eq_both {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (s : Setoid (K0Monoid L M × K0Monoid L M)) (a₁ a₂ b₁ b₂ : K0Monoid L M)
    (ha : a₁ = a₂) (hb : b₁ = b₂) :
    @Quotient.mk _ s (a₁, b₁) = @Quotient.mk _ s (a₂, b₂) :=
  ha ▸ hb ▸ rfl

lemma classOf_disjUnion {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) : classOf (disjUnion A B) = classOf A + classOf B := by
  have h0 : Quotient.mk (K0Setoid L M) (emptySet L M) =
      Quotient.mk (K0Setoid L M) (disjUnion (emptySet L M) (emptySet L M)) :=
    (Quotient.sound (s := K0Setoid L M) ⟨defBij_disjUnion_empty_empty⟩).symm
  exact k0_mk_pair_eq_left _ _ _ _ h0

lemma classOf_prodSet {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) : classOf (prodSet A B) = classOf A * classOf B := by
  have h1 : Quotient.mk (K0Setoid L M) (prodSet A B) =
      Quotient.mk (K0Setoid L M) (disjUnion (prodSet A B) (prodSet (emptySet L M) (emptySet L M))) :=
    (Quotient.sound (s := K0Setoid L M)
      ⟨(disjUnionCongr (DefBijection.refl (prodSet A B)) defBij_prodSet_empty_empty).trans
        (defBij_disjUnion_empty_right (prodSet A B))⟩).symm
  have h2 : Quotient.mk (K0Setoid L M) (emptySet L M) =
      Quotient.mk (K0Setoid L M) (disjUnion (prodSet A (emptySet L M)) (prodSet (emptySet L M) B)) :=
    (Quotient.sound (s := K0Setoid L M) ⟨defBij_disjUnion_prodSet_empty_left A B⟩).symm
  exact k0_mk_pair_eq_both _ _ _ _ _ h1 h2

lemma classOf_sub_eq_mk {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    (A B : DefSet L M) :
    @Quotient.mk _ _ (Quotient.mk (K0Setoid L M) A, Quotient.mk (K0Setoid L M) B) =
      classOf A - classOf B := by
  have h1 : Quotient.mk (K0Setoid L M) A =
      Quotient.mk (K0Setoid L M) (disjUnion A (emptySet L M)) :=
    (Quotient.sound (s := K0Setoid L M) ⟨defBij_disjUnion_empty_right A⟩).symm
  have h2 : Quotient.mk (K0Setoid L M) B =
      Quotient.mk (K0Setoid L M) (disjUnion (emptySet L M) B) :=
    (Quotient.sound (s := K0Setoid L M) ⟨defBij_disjUnion_empty_left B⟩).symm
  exact k0_mk_pair_eq_both _ _ _ _ _ h1 h2

noncomputable def k0LiftHom {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    {R : Type} [CommRing R] (χ : WeakEulerChar L M R) : K₀ L M →+* R where
  toFun := Quotient.lift
    (fun p : K0Monoid L M × K0Monoid L M =>
      Quotient.lift χ.toFun (fun _ _ h => χ.map_bijection h) p.1 -
      Quotient.lift χ.toFun (fun _ _ h => χ.map_bijection h) p.2)
    (fun p q h => by
      obtain ⟨e, he⟩ := h
      obtain ⟨A1, hA1⟩ := Quotient.exists_rep p.1
      obtain ⟨A2, hA2⟩ := Quotient.exists_rep p.2
      obtain ⟨B1, hB1⟩ := Quotient.exists_rep q.1
      obtain ⟨B2, hB2⟩ := Quotient.exists_rep q.2
      obtain ⟨E, hE⟩ := Quotient.exists_rep e
      rw [← hA1, ← hA2, ← hB1, ← hB2, ← hE] at he
      rw [← hA1, ← hA2, ← hB1, ← hB2]
      have hbij : Nonempty (DefBijection (disjUnion (disjUnion A1 B2) E)
          (disjUnion (disjUnion B1 A2) E)) := Quotient.exact he
      have hχ := χ.map_bijection hbij
      simp only [χ.map_disjUnion] at hχ
      change χ.toFun A1 - χ.toFun A2 = χ.toFun B1 - χ.toFun B2
      exact sub_eq_sub_iff_add_eq_add.mpr (add_right_cancel hχ))
  map_one' := by
    change χ.toFun (unitSet L M) - χ.toFun (emptySet L M) = 1
    rw [χ.map_unit, χ.map_empty, sub_zero]
  map_mul' x y := by
    obtain ⟨p, hp⟩ := Quotient.exists_rep x
    obtain ⟨q, hq⟩ := Quotient.exists_rep y
    obtain ⟨A1, hA1⟩ := Quotient.exists_rep p.1
    obtain ⟨A2, hA2⟩ := Quotient.exists_rep p.2
    obtain ⟨B1, hB1⟩ := Quotient.exists_rep q.1
    obtain ⟨B2, hB2⟩ := Quotient.exists_rep q.2
    rw [← hp, ← hq, ← Prod.eta p, ← Prod.eta q, ← hA1, ← hA2, ← hB1, ← hB2]
    change χ.toFun (disjUnion (prodSet A1 B1) (prodSet A2 B2)) -
        χ.toFun (disjUnion (prodSet A1 B2) (prodSet A2 B1)) =
      (χ.toFun A1 - χ.toFun A2) * (χ.toFun B1 - χ.toFun B2)
    rw [χ.map_disjUnion, χ.map_disjUnion, χ.map_prodSet, χ.map_prodSet, χ.map_prodSet, χ.map_prodSet]
    ring
  map_zero' := by
    change χ.toFun (emptySet L M) - χ.toFun (emptySet L M) = 0
    exact sub_self _
  map_add' x y := by
    obtain ⟨p, hp⟩ := Quotient.exists_rep x
    obtain ⟨q, hq⟩ := Quotient.exists_rep y
    obtain ⟨A1, hA1⟩ := Quotient.exists_rep p.1
    obtain ⟨A2, hA2⟩ := Quotient.exists_rep p.2
    obtain ⟨B1, hB1⟩ := Quotient.exists_rep q.1
    obtain ⟨B2, hB2⟩ := Quotient.exists_rep q.2
    rw [← hp, ← hq, ← Prod.eta p, ← Prod.eta q, ← hA1, ← hA2, ← hB1, ← hB2]
    change χ.toFun (disjUnion A1 B1) - χ.toFun (disjUnion A2 B2) =
      (χ.toFun A1 - χ.toFun A2) + (χ.toFun B1 - χ.toFun B2)
    rw [χ.map_disjUnion, χ.map_disjUnion]
    ring

lemma k0LiftHom_classOf {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    {R : Type} [CommRing R] (χ : WeakEulerChar L M R) (A : DefSet L M) :
    k0LiftHom χ (classOf A) = χ.toFun A := by
  change χ.toFun A - χ.toFun (emptySet L M) = χ.toFun A
  rw [χ.map_empty, sub_zero]

lemma k0_universal (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M]
    (R : Type) [CommRing R] (χ : WeakEulerChar L M R) :
    ∃! f : K₀ L M →+* R, ∀ A : DefSet L M, f (classOf A) = χ.toFun A := by
  refine ⟨k0LiftHom χ, k0LiftHom_classOf χ, fun f hf => ?_⟩
  ext x
  obtain ⟨p, hp⟩ := Quotient.exists_rep x
  obtain ⟨A, hA⟩ := Quotient.exists_rep p.1
  obtain ⟨B, hB⟩ := Quotient.exists_rep p.2
  have hx : x = classOf A - classOf B := by
    rw [← hp, ← Prod.eta p, ← hA, ← hB]
    exact classOf_sub_eq_mk A B
  rw [hx, map_sub, map_sub, hf A, hf B, k0LiftHom_classOf, k0LiftHom_classOf]

lemma k0_subsingleton_iff (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M] :
    Subsingleton (K₀ L M) ↔
      ∃ (A : DefSet L M) (a : Fin A.arity → M),
        a ∈ A.ext ∧ Nonempty (DefBijection A (erasePoint A a)) := by
  constructor
  · intro hsub
    have h10 : (1 : K₀ L M) = 0 := Subsingleton.elim 1 0
    obtain ⟨e, he⟩ := Quotient.exact h10
    obtain ⟨E, hE⟩ := Quotient.exists_rep e
    rw [← hE] at he
    have hbij : Nonempty (DefBijection (disjUnion (disjUnion (unitSet L M) (emptySet L M)) E)
        (disjUnion (disjUnion (emptySet L M) (emptySet L M)) E)) := Quotient.exact he
    let A : DefSet L M := disjUnion (disjUnion (unitSet L M) (emptySet L M)) E
    let B : DefSet L M := disjUnion (disjUnion (emptySet L M) (emptySet L M)) E
    let a0_inner : Fin (disjUnion (unitSet L M) (emptySet L M)).arity → M :=
      mkDisj tagZero (fun i => Fin.elim0 (Fin.cast rfl i)) (fun _ => tagZero)
    let a0 : Fin A.arity → M := mkDisj tagZero a0_inner (fun _ => tagZero)
    refine ⟨A, a0, ?_, ?_⟩
    · rw [mem_disjUnion_iff]; left
      refine ⟨mkDisj_zero _ _ _, ?_, fun j => congrFun (disjRight_mkDisj _ _ _) j⟩
      rw [disjLeft_mkDisj, mem_disjUnion_iff]; left
      exact ⟨mkDisj_zero _ _ _, Formula.realize_top.2 trivial,
        fun j => congrFun (disjRight_mkDisj _ _ _) j⟩
    · obtain ⟨f⟩ := hbij
      have hsame : ∀ x : Fin A.arity → M, x ∈ (erasePoint A a0).ext ↔ x ∈ B.ext := by
        intro x
        rw [mem_erasePoint_iff]
        constructor
        · rintro ⟨hxA, hne⟩
          dsimp only [A] at hxA
          rw [mem_disjUnion_iff] at hxA
          rcases hxA with ⟨hx0, hxl, hxr⟩ | ⟨hx0, hxl, hxE⟩
          · rw [mem_disjUnion_iff] at hxl
            rcases hxl with ⟨hxl0, _, hxlr⟩ | ⟨_, _, hE⟩
            · exfalso
              apply hne
              rw [← mkDisj_eta x, hx0, funext hxr]
              congr 1
              rw [← mkDisj_eta (disjLeft x), hxl0, funext hxlr]
              exact congrArg (mkDisj tagZero · (fun _ => tagZero))
                (funext fun i => Fin.elim0 (Fin.cast rfl i))
            · exact False.elim hE
          · dsimp only [B]
            exact (mem_disjUnion_iff (disjUnion (emptySet L M) (emptySet L M)) E x).2
              (Or.inr ⟨hx0, hxl, hxE⟩)
        · intro hxB
          dsimp only [B] at hxB
          rcases (mem_disjUnion_iff (disjUnion (emptySet L M) (emptySet L M)) E x).1 hxB with
            ⟨_, hB1, _⟩ | ⟨hx0, hxl, hxE⟩
          · rcases (mem_disjUnion_iff (emptySet L M) (emptySet L M) _).1 hB1 with
              ⟨_, hE1, _⟩ | ⟨_, _, hE2⟩
            · exact False.elim hE1
            · exact False.elim hE2
          · refine ⟨?_, ?_⟩
            · dsimp only [A]
              exact (mem_disjUnion_iff (disjUnion (unitSet L M) (emptySet L M)) E x).2
                (Or.inr ⟨hx0, hxl, hxE⟩)
            · intro heq
              have h0 : x 0 = a0 0 := congrFun heq 0
              exact tagZero_ne_tagOne (hx0.symm.trans (h0.trans (mkDisj_zero _ _ _))).symm
      exact ⟨f.trans (defBij_of_same_ext hsame).symm⟩
  · rintro ⟨A, a, ha, ⟨f⟩⟩
    have h1 : classOf A = classOf (erasePoint A a) + 1 := by
      rw [classOf_congr ⟨defBij_erasePoint_add_unit ha⟩, classOf_disjUnion, classOf_unit]
    have h2 : classOf A = classOf (erasePoint A a) := classOf_congr ⟨f⟩
    have h01 : (0 : K₀ L M) = 1 := by
      have h3 : classOf (erasePoint A a) + 0 = classOf (erasePoint A a) + 1 := by
        calc classOf (erasePoint A a) + 0 = classOf (erasePoint A a) := add_zero _
          _ = classOf A := h2.symm
          _ = classOf (erasePoint A a) + 1 := h1
      exact add_left_cancel h3
    exact subsingleton_of_zero_eq_one h01

def succBij : DefBijection (⟨1, (⊤ : succLang.Formula (ℕ ⊕ Fin 1))⟩ : DefSet succLang ℕ)
    ⟨1, (⊤ : succLang.Formula (ℕ ⊕ Fin 1)) ⊓ (eqTuple (fun _ => (0 : ℕ))).not⟩ where
  graph := (Term.func (L := succLang) (l := 1)
      (by dsimp [succLang]; exact () : succLang.Functions 1)
      (fun _ => Term.var (Sum.inr (Sum.inl (0 : Fin 1))))).equal
    (Term.var (Sum.inr (Sum.inr (0 : Fin 1))))
  graph_mem_left _ _ _ := Formula.realize_top.2 trivial
  graph_mem_right x y h := by
    have hfun : ∀ (g : succLang.Functions 1) (z : Fin 1 → ℕ),
        Structure.funMap g z = Nat.succ (z 0) :=
      fun _ z => by
        change (if h : (1 : ℕ) = 1 then fun x => Nat.succ (x (Fin.cast h.symm 0)) else
          Empty.elim _) z = _
        rw [dif_pos rfl]; rfl
    simp only [Formula.realize_equal, Term.realize_func, Term.realize_var,
      Sum.elim_inr, Sum.elim_inl, hfun] at h
    refine (mem_erasePoint_iff ⟨1, ⊤⟩ (fun _ => 0) y).2 ⟨Formula.realize_top.2 trivial, ?_⟩
    intro hy0
    have hy00 : y 0 = 0 := congrFun hy0 0
    omega
  left_unique x _ := by
    have hfun : ∀ (g : succLang.Functions 1) (z : Fin 1 → ℕ),
        Structure.funMap g z = Nat.succ (z 0) :=
      fun _ z => by
        change (if h : (1 : ℕ) = 1 then fun x => Nat.succ (x (Fin.cast h.symm 0)) else
          Empty.elim _) z = _
        rw [dif_pos rfl]; rfl
    refine ⟨fun _ => Nat.succ (x 0), ?_, fun y hy => ?_⟩
    · simp only [Formula.realize_equal, Term.realize_func, Term.realize_var,
        Sum.elim_inr, Sum.elim_inl, hfun]
    · simp only [Formula.realize_equal, Term.realize_func, Term.realize_var,
        Sum.elim_inr, Sum.elim_inl, hfun] at hy
      ext i
      rw [Fin.eq_zero i, hy]
  right_unique y hy := by
    have hfun : ∀ (g : succLang.Functions 1) (z : Fin 1 → ℕ),
        Structure.funMap g z = Nat.succ (z 0) :=
      fun _ z => by
        change (if h : (1 : ℕ) = 1 then fun x => Nat.succ (x (Fin.cast h.symm 0)) else
          Empty.elim _) z = _
        rw [dif_pos rfl]; rfl
    have hy' := (mem_erasePoint_iff ⟨1, ⊤⟩ (fun _ => 0) y).1 hy
    have hy0 : y 0 ≠ 0 := by
      intro h0
      apply hy'.2
      ext i
      rw [Fin.eq_zero i, h0]
    refine ⟨fun _ => y 0 - 1, ?_, fun x hx => ?_⟩
    · simp only [Formula.realize_equal, Term.realize_func, Term.realize_var,
        Sum.elim_inr, Sum.elim_inl, hfun]
      omega
    · simp only [Formula.realize_equal, Term.realize_func, Term.realize_var,
        Sum.elim_inr, Sum.elim_inl, hfun] at hx
      ext i
      rw [Fin.eq_zero i]
      omega

lemma k0_succNat_subsingleton : Subsingleton (K₀ succLang ℕ) := by
  rw [k0_subsingleton_iff]
  exact ⟨univSet succLang ℕ, fun _ => 0, Formula.realize_top.2 trivial, ⟨succBij⟩⟩

section FiniteSection
open Classical

lemma classOf_eq_card_of_finite {L : Language.{0, 0}} {M : Type} [L.Structure M] [Nontrivial M]
    [Fintype M] :
    ∀ (n : ℕ) (A : DefSet L M), Fintype.card A.ext = n →
      classOf A = (n : K₀ L M) := by
  intro n
  induction n with
  | zero =>
    intro A hcard
    have hempty : ∀ x, x ∉ A.ext := fun x hx => by
      have hpos : 0 < Fintype.card A.ext := Fintype.card_pos_iff.2 ⟨⟨x, hx⟩⟩
      omega
    rw [classOf_congr ⟨defBij_empty_of_isEmpty hempty⟩, classOf_empty, Nat.cast_zero]
  | succ k ih =>
    intro A hcard
    have hpos : 0 < Fintype.card A.ext := by omega
    obtain ⟨⟨a, ha⟩⟩ := Fintype.card_pos_iff.1 hpos
    have heq := Fintype.card_congr ((defBijToEquiv (defBij_erasePoint_add_unit ha)).trans
      (disjExtEquiv' (erasePoint A a) (unitSet L M)))
    rw [Fintype.card_sum] at heq
    have hunit : Fintype.card (unitSet L M).ext = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨Fin.elim0, Formula.realize_top.2 trivial⟩,
        fun ⟨_, _⟩ => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
    rw [hunit, hcard] at heq
    have hk : Fintype.card (erasePoint A a).ext = k := by omega
    rw [classOf_congr ⟨defBij_erasePoint_add_unit ha⟩, classOf_disjUnion, classOf_unit,
      ih (erasePoint A a) hk, Nat.cast_succ]

lemma k0_finite_structure (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M]
    [Finite M] :
    Nonempty (K₀ L M ≃+* ℤ) ∧ Infinite (K₀ L M) := by
  let : Fintype M := Fintype.ofFinite M
  let χ : WeakEulerChar L M ℤ :=
    { toFun := fun A => (Fintype.card A.ext : ℤ)
      map_empty := by
        have hempty : IsEmpty (emptySet L M).ext := ⟨fun ⟨_, h⟩ => h⟩
        simp
      map_unit := by
        have hunit : Fintype.card (unitSet L M).ext = 1 :=
          Fintype.card_eq_one_iff.2 ⟨⟨Fin.elim0, Formula.realize_top.2 trivial⟩,
            fun ⟨_, _⟩ => Subtype.ext (funext (fun i => Fin.elim0 i))⟩
        simp [hunit]
      map_bijection := fun ⟨f⟩ => by
        exact congrArg Nat.cast (Fintype.card_congr (defBijToEquiv f))
      map_disjUnion := fun A B => by
        have hcard := Fintype.card_congr (disjExtEquiv' A B)
        rw [Fintype.card_sum] at hcard
        simp [hcard]
      map_prodSet := fun A B => by
        have hcard := Fintype.card_congr (prodExtEquiv' A B)
        rw [Fintype.card_prod] at hcard
        simp [hcard] }
  let φ : K₀ L M →+* ℤ := k0LiftHom χ
  have hsurj : Function.Surjective (Int.castRingHom (K₀ L M)) := by
    intro x
    obtain ⟨p, hp⟩ := Quotient.exists_rep x
    obtain ⟨A, hA⟩ := Quotient.exists_rep p.1
    obtain ⟨B, hB⟩ := Quotient.exists_rep p.2
    have hx : x = classOf A - classOf B := by
      rw [← hp, ← Prod.eta p, ← hA, ← hB]
      exact classOf_sub_eq_mk A B
    refine ⟨(Fintype.card A.ext : ℤ) - (Fintype.card B.ext : ℤ), ?_⟩
    rw [hx, classOf_eq_card_of_finite (Fintype.card A.ext) A rfl,
      classOf_eq_card_of_finite (Fintype.card B.ext) B rfl]
    simp
  have hleft : Function.LeftInverse φ (Int.castRingHom (K₀ L M)) := by
    intro n
    simp
  have hinj : Function.Injective (Int.castRingHom (K₀ L M)) := hleft.injective
  let e : K₀ L M ≃+* ℤ := (RingEquiv.ofBijective (Int.castRingHom (K₀ L M)) ⟨hinj, hsurj⟩).symm
  exact ⟨⟨e⟩, Equiv.infinite_iff e.toEquiv |>.2 inferInstance⟩

end FiniteSection

noncomputable def ringEquivZModTwo {R : Type} [CommRing R]
    (h01_ne : (0 : R) ≠ 1) (h2 : (2 : R) = 0) (h01 : ∀ x : R, x = 0 ∨ x = 1) :
    R ≃+* ZMod 2 := by
  classical
  refine
    { toFun := fun x => if x = 0 then 0 else 1
      invFun := fun z => if z = 0 then 0 else 1
      left_inv := fun x => by
        rcases h01 x with rfl | rfl
        · simp
        · simp [h01_ne.symm]
      right_inv := fun z => by
        have hz : z = 0 ∨ z = 1 := by
          fin_cases z
          · left; rfl
          · right; rfl
        rcases hz with rfl | rfl
        · simp
        · have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp [h10, h01_ne.symm]
      map_mul' := fun x y => by
        rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl <;>
          simp [h01_ne.symm]
      map_add' := fun x y => by
        rcases h01 x with rfl | rfl <;> rcases h01 y with rfl | rfl
        · simp
        · simp [h01_ne.symm]
        · simp [h01_ne.symm]
        · have h11 : (1 : R) + 1 = 0 := by
            rw [← two_mul, mul_one]; exact h2
          rw [if_neg h01_ne.symm, h11, if_pos rfl]
          decide }

lemma k0_zmod2_iff (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M] :
    Nonempty (K₀ L M ≃+* ZMod 2) ↔
      (¬ ∃ (A : DefSet L M) (a : Fin A.arity → M),
        a ∈ A.ext ∧ Nonempty (DefBijection A (erasePoint A a))) ∧
      ((2 : K₀ L M) = 0) ∧
      (∀ A : DefSet L M, classOf A = 0 ∨ classOf A = 1) := by
  constructor
  · rintro ⟨e⟩
    have hnsub : ¬ Subsingleton (K₀ L M) := by
      intro hsub
      have h01 : (0 : ZMod 2) = 1 := by
        rw [← map_zero e, ← map_one e, Subsingleton.elim (0 : K₀ L M) 1]
      exact zero_ne_one h01
    refine ⟨?_, ?_, ?_⟩
    · rwa [← k0_subsingleton_iff L M]
    · apply e.injective
      have h2_eq : (2 : K₀ L M) = 1 + 1 := one_add_one_eq_two.symm
      rw [h2_eq, map_add, map_one, map_zero]
      decide
    · intro A
      have hz_all : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
        intro z
        fin_cases z
        · left; rfl
        · right; rfl
      rcases hz_all (e (classOf A)) with hz | hz
      · left; apply e.injective; rw [hz, map_zero]
      · right; apply e.injective; rw [hz, map_one]
  · rintro ⟨hno, h2, h01⟩
    have hnsub : ¬ Subsingleton (K₀ L M) := by
      rwa [k0_subsingleton_iff L M]
    have h01_ne : (0 : K₀ L M) ≠ 1 := fun h => hnsub (subsingleton_of_zero_eq_one h)
    have hneg1 : (-1 : K₀ L M) = 1 := by
      rw [neg_eq_iff_add_eq_zero, ← two_mul, mul_one]; exact h2
    have hall : ∀ x : K₀ L M, x = 0 ∨ x = 1 := by
      intro x
      obtain ⟨p, hp⟩ := Quotient.exists_rep x
      obtain ⟨A, hA⟩ := Quotient.exists_rep p.1
      obtain ⟨B, hB⟩ := Quotient.exists_rep p.2
      have hx : x = classOf A - classOf B := by
        rw [← hp, ← Prod.eta p, ← hA, ← hB]
        exact classOf_sub_eq_mk A B
      rw [hx]
      rcases h01 A with hA0 | hA1 <;> rcases h01 B with hB0 | hB1
      · left; rw [hA0, hB0, sub_zero]
      · right; rw [hA0, hB1, zero_sub, hneg1]
      · right; rw [hA1, hB0, sub_zero]
      · left; rw [hA1, hB1, sub_self]
    exact ⟨ringEquivZModTwo h01_ne h2 hall⟩

lemma intCast_zero_or_one_of_two_eq_zero {R : Type} [CommRing R] (h2 : (2 : R) = 0)
    (n : ℤ) : (n : R) = 0 ∨ (n : R) = 1 := by
  have hdiv : n = 2 * (n / 2) + n % 2 := (Int.mul_ediv_add_emod n 2).symm
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := Int.emod_two_eq n
  have hcast : (n : R) = ((n % 2 : ℤ) : R) := by
    conv_lhs => rw [hdiv]
    push_cast
    rw [show (2 : R) = 0 from h2, zero_mul, zero_add]
  rcases hmod with hm | hm
  · left; rw [hcast, hm, Int.cast_zero]
  · right; rw [hcast, hm, Int.cast_one]

lemma k0_mo149226_analysis (L : Language.{0, 0}) (M : Type) [L.Structure M] [Nontrivial M]
    (a b : Fin 1 → M) (hab : a ≠ b)
    (h2pts : Nonempty (DefBijection (univSet L M) (eraseTwoPoints (univSet L M) a b)))
    (hprod : Nonempty (DefBijection (univSet L M) (prodSet (univSet L M) (univSet L M)))) :
    ((2 : K₀ L M) = 0) ∧
    ((classOf (univSet L M)) ^ 2 = classOf (univSet L M)) ∧
    (((∀ A : DefSet L M, ∃ c d : ℤ,
        classOf A = (c : K₀ L M) + (d : K₀ L M) * classOf (univSet L M)) ∧
        (classOf (univSet L M) = 0 ∨ classOf (univSet L M) = 1)) →
      Subsingleton (K₀ L M) ∨ Nonempty (K₀ L M ≃+* ZMod 2)) := by
  have haU : a ∈ (univSet L M).ext := Formula.realize_top.2 trivial
  have hbUa : b ∈ (erasePoint (univSet L M) a).ext :=
    (mem_erasePoint_iff (univSet L M) a b).2 ⟨haU, hab.symm⟩
  have hsame : ∀ x : Fin 1 → M,
      x ∈ (erasePoint (erasePoint (univSet L M) a) b).ext ↔
        x ∈ (eraseTwoPoints (univSet L M) a b).ext := fun x => by
    dsimp only [DefSet.ext, erasePoint, eraseTwoPoints, univSet]
    simp only [Formula.realize_inf, Formula.realize_not, realize_eqTuple, Formula.realize_top]
    rfl
  have hbij_same : DefBijection (erasePoint (erasePoint (univSet L M) a) b)
      (eraseTwoPoints (univSet L M) a b) :=
    defBij_of_same_ext hsame
  have hU_eq1 : classOf (univSet L M) = classOf (erasePoint (univSet L M) a) + 1 := by
    rw [classOf_congr ⟨defBij_erasePoint_add_unit haU⟩, classOf_disjUnion, classOf_unit]
  have hU_eq2 : classOf (erasePoint (univSet L M) a) =
      classOf (eraseTwoPoints (univSet L M) a b) + 1 := by
    rw [classOf_congr ⟨defBij_erasePoint_add_unit hbUa⟩, classOf_disjUnion, classOf_unit,
      classOf_congr ⟨hbij_same⟩]
  have hU_eq3 : classOf (univSet L M) = classOf (eraseTwoPoints (univSet L M) a b) :=
    classOf_congr h2pts
  have h2 : (2 : K₀ L M) = 0 := by
    have hadd : classOf (univSet L M) + 0 = classOf (univSet L M) + 2 := by
      rw [add_zero]
      calc classOf (univSet L M) = classOf (erasePoint (univSet L M) a) + 1 := hU_eq1
        _ = (classOf (eraseTwoPoints (univSet L M) a b) + 1) + 1 := by rw [hU_eq2]
        _ = classOf (univSet L M) + (1 + 1) := by rw [← hU_eq3, add_assoc]
        _ = classOf (univSet L M) + 2 := by rw [one_add_one_eq_two]
    exact (add_left_cancel hadd).symm
  have hsq : (classOf (univSet L M)) ^ 2 = classOf (univSet L M) := by
    rw [sq, ← classOf_prodSet, ← classOf_congr hprod]
  refine ⟨h2, hsq, ?_⟩
  rintro ⟨hgen, hU01⟩
  have hA01 : ∀ A : DefSet L M, classOf A = 0 ∨ classOf A = 1 := by
    intro A
    obtain ⟨c, d, hcd⟩ := hgen A
    rw [hcd]
    rcases intCast_zero_or_one_of_two_eq_zero h2 c with hc | hc <;>
      rcases intCast_zero_or_one_of_two_eq_zero h2 d with hd | hd <;>
      rcases hU01 with hU0 | hU1
    · left; rw [hc, hd, hU0, mul_zero, add_zero]
    · left; rw [hc, hd, hU1, zero_mul, add_zero]
    · left; rw [hc, hd, hU0, mul_zero, add_zero]
    · right; rw [hc, hd, hU1, one_mul, zero_add]
    · right; rw [hc, hd, hU0, mul_zero, add_zero]
    · right; rw [hc, hd, hU1, zero_mul, add_zero]
    · right; rw [hc, hd, hU0, mul_zero, add_zero]
    · left; rw [hc, hd, hU1, one_mul, one_add_one_eq_two, h2]
  by_cases hsub : ∃ (A : DefSet L M) (p : Fin A.arity → M),
      p ∈ A.ext ∧ Nonempty (DefBijection A (erasePoint A p))
  · left; exact (k0_subsingleton_iff L M).2 hsub
  · right; exact (k0_zmod2_iff L M).2 ⟨hsub, h2, hA01⟩

end OMA.P_mo_149226

theorem OMA.solution : type_of% @OMA.S_mo_149226.main :=
  ⟨OMA.P_mo_149226.k0_universal,
   OMA.P_mo_149226.k0_subsingleton_iff,
   OMA.P_mo_149226.k0_succNat_subsingleton,
   OMA.P_mo_149226.k0_finite_structure,
   OMA.P_mo_149226.k0_zmod2_iff,
   OMA.P_mo_149226.k0_mo149226_analysis⟩
