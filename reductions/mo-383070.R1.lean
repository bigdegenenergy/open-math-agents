import OMAStatements.S_mo_383070
import Mathlib.Data.Fintype.Sigma

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_383070_R1

open OMA.S_mo_383070 CategoryTheory CategoryTheory.Limits

universe u

/-- Finite families of finite supports can be joined by enumerating their tagged positions. -/
def H1 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℕ), ∃ k : ℕ, Nonempty (Fin k ≃ (Σ i, Fin (m i)))

/-- A single finite guard program tests every coordinate, uniformly in the
interpretation of its checks and in the payload it guards. -/
def H2 : Prop :=
  ∀ n : ℕ, ∃ w : List (Fin n), ∀ (check : Fin n → Prop) (payload : Prop),
    w.foldr (fun i tail => check i ∧ tail) payload ↔ (∀ i, check i) ∧ payload

theorem finite_support_indexing : H1 := by
  intro n m
  exact ⟨_, ⟨(Fintype.equivFin (Σ i, Fin (m i))).symm⟩⟩

theorem finite_guard_program : H2 := by
  intro n
  refine ⟨List.ofFn id, fun p q => ?_⟩
  have go (w : List (Fin n)) :
      w.foldr (fun i tail => p i ∧ tail) q ↔ (∀ i ∈ w, p i) ∧ q := by
    induction w with
    | nil => simp
    | cons i w ih => simp [ih, and_assoc]
  simpa [List.mem_ofFn] using go (List.ofFn (id : Fin n → Fin n))

variable {S : Type u} {L : Signature S} {A : Alg L}

/-- Supporting facts for a successful evaluation, including its output point. -/
lemma evaluation_support (index : H1) {V : S → Type u}
    {v : ∀ s, V s → Option (A.car s)} {s : S} {t : Term L V s} {x : A.car s}
    (h : Eval A v t x) :
    ∃ D : List (Fact A), ∀ (B : Alg L) (p : ∀ r, A.car r → Option (B.car r)),
      (∀ d ∈ D, Respects p d) →
      ∃ z, p s x = some z ∧ Eval B (fun r i => (v r i).bind (p r)) t z := by
  classical
  induction h with
  | @var r i a hv =>
    refine ⟨[.point a], fun B p hp => ?_⟩
    obtain ⟨z, hz⟩ := hp (.point a) (by simp)
    exact ⟨z, hz, .var (by simp [hv, hz])⟩
  | @app o t x y args row ih =>
    choose D hD using ih
    obtain ⟨k, ⟨code⟩⟩ := index (L.ops.ar o) (fun i => (D i).length)
    let joined : List (Fact A) := List.ofFn (fun j : Fin k => (D (code j).1).get (code j).2)
    refine ⟨.row o x y row :: joined, fun B p hp => ?_⟩
    have each (i) (d) (hd : d ∈ D i) : Respects (B := B) p d := by
      obtain ⟨l, hl⟩ := List.mem_iff_get.mp hd
      apply hp
      apply List.mem_cons_of_mem
      apply List.mem_ofFn.mpr
      refine ⟨code.symm ⟨i, l⟩, ?_⟩
      change (fun z : Σ i, Fin (D i).length => (D z.1).get z.2) (code (code.symm ⟨i, l⟩)) = d
      rw [code.apply_symm_apply]
      exact hl
    obtain ⟨a, b, ha, hb, hab⟩ := hp (.row o x y row) (by simp)
    refine ⟨b, hb, .app (fun i => ?_) hab⟩
    obtain ⟨z, hz, he⟩ := hD i B p (each i)
    have eq : z = a i := Option.some.inj (hz.symm.trans (ha i))
    exact eq ▸ he
  | @guard s r a b t w z ha hb ht iha ihb iht =>
    obtain ⟨Da, hDa⟩ := iha
    obtain ⟨Db, hDb⟩ := ihb
    obtain ⟨Dt, hDt⟩ := iht
    refine ⟨Da ++ Db ++ Dt, fun B p hp => ?_⟩
    obtain ⟨aa, heqa, hEa⟩ := hDa B p (fun d hd => hp d (by simp [hd]))
    obtain ⟨bb, heqb, hEb⟩ := hDb B p (fun d hd => hp d (by simp [hd]))
    obtain ⟨cc, heqc, hEc⟩ := hDt B p (fun d hd => hp d (by simp [hd]))
    have eq : bb = aa := Option.some.inj (heqb.symm.trans heqa)
    exact ⟨cc, heqc, .guard hEa (eq ▸ hEb) hEc⟩

lemma separated_satisfies (index : H1) {K : Alg L → Prop} {e : Law L}
    (sep : Separated K A) (valid : ∀ B, K B → Satisfies B e) : Satisfies A e := by
  classical
  intro v x y hx hy
  by_contra hne
  obtain ⟨Dx, hDx⟩ := evaluation_support index hx
  obtain ⟨Dy, hDy⟩ := evaluation_support index hy
  obtain ⟨B, hB, p, a, b, hD, hp₁, hp₂, hab⟩ := sep (Dx ++ Dy) e.s x y hne
  obtain ⟨a', ha', hEa⟩ := hDx B p (fun d hd => hD d (by simp [hd]))
  obtain ⟨b', hb', hEb⟩ := hDy B p (fun d hd => hD d (by simp [hd]))
  have h₁ : a = a' := Option.some.inj (hp₁.symm.trans ha')
  have h₂ : b' = b := Option.some.inj (hb'.symm.trans hp₂)
  exact hab (h₁.trans ((valid B hB _ _ _ hEa hEb).trans h₂))

lemma eval_var_iff {B : Alg L} {V : S → Type u} (p : ∀ r, V r → Option (B.car r))
    {s : S} {x : V s} {z : B.car s} :
    Eval B p (.var x) z ↔ p s x = some z := by
  constructor
  · intro h
    cases h with | var hv => exact hv
  · exact Eval.var

lemma eval_guard_iff {B : Alg L} {V : S → Type u} (p : ∀ r, V r → Option (B.car r))
    {s r : S} {a b : Term L V r} {t : Term L V s} {z : B.car s} :
    Eval B p (.guard a b t) z ↔ (∃ w, Eval B p a w ∧ Eval B p b w) ∧ Eval B p t z := by
  constructor
  · intro h
    cases h with | guard ha hb ht => exact ⟨⟨_, ha, hb⟩, ht⟩
  · rintro ⟨⟨w, ha, hb⟩, ht⟩
    exact .guard ha hb ht

lemma eval_app_data {B : Alg L} {V : S → Type u} (p : ∀ r, V r → Option (B.car r))
    {s : S} {t : Term L V s} {z : B.car s} (h : Eval B p t z) :
    (Term.casesOn (motive := fun r _ => B.car r → Prop) t
      (fun _ _ => True)
      (fun o ts y => ∃ a, (∀ i, Eval B p (ts i) (a i)) ∧ B.graph o a y)
      (fun _ _ _ _ => True)) z := by
  cases h with
  | var => trivial
  | app args hg => exact ⟨_, args, hg⟩
  | guard => trivial

lemma one_fact_guard (d : Fact A) {s : S} :
    ∃ g : Term L A.car s → Term L A.car s,
      ∀ (B : Alg L) (p : ∀ r, A.car r → Option (B.car r)) (t : Term L A.car s) (z : B.car s),
        Eval B p (g t) z ↔ Respects p d ∧ Eval B p t z := by
  cases d with
  | @point r x =>
    refine ⟨fun t => .guard (.var x) (.var x) t, fun B p t z => ?_⟩
    simp only [eval_guard_iff, eval_var_iff, Respects, and_self]
  | row o x y h =>
    refine ⟨fun t => .guard (.app o (fun i => .var (x i))) (.var y) t, fun B p t z => ?_⟩
    rw [eval_guard_iff]
    refine and_congr_left' ?_
    constructor
    · rintro ⟨w, happ, hw⟩
      have hwy := (eval_var_iff p).1 hw
      obtain ⟨a, args, hg⟩ := eval_app_data p happ
      exact ⟨a, w, fun i => (eval_var_iff p).1 (args i), hwy, hg⟩
    · rintro ⟨a, b, ha, hb, hg⟩
      exact ⟨b, .app (fun i => .var (ha i)) hg, .var hb⟩

lemma guarded_diagram (program : H2) (D : List (Fact A)) {s : S} (x : A.car s) :
    ∃ t : Term L A.car s, ∀ (B : Alg L) (p : ∀ r, A.car r → Option (B.car r)) (z : B.car s),
      Eval B p t z ↔ (∀ d ∈ D, Respects p d) ∧ p s x = some z := by
  classical
  obtain ⟨w, hw⟩ := program D.length
  choose g hg using fun i : Fin D.length => one_fact_guard (D.get i) (s := s)
  refine ⟨w.foldr (fun i t => g i t) (.var x), fun B p z => ?_⟩
  have step (v : List (Fin D.length)) :
      Eval B p (v.foldr (fun i t => g i t) (.var x)) z ↔
      v.foldr (fun i tail => Respects (B := B) p (D.get i) ∧ tail) (p s x = some z) := by
    induction v with
    | nil => exact eval_var_iff p
    | cons i v ih => simp only [List.foldr_cons, hg, ih]
  rw [step, hw]
  refine and_congr_left' ?_
  exact ⟨fun h d hd => by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
    exact h i,
    fun h i => h _ (List.get_mem D i)⟩

lemma satisfies_separated (program : H2) {K : Alg L → Prop}
    (valid : ∀ e : Law L, (∀ B, K B → Satisfies B e) → Satisfies A e) : Separated K A := by
  classical
  intro D s x y hxy
  by_contra hno
  obtain ⟨tx, ht⟩ := guarded_diagram program D x
  let e : Law L := ⟨A.car, s, tx, .var y⟩
  have Kvalid (B : Alg L) (hB : K B) : Satisfies B e := by
    intro p a b ha hb
    obtain ⟨hD, hpa⟩ := (ht B p a).1 ha
    have hpb := (eval_var_iff p).1 hb
    by_contra hab
    exact hno ⟨B, hB, p, a, b, hD, hpa, hpb, hab⟩
  let p : ∀ r, A.car r → Option (A.car r) := fun _ z => some z
  have allFacts (d : Fact A) : Respects (B := A) p d := by
    cases d with
    | point x => exact ⟨x, rfl⟩
    | row o a b h => exact ⟨a, b, fun _ => rfl, rfl, h⟩
  exact hxy (valid e Kvalid p x y ((ht A p x).2 ⟨fun d _ => allFacts d, rfl⟩) (.var rfl))

theorem main : H1 → H2 → type_of% @OMA.S_mo_383070.main := by
  intro h₁ h₂ S C _ _ X
  constructor
  · rintro ⟨L, J, E, hE⟩
    refine ⟨L, J, fun A hA => (hE A).2 ?_⟩
    intro e he
    exact separated_satisfies h₁ hA (fun B hB => (hE B).1 hB e he)
  · rintro ⟨L, J, hJ⟩
    refine ⟨L, J, {e | ∀ B, Image J B → Satisfies B e}, ?_⟩
    intro A
    constructor
    · intro hA e he
      exact he A hA
    · intro hA
      exact hJ A (satisfies_separated h₂ hA)

end OMA.R_mo_383070_R1
