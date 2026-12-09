import OMAStatements.S_mo_124576

open OMA.S_mo_124576

namespace OMA.P_mo_124576

variable {M : Type} {R : M → M → Prop}

lemma sr (p : Form) (f : ℕ → ℕ) (v : ℕ → M) :
    sat R v (ren f p) ↔ sat R (v ∘ f) p := by
  induction p generalizing f v with
  | bot => rfl
  | eqv i j => rfl
  | mem i j => rfl
  | imp p q hp hq => simp only [ren, sat, hp, hq]
  | all p hp =>
    simp only [ren, sat, hp]
    apply forall_congr'
    intro a
    have e : push a v ∘ push 0 (fun n => f n+1) = push a (v ∘ f) := by
      funext i
      cases i <;> rfl
    rw [e]

lemma sn (v : ℕ → M) (p : Form) : sat R v (neg p) ↔ ¬ sat R v p := Iff.rfl

lemma sc (v : ℕ → M) (p q : Form) :
    sat R v (conj p q) ↔ sat R v p ∧ sat R v q := by
  classical
  simp only [conj, sn, sat]
  tauto

lemma sd (v : ℕ → M) (p q : Form) :
    sat R v (disj p q) ↔ sat R v p ∨ sat R v q := by
  classical
  simp only [disj, sat, sn]
  tauto

lemma se (v : ℕ → M) (p q : Form) :
    sat R v (equivF p q) ↔ (sat R v p ↔ sat R v q) := by
  simp only [equivF, sc, sat]
  tauto

lemma sx (v : ℕ → M) (p : Form) :
    sat R v (ex p) ↔ ∃ a, sat R (push a v) p := by
  classical
  simp only [ex, sn, sat, not_forall, not_not]

lemma sep (h : ZF R) (p : Form) (a : M) (v : ℕ → M) :
    ∃ b, ∀ x, R x b ↔ R x a ∧ sat R (push x v) p := by
  have H := h (sepF p) (Or.inr (Or.inl ⟨p, rfl⟩)) v
  simp only [sepF, sat, sx, se, sc, sr] at H
  obtain ⟨b, hb⟩ := H a
  refine ⟨b, fun x => ?_⟩
  have e : (push x (push b (push a v))) ∘ (push 0 (fun n => n+3)) = push x v := by
    funext i
    cases i <;> rfl
  simpa only [e, push] using hb x

lemma fixedSat (h : ZF R) (p : Form) (hp : p ∈ fixed) (v : ℕ → M) :
    sat R v p := h p (Or.inl hp) v

lemma extR (h : ZF R) (a b : M) (hab : ∀ x, R x a ↔ R x b) : a = b := by
  have H := fixedSat h (.all (.all (.imp (.all (equivF (.mem 0 2) (.mem 0 1))) (.eqv 1 0)))) (by simp [fixed]) (fun _ => a)
  simp only [sat, se, push] at H
  exact H a b hab

lemma irreflR (h : ZF R) (a : M) : ¬ R a a := by
  have H := fixedSat h (.all (.all (ex (.all (equivF (.mem 0 1) (disj (.eqv 0 3) (.eqv 0 2))))))) (by simp [fixed]) (fun _ => a)
  simp only [sat, sx, se, sd, push] at H
  obtain ⟨b, hb⟩ := H a a
  have F := fixedSat h (.all (.imp (ex (.mem 0 1)) (ex (conj (.mem 0 1)
    (.all (.imp (.mem 0 2) (neg (.mem 0 1)))))))) (by simp [fixed]) (fun _ => a)
  simp only [sat, sx, sc, sn, push] at F
  intro haa
  obtain ⟨c, hc, hd⟩ := F b ⟨a, (hb a).2 (Or.inl rfl)⟩
  have e : c = a := (hb c).1 hc |>.elim id id
  subst c
  exact hd a hc haa

lemma logicSound (p : Form) (hp : logical p) (v : ℕ → M) : sat R v p := by
  classical
  cases hp with
  | k p q => simp only [sat]; tauto
  | s p q r => simp only [sat]; tauto
  | classicalD p => simp only [sat, sn]; tauto
  | allImp p q => simp only [sat]; aesop
  | gen p =>
    simp only [sat, sr]
    intro hp a
    have e : push a v ∘ Nat.succ = v := by funext i; rfl
    simpa only [e] using hp
  | inst p i =>
    simp only [sat, instanceAt, sr]
    intro hp
    have e : v ∘ push i id = push (v i) v := by funext j; cases j <;> rfl
    simpa only [e] using hp (v i)
  | refl i => rfl
  | subst p i j =>
    simp only [sat, instanceAt, sr]
    intro hij hp
    have e : v ∘ push i id = v ∘ push j id := by
      funext k
      cases k with
      | zero => exact hij
      | succ k => rfl
    simpa only [e] using hp

lemma traceSound (h : ZF R) (ps : List Form) (ht : traceOK ps) :
    ∀ p ∈ ps, ∀ v, sat R v p := by
  induction ps with
  | nil => simp
  | cons q qs ih =>
    obtain ⟨ht, hq⟩ := ht
    have hh := ih ht
    intro p hp v
    rcases List.mem_cons.mp hp with rfl | hp
    · rcases hq with ha | hl | ⟨r, hr, hi⟩ | ⟨r, hr, rfl⟩
      · exact h p ha v
      · exact logicSound p hl v
      · exact hh (.imp r p) hi v (hh r hr v)
      · exact fun a => hh r hr (push a v)
    · exact hh p hp v

lemma noRef (h : ZF R) (a : M) (n : ℕ) : ¬ refutation n := by
  rintro ⟨ps, ht, _⟩
  exact traceSound h _ ht .bot (by simp) (fun _ => a)

lemma predNat (h : ZF R) (O : Omega R) (x : M) (hx : R x O.ω) :
    x = O.z ∨ ∃ y, R y O.ω ∧ x = O.s y := by
  let p := disj (emptyF 0) (ex (conj (.mem 0 2) (succF 0 1)))
  obtain ⟨b, hb⟩ := sep h p O.ω (fun _ => O.ω)
  have H (x : M) : R x b ↔ R x O.ω ∧ (x = O.z ∨ ∃ y, R y O.ω ∧ x = O.s y) := by
    rw [hb]
    have he (x : M) : (∀ a, ¬ R a x) ↔ x = O.z :=
      ⟨fun hx => extR h x O.z (fun a => iff_of_false (hx a) (O.empty_mem a)),
        fun hx => hx ▸ O.empty_mem⟩
    have hs (x y : M) : (∀ a, R a x ↔ R a y ∨ a = y) ↔ x = O.s y :=
      ⟨fun hx => extR h x (O.s y) (fun a => (hx a).trans (O.succ_mem a y).symm),
        fun hx => hx ▸ fun a => O.succ_mem a y⟩
    simp only [p, sd, sx, sc, emptyF, succF, sat, sn, se, push, sd, he, hs]
  have hz : R O.z b := (H _).2 ⟨O.zero_nat, Or.inl rfl⟩
  have hs : ∀ y, R y b → R (O.s y) b := by
    intro y hy
    have hy' := ((H y).1 hy).1
    exact (H _).2 ⟨O.succ_nat y hy', Or.inr ⟨y, hy', rfl⟩⟩
  exact ((H x).1 (O.least b hz hs x hx)).2

lemma numeralSucc (O : Omega R) (n : ℕ) : numeral O (n+1) = O.s (numeral O n) := by
  simp only [numeral, Function.iterate_succ_apply']

lemma finiteNumeral (h : ZF R) (O : Omega R) (x : M) (hx : R x O.ω)
    (hf : {y | R y x}.Finite) : ∃ n, x = numeral O n := by
  generalize hn : ({y | R y x} : Set M).ncard = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    rcases predNat h O x hx with rfl | ⟨y, hy, rfl⟩
    · exact ⟨0, rfl⟩
    · have e : {a | R a (O.s y)} = insert y {a | R a y} := by
        ext a
        simp only [Set.mem_setOf_eq, Set.mem_insert_iff, O.succ_mem]
        tauto
      rw [e] at hf hn
      have hf' : {a | R a y}.Finite := hf.subset (Set.subset_insert _ _)
      rw [Set.ncard_insert_of_notMem (show y ∉ {a | R a y} from irreflR h y) hf'] at hn
      obtain ⟨n, he⟩ := ih _ (by omega) y hy hf' rfl
      exact ⟨n+1, by rw [numeralSucc, he]⟩

end OMA.P_mo_124576

open OMA.P_mo_124576

theorem OMA.solution : type_of% @OMA.S_mo_124576.main := by
  classical
  intro prf hp M R h O ⟨x, hx, hpx⟩ ⟨P, hP⟩
  obtain ⟨b, hb⟩ := sep h (ren (fun _ => 0) P) O.ω (fun _ => O.ω)
  have E (x : M) : R x b ↔ R x O.ω ∧ {y | R y x}.Finite := by
    rw [hb, sr]
    exact and_congr_right (fun _ => hP x)
  have hz : R O.z b := (E _).2 ⟨O.zero_nat, by
    have e : {y | R y O.z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr O.empty_mem
    rw [e]
    exact Set.finite_empty⟩
  have hs : ∀ y, R y b → R (O.s y) b := by
    intro y hy
    obtain ⟨hy, hf⟩ := (E _).1 hy
    refine (E _).2 ⟨O.succ_nat y hy, ?_⟩
    have e : {a | R a (O.s y)} = insert y {a | R a y} := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, O.succ_mem]
      tauto
    rw [e]
    exact hf.insert y
  obtain ⟨n, rfl⟩ := finiteNumeral h O x hx ((E _).1 (O.least b hz hs x hx)).2
  exact noRef h O.z n ((hp M R h O n).1 hpx)
