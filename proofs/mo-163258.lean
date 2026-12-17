import OMAStatements.S_mo_163258
import Mathlib

open OMA.S_mo_163258

namespace OMA.P_mo_163258

theorem part1 (P : ForcingPoset) (κ : Type) (U : OMA.S_mo_163258.Ultrafilter κ) (p q : P.P) :
    ((ultPoset P U).le (diagEmbed P U p) (diagEmbed P U q) ↔ P.le p q) ∧
    (Compat (ultPoset P U) (diagEmbed P U p) (diagEmbed P U q) ↔ Compat P p q) := by
  constructor
  · constructor
    · intro h
      change U.sets (fun _ => P.le p q) at h
      by_contra hn
      exact U.empty_not_mem (U.upward h (fun _ hh => hn hh))
    · intro h
      exact U.upward U.univ_mem (fun _ _ => h)
  · constructor
    · rintro ⟨r, hr1, hr2⟩
      revert hr1 hr2
      induction r using Quot.ind with
      | _ g =>
        intro hr1 hr2
        change U.sets (fun α => P.le (g α) p) at hr1
        change U.sets (fun α => P.le (g α) q) at hr2
        by_contra hn
        exact U.empty_not_mem (U.upward (U.inter_mem hr1 hr2) (fun α h => hn ⟨g α, h.1, h.2⟩))
    · rintro ⟨r, h1, h2⟩
      exact ⟨diagEmbed P U r, U.upward U.univ_mem (fun _ _ => h1),
        U.upward U.univ_mem (fun _ _ => h2)⟩

theorem part2 (P : ForcingPoset) (κ I : Type) (U : OMA.S_mo_163258.Ultrafilter κ)
    (hc : CompleteFor U (I × I)) (hcc : HasCC P I) : HasCC (ultPoset P U) I := by
  rintro ⟨f, hf⟩
  apply hcc
  let g : I → κ → P.P := fun i => Quot.out (r := UltEq P U) (f i)
  have eq : ∀ i, f i = Quot.mk (UltEq P U) (g i) := fun i => (Quot.out_eq _).symm
  have claim : ∀ i j, i ≠ j → U.sets (fun α => Incompat P (g i α) (g j α)) := by
    intro i j hij
    rcases U.ultra (fun α => Incompat P (g i α) (g j α)) with h | h
    · exact h
    · exfalso
      apply hf i j hij
      have hw : ∀ α, ∃ r : P.P, (Compat P (g i α) (g j α) → P.le r (g i α) ∧ P.le r (g j α)) := by
        intro α
        by_cases hcα : Compat P (g i α) (g j α)
        · obtain ⟨r, h1, h2⟩ := hcα
          exact ⟨r, fun _ => ⟨h1, h2⟩⟩
        · exact ⟨g i α, fun h => absurd h hcα⟩
      choose r hr using hw
      rw [eq i, eq j]
      refine ⟨Quot.mk _ r, ?_, ?_⟩
      · change U.sets (fun α => P.le (r α) (g i α))
        exact U.upward h (fun α hα => (hr α (not_not.mp hα)).1)
      · change U.sets (fun α => P.le (r α) (g j α))
        exact U.upward h (fun α hα => (hr α (not_not.mp hα)).2)
  have H := hc (fun ij α => ij.1 ≠ ij.2 → Incompat P (g ij.1 α) (g ij.2 α)) (by
    intro ij
    by_cases h : ij.1 = ij.2
    · exact U.upward U.univ_mem (fun _ _ hne => absurd h hne)
    · exact U.upward (claim _ _ h) (fun α hα _ => hα))
  have : ∃ α, ∀ j : I × I, j.1 ≠ j.2 → Incompat P (g j.1 α) (g j.2 α) := by
    by_contra hn
    exact U.empty_not_mem (U.upward H (fun α hα => hn ⟨α, hα⟩))
  obtain ⟨α, hα⟩ := this
  exact ⟨fun i => g i α, fun i j hij => hα (i, j) hij⟩

theorem name_antichain (Q : ForcingPoset) {β : Type} (N : ForcingFunName Q β) (n : Nat) :
    ∃ f : {b // ∃ q, N.forces q n b} → Q.P, IsAntichain Q f := by
  refine ⟨fun b => Classical.choose b.2, ?_⟩
  intro i j hij hc
  apply hij
  exact Subtype.ext (N.forces_unique (Classical.choose_spec i.2) (Classical.choose_spec j.2) hc)

theorem ccc_cc (P : ForcingPoset) (hccc : HasCCC P) {β : Type} (S : β → Prop)
    (hS : ¬ IsCountablePred S) : HasCC P {b // S b} := by
  classical
  rintro ⟨g, hg⟩
  apply hS
  have inj : ∀ i j, g i = g j → i = j := by
    intro i j h
    by_contra hne
    exact hg i j hne ⟨g i, P.le_refl _, by rw [h]; exact P.le_refl _⟩
  obtain ⟨e, he⟩ := hccc (fun p => ∃ i, g i = p) (by
    rintro p q ⟨i, rfl⟩ ⟨j, rfl⟩ hpq
    exact hg i j (fun h => hpq (h ▸ rfl)))
  let D : P.P → Option β := fun p => if h : ∃ i, g i = p then some (Classical.choose h).val else none
  refine ⟨fun m => (e m).bind D, fun b hb => ?_⟩
  obtain ⟨m, hm⟩ := he (g ⟨b, hb⟩) ⟨_, rfl⟩
  refine ⟨m, ?_⟩
  simp only [hm, Option.bind_some]
  have h : ∃ i, g i = g ⟨b, hb⟩ := ⟨_, rfl⟩
  simp only [D, dif_pos h]
  rw [inj _ _ (Classical.choose_spec h)]

theorem surj_countable (Q : ForcingPoset) {β : Type} (hne : Nonempty Q.P) (hU : IsUncountable β)
    (N : ForcingFunName Q β) (hs : ForcesSurj N)
    (hc : ∀ n, IsCountablePred (fun b => ∃ q, N.forces q n b)) : False := by
  choose e he using hc
  apply hU
  refine ⟨fun k => e k.unpair.1 k.unpair.2, fun b => ?_⟩
  obtain ⟨p⟩ := hne
  obtain ⟨q, _, n, hq⟩ := hs b p
  obtain ⟨m, hm⟩ := he n b ⟨q, hq⟩
  exact ⟨Nat.pair n m, by simp [Nat.unpair_pair, hm]⟩

theorem complete_sub {κ β : Type} (U : OMA.S_mo_163258.Ultrafilter κ) (S : β → Prop) (hc : CompleteFor U (β × β)) :
    CompleteFor U ({b // S b} × {b // S b}) := by
  intro A hA
  have H := hc (fun bb α => ∀ (h1 : S bb.1) (h2 : S bb.2), A (⟨bb.1, h1⟩, ⟨bb.2, h2⟩) α) (by
    intro bb
    by_cases h : S bb.1 ∧ S bb.2
    · exact U.upward (hA (⟨bb.1, h.1⟩, ⟨bb.2, h.2⟩)) (fun α hα _ _ => hα)
    · exact U.upward U.univ_mem (fun α _ h1 h2 => absurd ⟨h1, h2⟩ h))
  exact U.upward H (fun α hα j => hα (j.1.1, j.2.1) j.1.2 j.2.2)

def code : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, x => 2 * code n x + (if x n then 1 else 0)

theorem code_lt : ∀ n (x : Nat → Bool), code n x < 2 ^ n := by
  intro n
  induction n with
  | zero => intro x; simp [code]
  | succ n ih =>
    intro x
    have := ih x
    simp only [code, pow_succ]
    split <;> omega

theorem code_inj : ∀ n (x y : Nat → Bool), code n x = code n y → ∀ i, i < n → x i = y i := by
  intro n
  induction n with
  | zero => intro x y _ i hi; omega
  | succ n ih =>
    intro x y h i hi
    simp only [code] at h
    have key : code n x = code n y ∧ x n = y n := by
      cases hx : x n <;> cases hy : y n <;> simp [hx, hy] at h ⊢ <;> omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih x y key.1 i hi
    · exact key.2

def atom (x : Nat → Bool) (n : Nat) : cantorAtomPoset.P :=
  some ⟨n, ⟨code n x, code_lt n x⟩⟩

theorem part4a : HasCCC cantorAtomPoset ∧ HasCC cantorAtomPoset (Nat → Bool) := by
  constructor
  · intro A _
    exact ⟨fun n => (Encodable.decode n : Option (Option (Σ n : Nat, Fin (2 ^ n)))),
      fun x _ => ⟨Encodable.encode (α := Option (Σ n : Nat, Fin (2 ^ n))) x,
        Encodable.encodek (α := Option (Σ n : Nat, Fin (2 ^ n))) x⟩⟩
  · classical
    rintro ⟨f, hf⟩
    have inj : Function.Injective f := by
      intro i j h
      by_contra hne
      exact hf i j hne ⟨f i, cantorAtomPoset.le_refl _, by rw [h]; exact cantorAtomPoset.le_refl _⟩
    let G : Set Nat → Nat := fun s =>
      Encodable.encode (α := Option (Σ n : Nat, Fin (2 ^ n))) (f (fun n => decide (n ∈ s)))
    apply Function.cantor_injective G
    intro s t h
    have h1 := Encodable.encode_injective h
    have h2 := inj h1
    ext n
    have := congrFun h2 n
    simpa using this

theorem part4b (U : OMA.S_mo_163258.Ultrafilter Nat) (hU : IsCofiniteFilter U) :
    ¬ HasCC (ultPoset cantorAtomPoset U) (Nat → Bool) := by
  intro hcc
  apply hcc
  refine ⟨fun x => Quot.mk _ (atom x), ?_⟩
  intro x y hxy hcomp
  obtain ⟨r, hr1, hr2⟩ := hcomp
  revert hr1 hr2
  induction r using Quot.ind with
  | _ h =>
    intro hr1 hr2
    change U.sets (fun α => cantorAtomPoset.le (h α) (atom x α)) at hr1
    change U.sets (fun α => cantorAtomPoset.le (h α) (atom y α)) at hr2
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hall
      push_neg at hall
      exact hxy (funext hall)
    apply U.empty_not_mem
    refine U.upward (U.inter_mem (U.inter_mem hr1 hr2) (hU (k + 1))) ?_
    rintro α ⟨⟨h1, h2⟩, h3⟩
    change atom x α = none ∨ h α = atom x α at h1
    change atom y α = none ∨ h α = atom y α at h2
    rcases h1 with h1 | h1
    · simp [atom] at h1
    rcases h2 with h2 | h2
    · simp [atom] at h2
    have e : atom x α = atom y α := h1.symm.trans h2
    have e' : code α x = code α y :=
      congrArg (fun o : Option (Σ n : Nat, Fin (2 ^ n)) => (o.map (fun s : (Σ n : Nat, Fin (2 ^ n)) => (s.2.val : Nat))).getD 0) e
    exact hk (code_inj α x y e' k (by omega))

end OMA.P_mo_163258

open OMA.P_mo_163258 in
theorem OMA.solution : type_of% @OMA.S_mo_163258.main := by
  refine ⟨part1, part2, ⟨?_, ?_⟩, part4a, part4b⟩
  · intro P β hne hccc hU N hs
    exact surj_countable P hne hU N hs (fun n => by
      by_contra h
      obtain ⟨f, hf⟩ := name_antichain P N n
      exact ccc_cc P hccc _ h ⟨f, hf⟩)
  · intro P κ β U hne hccc hU hc N hs
    obtain ⟨p⟩ := hne
    exact surj_countable (ultPoset P U) ⟨Quot.mk _ (fun _ => p)⟩ hU N hs (fun n => by
      by_contra h
      obtain ⟨f, hf⟩ := name_antichain (ultPoset P U) N n
      exact part2 P κ _ U (complete_sub U _ hc) (ccc_cc P hccc _ h) ⟨f, hf⟩)
