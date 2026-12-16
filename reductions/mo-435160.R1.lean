import OMAStatements.S_mo_435160
import Mathlib

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_435160_R1

open OMA.S_mo_435160

private theorem triangular_succ (s : Nat) :
    (s + 1) * (s + 1 + 1) / 2 = s * (s + 1) / 2 + (s + 1) := by
  have h : (s + 1) * (s + 1 + 1) = s * (s + 1) + 2 * (s + 1) := by ring
  rw [h]
  omega

private theorem pair_inj {a b c d : Nat} (h : cantorPair a b = cantorPair c d) :
    a = c ∧ b = d := by
  let T := fun s : Nat => s * (s + 1) / 2
  have hstep (s : Nat) : T (s + 1) = T s + (s + 1) := triangular_succ s
  have hmono : Monotone T := (strictMono_nat_of_lt_succ fun s => by
    rw [hstep]
    omega).monotone
  have aux (a b c d : Nat) (hab : a + b < c + d) : T (a + b) + b < T (c + d) + d := by
    have hle := hmono (show a + b + 1 ≤ c + d by omega)
    rw [hstep] at hle
    omega
  change T (a + b) + b = T (c + d) + d at h
  have hs : a + b = c + d := by
    rcases lt_trichotomy (a + b) (c + d) with hlt | heq | hgt
    · exact ((aux a b c d hlt).ne h).elim
    · exact heq
    · exact ((aux c d a b hgt).ne h.symm).elim
  rw [hs] at h
  exact ⟨by omega, by omega⟩

-- The graph of pairing is expressible without division in the object language.
private theorem pair_formula : ∃ G : ArithTerm → ArithTerm → ArithTerm → ArithForm,
    (∀ a b c k, UsesSetBound k (G a b c)) ∧
    (∀ a b c S e, Holds (G a b c) S e ↔
      evalTerm c e = cantorPair (evalTerm a e) (evalTerm b e)) := by
  let G := fun a b c : ArithTerm =>
    let s := ArithTerm.add a b
    let p := ArithTerm.add (ArithTerm.mul s (.succ s)) (.add b b)
    let q := ArithTerm.add c c
    ArithForm.and (.not (.lt p q)) (.lt p (.succ (.succ q)))
  refine ⟨G, ?_, ?_⟩
  · intros
    exact ⟨trivial, trivial⟩
  · intro a b c S e
    simp only [G, Holds, evalTerm, cantorPair]
    omega

private theorem comp_one {M : OmegaModel} (hM : IsACA0Model M)
    {U E : Nat → Prop} (hU : M.Mem U) {φ : ArithForm} (hb : UsesSetBound 1 φ)
    (he : ∀ z, E z ↔ Holds φ (setEnvPad (fun _ : Fin 1 => U))
      (envCons z (fun _ => 0))) : M.Mem E :=
  M.ext _ E (fun z => (he z).symm) (hM.arith_comp φ 1 hb _ (fun _ => hU) _)

private theorem singleton_code {M : OmegaModel} (hM : IsACA0Model M)
    {X : Nat → Prop} (hX : M.Mem X) :
    M.Mem (fun z => ∃ m, z = cantorPair 0 m ∧ X m) := by
  obtain ⟨G, hb, he⟩ := pair_formula
  refine comp_one hM hX (φ := .ex (.and (G .zero (.var 0) (.var 1)) (.mem 0 (.var 0))))
    ⟨hb _ _ _ _, Nat.zero_lt_succ 0⟩ ?_
  intro z
  simp only [Holds, he, evalTerm, envCons, setEnvPad, dif_pos (show (0 : Nat) < 1 by decide)]

private theorem diagonal {M : OmegaModel} (hM : IsACA0Model M)
    {U : Nat → Prop} (hU : M.Mem U) : M.Mem (fun m => ¬ slice U m m) := by
  obtain ⟨G, hb, he⟩ := pair_formula
  refine comp_one hM hU (φ := .not (.ex (.and (G (.var 1) (.var 1) (.var 0))
    (.mem 0 (.var 0))))) ⟨hb _ _ _ _, Nat.zero_lt_succ 0⟩ ?_
  intro m
  simp [Holds, he, evalTerm, envCons, setEnvPad, slice]

/-- Arithmetical comprehension can recode a double sequence already in the model. -/
def H1 : Prop :=
  ∀ M : OmegaModel, IsACA0Model M → ∀ U : Nat → Prop, M.Mem U →
    ∃ E : Nat → Prop, M.Mem E ∧
      ∀ n k m : Nat, slice E (cantorPair n k) m ↔ slice (slice U n) k m

/-- Remaining construction: a uniformly specified singleton family in the least model.
Each model real is a row of some witness. This is the coverage one wants from
finite-level truth tables that include rows for arithmetical comprehension with
number parameters. Uniqueness is required even outside the least model. -/
def H2 : Prop :=
  ∃ (M : OmegaModel) (φ : ArithForm) (F : Nat → Nat → Prop),
    IsACA0Model M ∧
    (∀ N : OmegaModel, IsACA0Model N → ∀ X : Nat → Prop, M.Mem X → N.Mem X) ∧
    UsesSetBound 1 φ ∧
    (∀ n, M.Mem (F n) ∧ ArithCodeSet φ (fun _ => False) n (F n)) ∧
    (∀ n Y, ArithCodeSet φ (fun _ => False) n Y → ∀ m, Y m ↔ F n m) ∧
    (∀ X, M.Mem X → ∃ n k, ∀ m, X m ↔ slice (F n) k m)

theorem main : H1 → H2 → type_of% @OMA.S_mo_435160.main := by
  intro flatten witness
  obtain ⟨M, φ, F, hM, hleast, hb, hF, huniq, hcover⟩ := witness
  have hcount (n : Nat) : IsCountableIn M (ArithCodeSet φ (fun _ => False) n) := by
    refine ⟨_, singleton_code hM (hF n).1, ?_⟩
    intro X _ hX
    refine ⟨0, fun m => (huniq n X hX m).trans ?_⟩
    change F n m ↔ ∃ j, cantorPair 0 m = cantorPair 0 j ∧ F n j
    exact ⟨fun h => ⟨m, rfl, h⟩, fun ⟨j, hj, h⟩ => (pair_inj hj).2 ▸ h⟩
  -- An enumeration of the witnesses would, after flattening their rows,
  -- enumerate every real of the model, including its own diagonal complement.
  have hnot : ¬ IsCountableIn M (ArithCodeUnion φ (fun _ => False)) := by
    rintro ⟨U, hU, henum⟩
    obtain ⟨E, hE, hflat⟩ := flatten M hM U hU
    obtain ⟨n, k, hnk⟩ := hcover _ (diagonal hM hE)
    obtain ⟨i, hi⟩ := henum (F n) (hF n).1 ⟨n, (hF n).2⟩
    let j := cantorPair i k
    have hbad : (¬ slice E j j) ↔ slice E j j :=
      (hnk j).trans ((hi (cantorPair k j)).trans (hflat i k j).symm)
    by_cases h : slice E j j
    · exact hbad.mpr h h
    · exact h (hbad.mp h)
  have hfull : IsCountableIn FullOmegaModel (ArithCodeUnion φ (fun _ => False)) := by
    refine ⟨fun z => ∃ n m, z = cantorPair n m ∧ F n m, trivial, ?_⟩
    rintro X _ ⟨n, hn⟩
    refine ⟨n, fun m => (huniq n X hn m).trans ?_⟩
    change F n m ↔ ∃ i j, cantorPair n m = cantorPair i j ∧ F i j
    constructor
    · exact fun h => ⟨n, m, rfl, h⟩
    · rintro ⟨i, j, hij, h⟩
      obtain ⟨rfl, rfl⟩ := pair_inj hij
      exact h
  refine ⟨⟨M, hM, hleast, ?_, φ, hb, ?_, hnot, hfull⟩, ?_, ?_⟩
  · intro hp
    have hempty : M.Mem (fun _ => False) := by
      refine M.ext _ _ (fun _ => ?_) (hM.arith_comp (.lt .zero .zero) 0 trivial
        (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun _ => 0))
      exact ⟨Nat.lt_irrefl 0, False.elim⟩
    have hb' : UsesSetBound 2 φ := by
      clear hcount hnot hfull hF huniq hcover
      induction φ <;> simp_all [UsesSetBound] <;> omega
    exact hnot (hp φ _ hb' hempty hcount)
  · intro n
    exact ⟨⟨F n, (hF n).1, (hF n).2, fun Y _ hY => huniq n Y hY⟩, hcount n⟩
  · exact ⟨⟨fun _ => False, trivial⟩, fun _ _ _ _ _ _ => trivial⟩
  · intro N hN huniform ψ P hψ hP hcounts
    obtain ⟨U, hU, hu⟩ := huniform ψ P hψ hP hcounts
    obtain ⟨E, hE, he⟩ := flatten N hN U hU
    refine ⟨E, hE, ?_⟩
    rintro X hX ⟨n, hn⟩
    obtain ⟨k, hk⟩ := hu n X hX hn
    exact ⟨cantorPair n k, fun m => (hk m).trans (he n k m).symm⟩

/-- Proof of the coding step, independent of the witness-family construction. -/
theorem flatten_proved : H1 := by
  intro M hM U hU
  let E : Nat → Prop := fun z =>
    ∃ n k m, z = cantorPair (cantorPair n k) m ∧ U (cantorPair n (cantorPair k m))
  refine ⟨E, ?_, ?_⟩
  · obtain ⟨G, hb, he⟩ := pair_formula
    let v := ArithTerm.var
    let ψ : ArithForm := ArithForm.ex <| ArithForm.ex <| ArithForm.ex <|
      ArithForm.ex <| ArithForm.ex <| ArithForm.ex <|
      .and (G (v 5) (v 4) (v 2)) (.and (G (v 2) (v 3) (v 6))
        (.and (G (v 4) (v 3) (v 1)) (.and (G (v 5) (v 1) (v 0)) (.mem 0 (v 0)))))
    apply comp_one hM hU (φ := ψ)
    · exact ⟨hb _ _ _ _, hb _ _ _ _, hb _ _ _ _, hb _ _ _ _, Nat.zero_lt_succ 0⟩
    · intro z
      simp only [ψ, Holds, he, evalTerm, v, envCons, setEnvPad,
        dif_pos (show (0 : Nat) < 1 by decide)]
      constructor
      · rintro ⟨n, k, m, hz, hu⟩
        exact ⟨n, k, m, cantorPair n k, cantorPair k m, cantorPair n (cantorPair k m),
          rfl, hz, rfl, rfl, hu⟩
      · rintro ⟨n, k, m, p, q, r, rfl, hz, rfl, rfl, hu⟩
        exact ⟨n, k, m, hz, hu⟩
  · intro n k m
    change (∃ a b c, cantorPair (cantorPair n k) m = cantorPair (cantorPair a b) c ∧
      U (cantorPair a (cantorPair b c))) ↔ U (cantorPair n (cantorPair k m))
    constructor
    · rintro ⟨a, b, c, h, hx⟩
      obtain ⟨hab, rfl⟩ := pair_inj h
      obtain ⟨rfl, rfl⟩ := pair_inj hab
      exact hx
    · exact fun h => ⟨n, k, m, rfl, h⟩

end OMA.R_mo_435160_R1
