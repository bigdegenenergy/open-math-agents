import OMAStatements.S_mo_294730
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_294730

namespace OMA.P_mo_294730

def prefixCondition {D : Type} (U : (Nat → D) → Prop) : Prop :=
  ∀ x, U x → ∃ n : Nat, ∀ y, (∀ k < n, y k = x k) → U y

lemma cylinder {D : Type} (x : Nat → D) (n : Nat) :
    prefixCondition (fun y => ∀ k < n, y k = x k) :=
  fun _ hx => ⟨n, fun _ hy k hk => (hy k hk).trans (hx k hk)⟩

lemma prefixHaus {D : Type} (t : TopSpace (Nat → D))
    (ht : ∀ U, prefixCondition U → t.IsOpen U) : IsHausdorff t := by
  intro x y h
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
    by_contra! he
    exact h (funext he)
  refine ⟨_, _, ht _ (cylinder x (k+1)), ht _ (cylinder y (k+1)),
    fun _ _ => rfl, fun _ _ => rfl, fun z ⟨hx, hy⟩ => hk ?_⟩
  exact (hx k (Nat.lt_succ_self k)).symm.trans (hy k (Nat.lt_succ_self k))

lemma transferCompact {X : Type} [TopologicalSpace X] [CompactSpace X]
    (t : TopSpace X) (ht : ∀ U, t.IsOpen U → _root_.IsOpen U) :
    IsCompact t (fun _ => True) := by
  classical
  intro F hF hc
  obtain ⟨s, hs⟩ := (isCompact_univ : _root_.IsCompact (Set.univ : Set X)).elim_finite_subcover
    (fun i : {U // F U} => (i.val : Set X)) (fun i => ht _ (hF _ i.property))
    (fun x _ => by
      obtain ⟨U, hU, hx⟩ := hc x trivial
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩)
  refine ⟨s.toList.map Subtype.val, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hU
    exact i.property
  · intro x _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ x))
    obtain ⟨his, hix⟩ := Set.mem_iUnion.mp hi
    exact ⟨i.val, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr his, rfl⟩, hix⟩

lemma prefixOpen {D : Type} [TopologicalSpace D] [DiscreteTopology D]
    (U : Set (Nat → D)) (h : prefixCondition U) : _root_.IsOpen U := by
  apply isOpen_pi_iff.mpr
  intro x hx
  obtain ⟨n, hn⟩ := h x hx
  exact ⟨Finset.range n, fun k => {x k}, fun _ _ => ⟨isOpen_discrete _, rfl⟩,
    fun y hy => hn y fun k hk => hy k (Finset.mem_range.mpr hk)⟩

lemma prefixCompact {D : Type} [Finite D] (t : TopSpace (Nat → D))
    (ht : ∀ U, t.IsOpen U → prefixCondition U) : IsCompact t (fun _ => True) := by
  letI : TopologicalSpace D := ⊥
  letI : DiscreteTopology D := ⟨rfl⟩
  exact transferCompact t (fun U h => prefixOpen U (ht U h))

lemma localOfCompact {X : Type} {t : TopSpace X} (h : IsCompact t (fun _ => True)) :
    IsLocallyCompact t := fun _ =>
  ⟨_, _, t.isOpen_univ, trivial, fun _ _ => trivial, h⟩

def discreteGroup {X : Type} (g : AbGroup X) : TopAbGroup X where
  grp := g
  top := discreteTop X
  continuous_add := fun U _ p hp =>
    ⟨(· = p.1), (· = p.2), trivial, trivial, rfl, rfl,
      fun ⟨_, _⟩ h₁ h₂ => by cases h₁; cases h₂; exact hp⟩
  continuous_neg := fun _ _ => trivial

lemma discreteHaus (X : Type) : IsHausdorff (discreteTop X) :=
  fun x y h => ⟨(· = x), (· = y), trivial, trivial, rfl, rfl,
    fun _ ⟨hx, hy⟩ => h (hx.symm.trans hy)⟩

lemma discreteLocal (X : Type) : IsLocallyCompact (discreteTop X) := by
  intro x
  refine ⟨(· = x), (· = x), trivial, rfl, fun _ h => h, ?_⟩
  intro F _ hc
  obtain ⟨U, hU, hx⟩ := hc x rfl
  exact ⟨[U], by simpa, by simpa using hx⟩

def groupA : AbGroup SheafA where
  add := addA
  zero := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩
  neg := fun a => ⟨fun k => -a.val k, by
    obtain ⟨n, hn⟩ := a.property
    exact ⟨n, fun k hk => by
      change -a.val k = 0
      simp [hn k hk]⟩⟩
  add_assoc := fun a b c => Subtype.ext (funext fun k =>
    Int.add_assoc (a.val k) (b.val k) (c.val k))
  add_comm := fun a b => Subtype.ext (funext fun k => Int.add_comm (a.val k) (b.val k))
  zero_add := fun a => Subtype.ext (funext fun k => Int.zero_add (a.val k))
  add_left_neg := fun a => Subtype.ext (funext fun k => by change -a.val k + a.val k = 0; omega)

def groupB : TopAbGroup SheafB where
  grp :=
    { add := addB, zero := zeroB, neg := negB
      add_assoc := fun a b c => funext fun k =>
        (by decide : ∀ x y z : Fin 4, addZ4 (addZ4 x y) z = addZ4 x (addZ4 y z)) (a k) (b k) (c k)
      add_comm := fun a b => funext fun k =>
        (by decide : ∀ x y : Fin 4, addZ4 x y = addZ4 y x) (a k) (b k)
      zero_add := fun a => funext fun k =>
        (by decide : ∀ x : Fin 4, addZ4 zeroZ4 x = x) (a k)
      add_left_neg := fun a => funext fun k =>
        (by decide : ∀ x : Fin 4, addZ4 (negZ4 x) x = zeroZ4) (a k) }
  top := topB
  continuous_add := by
    intro U h p hp
    obtain ⟨n, hn⟩ := h _ hp
    exact ⟨_, _, cylinder p.1 n, cylinder p.2 n, fun _ _ => rfl, fun _ _ => rfl,
      fun q hq hq' => hn _ fun k hk => congrArg₂ addZ4 (hq k hk) (hq' k hk)⟩
  continuous_neg := by
    intro U h x hx
    obtain ⟨n, hn⟩ := h _ hx
    exact ⟨n, fun y hy => hn _ fun k hk => congrArg negZ4 (hy k hk)⟩

lemma fixedCompact (H : OpenSubgroupG) :
    IsCompact (subtypeTop topB (fun b => ∀ g, H.mem g → actB g b = b)) (fun _ => True) := by
  letI : TopologicalSpace (Fin 4) := ⊥
  letI : DiscreteTopology (Fin 4) := ⟨rfl⟩
  let K : Set SheafB := fun b => ∀ g, H.mem g → actB g b = b
  have hc : IsClosed K := by
    apply isOpen_compl_iff.mp
    apply prefixOpen
    intro x hx
    change ¬ (∀ g, H.mem g → actB g x = x) at hx
    push Not at hx
    obtain ⟨g, hg, he⟩ := hx
    obtain ⟨k, hk⟩ : ∃ k, actB g x k ≠ x k := by
      by_contra! hh
      exact he (funext hh)
    exact ⟨k+1, fun y hy h => hk (by
      have h' := congrFun (h g hg) k
      have hy' := hy k (Nat.lt_succ_self k)
      simpa only [actB, hy'] using h')⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  refine transferCompact (X := K) (subtypeTop topB K) ?_
  rintro V ⟨U, hU, he⟩
  exact isOpen_induced_iff.mpr ⟨U, prefixOpen U hU, Set.ext fun x => (he x).symm⟩

lemma fixedData (H : OpenSubgroupG) :
    ∃ (f : InvA H → InvB H) (n : Nat),
      (∀ x, (f x).val = phi x.val) ∧ ∀ x k, n ≤ k → (f x).val k = zeroZ4 := by
  obtain ⟨n, hn⟩ := H.contains_cylinder
  have hz (x : InvA H) (g : ProfiniteG) (hg : H.mem g) (k : Nat) (hk : g k = true) :
      x.val.val k = 0 := by
    have he := congrArg (fun a : SheafA => a.val k) (x.property g hg)
    simp only [actA, hk, if_true] at he
    omega
  refine ⟨fun x => ⟨phi x.val, ?_⟩, n, fun _ => rfl, ?_⟩
  · intro g hg
    funext k
    cases hk : g k
    · simp [actB, hk]
    · simp only [actB, hk, if_true, phi, hz x g hg k hk]
      rfl
  · intro x k hk
    change intMod4 (x.val.val k) = zeroZ4
    rw [hz x (basisG k) (hn _ fun j hj => by
      simp [basisG, show j ≠ k by omega]) k (by simp [basisG])]
    rfl

def cut (a : ProfiniteG) (n : Nat) : Z1ContA where
  fn g := ⟨fun k => if k < n ∧ a k = true ∧ g k = true then 1 else 0,
    ⟨n, fun k hk => by simp [Nat.not_lt.mpr hk]⟩⟩
  cocycle g h := by
    apply Subtype.ext
    funext k
    dsimp [addA, actA, addG]
    have hb (b : Bool) : b = false ∨ b = true := by cases b <;> simp
    by_cases hk : k < n
    · rcases hb (a k) with ha | ha <;> rcases hb (g k) with hg | hg <;>
        rcases hb (h k) with hh | hh <;> simp [hk, ha, hg, hh]
    · simp [hk]
  locally_const := ⟨n, fun g h hgh => Subtype.ext (funext fun k => by
    by_cases hk : k < n
    · simp [hk, hgh k hk]
    · simp [hk])⟩

lemma cutEval (a : ProfiniteG) (n k : Nat) :
    evalH1B (phiToH1B (cut a n)) k = if k < n then a k else false := by
  change decide ((intMod4 (if k < n ∧ a k = true ∧ basisG k k = true then 1 else 0)).val % 2 = 1) = _
  by_cases hk : k < n <;> cases ha : a k <;> simp [hk, ha, basisG, intMod4]

def spike (n : Nat) := cut (basisG n) (n+1)

lemma spikeValue {n k : Nat} (hk : k < n) (g : ProfiniteG) :
    phi ((spike n).fn g) k = zeroZ4 := by
  change intMod4 (if k < n+1 ∧ basisG n k = true ∧ g k = true then 1 else 0) = _
  simp [basisG, show k ≠ n by omega, intMod4, zeroZ4]

lemma spikeNe (n : Nat) : phiToH1B (spike n) ≠ zeroH1B := by
  intro he
  have h := congrArg (fun c => evalH1B c n) he
  change evalH1B (phiToH1B (cut (basisG n) (n+1))) n = false at h
  simp [cutEval, Nat.lt_succ_self, basisG] at h

lemma cutZero : phiToH1B (cut zeroG 0) = zeroH1B := by congr 1

theorem proveAll : Part1DiscreteTopologyAlwaysWorks ∧
    Part2CanonicalProfiniteCounterexample ∧ Part3DenseInCompactHausdorffQuotient := by
  have hB := prefixCompact (D := Fin 4) topB (fun _ h => h)
  have hC := prefixCompact (D := Bool) topCantor (fun _ h => h)
  have conv : ∀ V, quotTopH1B.IsOpen V → V zeroH1B →
      ∃ N, ∀ n, N ≤ n → V (phiToH1B (spike n)) := by
    intro V hV hz
    obtain ⟨N, hN⟩ := hV zeroZ1B hz
    exact ⟨N, fun n hn => hN _ fun g k hk => spikeValue (lt_of_lt_of_le hk hn) g⟩
  refine ⟨?_, ⟨⟨discreteGroup groupA, rfl, discreteHaus _, discreteLocal _⟩,
    ⟨groupB, rfl, prefixHaus topB (fun _ h => h), hB, localOfCompact hB⟩, ?_,
    ⟨spike, spikeNe, conv⟩, ?_⟩,
    ⟨prefixHaus topCantor (fun _ h => h), hC, localOfCompact hC, ?_, ?_, ?_⟩⟩
  · intro G H gG gH f _
    exact ⟨discreteGroup gG, discreteGroup gH, rfl, rfl, discreteHaus _, discreteLocal _,
      discreteHaus _, discreteLocal _, fun _ _ => trivial,
      fun x => ⟨(· = f x), trivial, rfl, fun _ h => h⟩⟩
  · intro H
    obtain ⟨f, n, hf, hn⟩ := fixedData H
    refine ⟨f, hf, ?_, localOfCompact (fixedCompact H), fun _ _ => trivial, ?_⟩
    · intro x y h
      obtain ⟨U, V, hU, hV, hx, hy, he⟩ :=
        prefixHaus topB (fun _ h => h) x.val y.val (fun eq => h (Subtype.ext eq))
      exact ⟨_, _, ⟨U, hU, fun _ => Iff.rfl⟩, ⟨V, hV, fun _ => Iff.rfl⟩, hx, hy,
        fun z => he z.val⟩
    · intro x
      refine ⟨_, ⟨_, cylinder (f x).val n, fun _ => Iff.rfl⟩, fun _ _ => rfl, ?_⟩
      intro y hy
      apply Subtype.ext
      funext k
      by_cases hk : k < n
      · exact hy k hk
      · exact (hn y k (Nat.le_of_not_lt hk)).trans (hn x k (Nat.le_of_not_lt hk)).symm
  · intro h
    obtain ⟨V, ho, hz, hi⟩ := h (cut zeroG 0)
    rw [cutZero] at hz hi
    obtain ⟨N, hN⟩ := conv V ho hz
    exact spikeNe N (hi _ (hN N le_rfl))
  · intro U hU c hc
    obtain ⟨N, hN⟩ := hU _ hc
    exact ⟨N, fun c' he => hN _ fun k hk =>
      congrArg (fun b : Fin 4 => decide (b.val % 2 = 1)) (he (basisG k) k hk)⟩
  · rintro U hU ⟨a, ha⟩
    obtain ⟨n, hn⟩ := hU a ha
    exact ⟨cut a n, hn _ fun k hk => by simp [cutEval, hk]⟩
  · intro h
    obtain ⟨U, hU, h0, hi⟩ := h (cut zeroG 0)
    obtain ⟨n, hn⟩ := hU _ h0
    have he := hi (spike n) (hn _ fun k hk => by
      simp [spike, cutEval, basisG, show k ≠ n by omega])
    have hh := congrFun he n
    simp [spike, cutEval, basisG, Nat.lt_succ_self] at hh

end OMA.P_mo_294730

theorem OMA.solution : type_of% @OMA.S_mo_294730.main :=
  OMA.P_mo_294730.proveAll
