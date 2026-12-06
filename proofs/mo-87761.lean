import OMAStatements.S_mo_87761
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

open OMA.S_mo_87761

namespace OMA.P_mo_87761

lemma nearest_symm {d : ℕ} {x y : Lattice d} (h : Nearest x y) : Nearest y x := by
  rcases h with ⟨i, hi, hne⟩
  exact ⟨i, hi.symm, fun j hj => (hne j hj).symm⟩

lemma nearest_irrefl {d : ℕ} {x : Lattice d} : ¬ Nearest x x := by
  rintro ⟨i, hi, _⟩
  omega

lemma nearest_abs_le_one {d : ℕ} {x y : Lattice d} (h : Nearest x y) (i : Fin d) :
    x i ≤ y i + 1 ∧ y i ≤ x i + 1 := by
  rcases h with ⟨j, hj, hne⟩
  by_cases hij : i = j
  · subst hij
    omega
  · have hEq := hne i hij
    omega

lemma reachable_induce_of_path {d : ℕ} {G : SimpleGraph (Lattice d)} {s : Set (Lattice d)}
    (p : ℕ → Lattice d) (hadj : ∀ n, G.Adj (p n) (p (n + 1)))
    {m : ℕ} (hm : ∀ k ≥ m, p k ∈ s) (k : ℕ) :
    (G.induce s).Reachable ⟨p m, hm m le_rfl⟩ ⟨p (m + k), hm (m + k) (Nat.le_add_right m k)⟩ := by
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have hadj' : (G.induce s).Adj
        ⟨p (m + k), hm (m + k) (Nat.le_add_right m k)⟩
        ⟨p (m + k + 1), hm (m + k + 1) (by omega)⟩ := hadj (m + k)
    exact ih.trans hadj'.reachable

lemma exists_not_mem_of_finite_clusters {d : ℕ} {G : SimpleGraph (Lattice d)}
    {s : Set (Lattice d)} (hfin : FiniteClustersOn G s)
    (p : ℕ → Lattice d) (hinj : Function.Injective p) (hadj : ∀ n, G.Adj (p n) (p (n + 1)))
    (N : ℕ) : ∃ k ≥ N, p k ∉ s := by
  by_contra h
  push_neg at h
  let f : ℕ → s := fun k => ⟨p (N + k), h (N + k) (Nat.le_add_right N k)⟩
  have hsub : Set.range f ⊆ {y | (G.induce s).Reachable ⟨p N, h N le_rfl⟩ y} := by
    rintro y ⟨k, rfl⟩
    exact reachable_induce_of_path p hadj h k
  have hinj' : Function.Injective f := by
    intro a b hab
    have hval : p (N + a) = p (N + b) := congrArg Subtype.val hab
    have hEq := hinj hval
    omega
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hinj'
  exact hinf ((hfin ⟨p N, h N le_rfl⟩).subset hsub)

lemma repeated_crossings {d : ℕ} (G : SimpleGraph (Lattice d))
    (hnear : ∀ x y, G.Adj x y → Nearest x y)
    (i : Fin d) (t : ℤ)
    (hle : FiniteClustersOn G {x | x i ≤ t})
    (hge : FiniteClustersOn G {x | t ≤ x i}) :
    RepeatedCoordinateCrossings G i t := by
  intro p hinj hadj N
  constructor
  · obtain ⟨m, hmN, hm⟩ := exists_not_mem_of_finite_clusters hge p hinj hadj N
    have hmlt : p m i < t := by
      simp only [Set.mem_setOf_eq, not_le] at hm
      exact hm
    obtain ⟨k, hkm, hk⟩ := exists_not_mem_of_finite_clusters hle p hinj hadj m
    have hkgt : t < p k i := by
      simp only [Set.mem_setOf_eq, not_le] at hk
      exact hk
    have hex : ∃ delta : ℕ, t < p (m + delta) i := ⟨k - m, by rwa [Nat.add_sub_of_le hkm]⟩
    classical
    let d0 := Nat.find hex
    have hd0_spec : t < p (m + d0) i := Nat.find_spec hex
    have hd0_ne : d0 ≠ 0 := by
      intro h0
      rw [h0, Nat.add_zero] at hd0_spec
      omega
    obtain ⟨d1, hd1⟩ := Nat.exists_eq_succ_of_ne_zero hd0_ne
    have hprev : ¬ (t < p (m + d1) i) := Nat.find_min hex (by omega)
    have hstep := nearest_abs_le_one (hnear _ _ (hadj (m + d1))) i
    have hsucc : m + d0 = m + d1 + 1 := by omega
    rw [hsucc] at hd0_spec
    exact ⟨m, hmN, m + d1, Nat.le_add_right m d1, hmlt, by omega, by omega⟩
  · obtain ⟨m, hmN, hm⟩ := exists_not_mem_of_finite_clusters hle p hinj hadj N
    have hmgt : t < p m i := by
      simp only [Set.mem_setOf_eq, not_le] at hm
      exact hm
    obtain ⟨k, hkm, hk⟩ := exists_not_mem_of_finite_clusters hge p hinj hadj m
    have hklt : p k i < t := by
      simp only [Set.mem_setOf_eq, not_le] at hk
      exact hk
    have hex : ∃ delta : ℕ, p (m + delta) i < t := ⟨k - m, by rwa [Nat.add_sub_of_le hkm]⟩
    classical
    let d0 := Nat.find hex
    have hd0_spec : p (m + d0) i < t := Nat.find_spec hex
    have hd0_ne : d0 ≠ 0 := by
      intro h0
      rw [h0, Nat.add_zero] at hd0_spec
      omega
    obtain ⟨d1, hd1⟩ := Nat.exists_eq_succ_of_ne_zero hd0_ne
    have hprev : ¬ (p (m + d1) i < t) := Nat.find_min hex (by omega)
    have hstep := nearest_abs_le_one (hnear _ _ (hadj (m + d1))) i
    have hsucc : m + d0 = m + d1 + 1 := by omega
    rw [hsucc] at hd0_spec
    exact ⟨m, hmN, m + d1, Nat.le_add_right m d1, hmgt, by omega, by omega⟩

def shell {d : ℕ} (x : Lattice d) : ℕ :=
  Finset.univ.sup (fun i => (x i).natAbs)

lemma natAbs_le_shell {d : ℕ} (x : Lattice d) (i : Fin d) : (x i).natAbs ≤ shell x :=
  Finset.le_sup (f := fun j => (x j).natAbs) (Finset.mem_univ i)

lemma shell_le_iff {d : ℕ} {x : Lattice d} {r : ℕ} :
    shell x ≤ r ↔ ∀ i, (x i).natAbs ≤ r := by
  simp [shell]

lemma shell_eq_of_bounds {d : ℕ} {x : Lattice d} {r : ℕ}
    (hle : ∀ i, (x i).natAbs ≤ r) (hex : ∃ i, (x i).natAbs = r) : shell x = r := by
  apply le_antisymm
  · exact shell_le_iff.mpr hle
  · rcases hex with ⟨i, hi⟩
    rw [← hi]
    exact natAbs_le_shell x i

lemma exists_coord_eq_shell {d : ℕ} (hd : 0 < d) (x : Lattice d) :
    ∃ i : Fin d, (x i).natAbs = shell x := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j => (x j).natAbs)
  exact ⟨i, hi.symm⟩

def axisPt {d : ℕ} (i : Fin d) (v : ℤ) : Lattice d :=
  Function.update 0 i v

lemma shell_axisPt {d : ℕ} (i : Fin d) (v : ℤ) : shell (axisPt i v) = v.natAbs := by
  apply shell_eq_of_bounds
  · intro j
    by_cases hji : j = i
    · subst hji
      simp [axisPt]
    · simp [axisPt, hji]
  · exact ⟨i, by simp [axisPt]⟩

def bridgeDir {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : Fin d :=
  ⟨(r / 2) % d, Nat.mod_lt _ (by omega)⟩

def bridgeSign (r : ℕ) : ℤ :=
  if r % 2 = 0 then 1 else -1

def bridgeLo {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : Lattice d :=
  axisPt (bridgeDir hd r) (bridgeSign r * (r : ℤ))

def bridgeHi {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : Lattice d :=
  axisPt (bridgeDir hd r) (bridgeSign r * ((r : ℤ) + 1))

lemma shell_bridgeLo {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : shell (bridgeLo hd r) = r := by
  rw [bridgeLo, shell_axisPt]
  unfold bridgeSign
  split_ifs <;> simp

lemma shell_bridgeHi {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : shell (bridgeHi hd r) = r + 1 := by
  rw [bridgeHi, shell_axisPt]
  unfold bridgeSign
  split_ifs <;> omega

lemma nearest_bridge {d : ℕ} (hd : 2 ≤ d) (r : ℕ) : Nearest (bridgeLo hd r) (bridgeHi hd r) := by
  refine ⟨bridgeDir hd r, ?_, ?_⟩
  · simp only [bridgeLo, bridgeHi, axisPt, Function.update_self]
    unfold bridgeSign
    split_ifs <;> omega
  · intro j hj
    simp [bridgeLo, bridgeHi, axisPt, hj]

def shellGraph {d : ℕ} (hd : 2 ≤ d) : SimpleGraph (Lattice d) where
  Adj x y := (Nearest x y ∧ shell x = shell y) ∨
    ∃ r, (x = bridgeLo hd r ∧ y = bridgeHi hd r) ∨ (x = bridgeHi hd r ∧ y = bridgeLo hd r)
  symm := ⟨by
    rintro x y (⟨hn, hs⟩ | ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨nearest_symm hn, hs.symm⟩
    · exact Or.inr ⟨r, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨r, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨by
    rintro x (⟨hn, _⟩ | ⟨r, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
    · exact nearest_irrefl hn
    · have hEq := congrArg shell (h1.symm.trans h2)
      rw [shell_bridgeLo, shell_bridgeHi] at hEq
      omega
    · have hEq := congrArg shell (h1.symm.trans h2)
      rw [shell_bridgeHi, shell_bridgeLo] at hEq
      omega⟩

lemma shellGraph_nearest {d : ℕ} (hd : 2 ≤ d) {x y : Lattice d}
    (h : (shellGraph hd).Adj x y) : Nearest x y := by
  rcases h with ⟨hn, _⟩ | ⟨r, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact hn
  · exact nearest_bridge hd r
  · exact nearest_symm (nearest_bridge hd r)

lemma reachable_update_coord {d : ℕ} (hd : 2 ≤ d) {r : ℕ} {k : Fin d} {v : ℤ} (hv : v.natAbs ≤ r) :
    ∀ n : ℕ, ∀ x : Lattice d, (v - x k).natAbs = n →
      shell x = r → (∃ j, j ≠ k ∧ (x j).natAbs = r) →
      (shellGraph hd).Reachable x (Function.update x k v) := by
  intro n
  induction n with
  | zero =>
    intro x hdiff _ _
    have hvk : v = x k := by omega
    rw [hvk, Function.update_eq_self]
  | succ n ih =>
    intro x hdiff hx hother
    let step : ℤ := if x k < v then x k + 1 else x k - 1
    let x' : Lattice d := Function.update x k step
    have hxk_le : (x k).natAbs ≤ r := by
      rw [← hx]
      exact natAbs_le_shell x k
    have hstep_le : step.natAbs ≤ r := by
      dsimp [step]
      split_ifs <;> omega
    have hx'_shell : shell x' = r := by
      apply shell_eq_of_bounds
      · intro i
        by_cases hik : i = k
        · subst hik
          simpa [x'] using hstep_le
        · simp only [x', Function.update_of_ne hik]
          rw [← hx]
          exact natAbs_le_shell x i
      · rcases hother with ⟨j, hjk, hjr⟩
        exact ⟨j, by simpa [x', Function.update_of_ne hjk] using hjr⟩
    have hnear : Nearest x x' := by
      refine ⟨k, ?_, fun j hjk => by simp [x', Function.update_of_ne hjk]⟩
      dsimp [x', step]
      simp only [Function.update_self]
      split_ifs <;> omega
    have hadj : (shellGraph hd).Adj x x' := Or.inl ⟨hnear, hx.trans hx'_shell.symm⟩
    have hdiff' : (v - x' k).natAbs = n := by
      dsimp [x', step]
      simp only [Function.update_self]
      split_ifs <;> omega
    have hother' : ∃ j, j ≠ k ∧ (x' j).natAbs = r := by
      rcases hother with ⟨j, hjk, hjr⟩
      exact ⟨j, hjk, by simpa [x', Function.update_of_ne hjk] using hjr⟩
    have hreach' := ih x' hdiff' hx'_shell hother'
    have hupd : Function.update x' k v = Function.update x k v := by
      dsimp [x']
      exact Function.update_idem step v x
    rw [hupd] at hreach'
    exact hadj.reachable.trans hreach'

lemma reachable_zero_finset {d : ℕ} (hd : 2 ≤ d) {r : ℕ} {x : Lattice d} {j : Fin d}
    (hx : shell x = r) (hj : (x j).natAbs = r) (S : Finset (Fin d)) (hjS : j ∉ S) :
    (shellGraph hd).Reachable x (fun i => if i ∈ S then 0 else x i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using SimpleGraph.Reachable.refl x
  | @insert k S hkS ih =>
    have hjk : j ≠ k := fun h => hjS (h ▸ Finset.mem_insert_self k S)
    have hjS' : j ∉ S := fun h => hjS (Finset.mem_insert_of_mem h)
    let y : Lattice d := fun i => if i ∈ S then 0 else x i
    have hxy : (shellGraph hd).Reachable x y := ih hjS'
    have hy_shell : shell y = r := by
      apply shell_eq_of_bounds
      · intro i
        dsimp [y]
        split_ifs
        · simp
        · rw [← hx]
          exact natAbs_le_shell x i
      · exact ⟨j, by simpa [y, hjS'] using hj⟩
    have hother : ∃ j', j' ≠ k ∧ (y j').natAbs = r :=
      ⟨j, hjk, by simpa [y, hjS'] using hj⟩
    have hyz : (shellGraph hd).Reachable y (Function.update y k 0) :=
      reachable_update_coord hd (by simp) _ y rfl hy_shell hother
    have hEq : Function.update y k 0 = fun i => if i ∈ insert k S then 0 else x i := by
      funext i
      by_cases hik : i = k
      · subst hik
        simp [y]
      · simp [y, hik]
    rw [hEq] at hyz
    exact hxy.trans hyz

lemma reachable_to_axisPt {d : ℕ} (hd : 2 ≤ d) {r : ℕ} {x : Lattice d} {j : Fin d}
    (hx : shell x = r) (hj : (x j).natAbs = r) :
    (shellGraph hd).Reachable x (axisPt j (x j)) := by
  classical
  have h := reachable_zero_finset hd hx hj (Finset.univ.erase j) (Finset.notMem_erase j _)
  have hEq : (fun i => if i ∈ Finset.univ.erase j then 0 else x i) = axisPt j (x j) := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [axisPt]
    · simp [axisPt, hij]
  rwa [hEq] at h

lemma reachable_axisPt_ne {d : ℕ} (hd : 2 ≤ d) {r : ℕ} {j k : Fin d} (hjk : j ≠ k)
    {u v : ℤ} (hu : u.natAbs = r) (hv : v.natAbs = r) :
    (shellGraph hd).Reachable (axisPt j u) (axisPt k v) := by
  let x := axisPt j u
  let y := Function.update x k v
  have hx_shell : shell x = r := by rw [shell_axisPt, hu]
  have hxy : (shellGraph hd).Reachable x y :=
    reachable_update_coord hd (le_of_eq hv) _ x rfl hx_shell
      ⟨j, hjk, by simpa [x, axisPt] using hu⟩
  have hy_shell : shell y = r := by
    apply shell_eq_of_bounds
    · intro i
      by_cases hik : i = k
      · subst hik
        simpa [y] using le_of_eq hv
      · simp only [y, Function.update_of_ne hik]
        rw [← hx_shell]
        exact natAbs_le_shell x i
    · exact ⟨k, by simpa [y] using hv⟩
  have hyz : (shellGraph hd).Reachable y (Function.update y j 0) :=
    reachable_update_coord hd (by simp) _ y rfl hy_shell
      ⟨k, hjk.symm, by simpa [y] using hv⟩
  have hEq : Function.update y j 0 = axisPt k v := by
    funext i
    by_cases hij : i = j
    · subst hij
      simp [axisPt, hjk]
    · by_cases hik : i = k
      · subst hik
        simp [y, axisPt, hjk.symm]
      · simp [y, x, axisPt, hij, hik]
  rw [hEq] at hyz
  exact hxy.trans hyz

lemma reachable_same_shell {d : ℕ} (hd : 2 ≤ d) {x y : Lattice d} (h : shell x = shell y) :
    (shellGraph hd).Reachable x y := by
  let r := shell x
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by
    intro heq
    have := congrArg Fin.val heq
    norm_num at this
  have hto0 : ∀ z : Lattice d, shell z = r → (shellGraph hd).Reachable z (axisPt i0 (r : ℤ)) := by
    intro z hz
    obtain ⟨j, hj⟩ := exists_coord_eq_shell (by omega : 0 < d) z
    rw [hz] at hj
    have h1 := reachable_to_axisPt hd hz hj
    by_cases hj0 : j = i0
    · subst hj0
      have h2 := reachable_axisPt_ne hd h01 hj (by simp : (r : ℤ).natAbs = r)
      have h3 := reachable_axisPt_ne hd h01.symm (by simp : (r : ℤ).natAbs = r)
        (by simp : (r : ℤ).natAbs = r)
      exact h1.trans (h2.trans h3)
    · have h2 := reachable_axisPt_ne hd hj0 hj (by simp : (r : ℤ).natAbs = r)
      exact h1.trans h2
  exact (hto0 x rfl).trans (hto0 y h.symm).symm

lemma shellGraph_connected {d : ℕ} (hd : 2 ≤ d) : (shellGraph hd).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  have hbridge : ∀ r : ℕ, (shellGraph hd).Reachable 0 (bridgeLo hd r) := by
    intro r
    induction r with
    | zero =>
      apply reachable_same_shell hd
      rw [shell_bridgeLo]
      simp [shell]
    | succ r ih =>
      have hadj : (shellGraph hd).Adj (bridgeLo hd r) (bridgeHi hd r) :=
        Or.inr ⟨r, Or.inl ⟨rfl, rfl⟩⟩
      have hsame : (shellGraph hd).Reachable (bridgeHi hd r) (bridgeLo hd (r + 1)) := by
        apply reachable_same_shell hd
        rw [shell_bridgeHi, shell_bridgeLo]
      exact ih.trans (hadj.reachable.trans hsame)
  intro x
  exact (hbridge (shell x)).trans (reachable_same_shell hd (shell_bridgeLo hd (shell x)))

lemma shell_le_of_walk_halfspace {d : ℕ} (hd : 2 ≤ d) {a : Fin d → ℝ} {c : ℝ} {r : ℕ}
    (hmiss : bridgeHi hd r ∉ HalfSpace a c)
    {x y : HalfSpace a c}
    (w : ((shellGraph hd).induce (HalfSpace a c)).Walk x y)
    (hx : shell x.val ≤ r) : shell y.val ≤ r := by
  induction w with
  | nil => exact hx
  | @cons u v z huv _ ih =>
    apply ih
    change (shellGraph hd).Adj u.val v.val at huv
    rcases huv with ⟨_, hEq⟩ | ⟨k, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · omega
    · have hku : k ≤ r := by
        have := congrArg shell hu
        rw [shell_bridgeLo] at this
        omega
      by_cases hkr : k = r
      · subst hkr
        exfalso
        apply hmiss
        rw [← hv]
        exact v.property
      · have := congrArg shell hv
        rw [shell_bridgeHi] at this
        omega
    · have := congrArg shell hu
      have h2 := congrArg shell hv
      rw [shell_bridgeHi] at this
      rw [shell_bridgeLo] at h2
      omega

lemma finite_shell_le {d : ℕ} (r : ℕ) : {x : Lattice d | shell x ≤ r}.Finite := by
  let B := Fin d → Finset.Icc (-(r : ℤ)) (r : ℤ)
  let f : {x : Lattice d | shell x ≤ r} → B := fun x i =>
    ⟨x.val i, Finset.mem_Icc.mpr (by
      have h := shell_le_iff.mp x.property i
      omega)⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val (congrFun hxy i)
  haveI : Finite {x : Lattice d | shell x ≤ r} := Finite.of_injective f hf
  exact Set.toFinite _

lemma shellGraph_finite_clusters_halfspace {d : ℕ} (hd : 2 ≤ d)
    (a : Fin d → ℝ) (ha : a ≠ 0) (c : ℝ) :
    FiniteClustersOn (shellGraph hd) (HalfSpace a c) := by
  have hex : ∃ i : Fin d, a i ≠ 0 := by
    by_contra h
    push_neg at h
    exact ha (funext h)
  obtain ⟨i, hai⟩ := hex
  let s : ℤ := if 0 < a i then 1 else -1
  have hpos : 0 < a i * (s : ℝ) := by
    dsimp [s]
    split_ifs with h
    · simpa using h
    · have hlt : a i < 0 := lt_of_le_of_ne (not_lt.mp h) hai
      push_cast
      linarith
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (c / (a i * (s : ℝ)))
  let k := (max (shell x.val) N + 1) * d + i.val
  let r := if 0 < a i then 2 * k else 2 * k + 1
  have hr_ge_x : shell x.val ≤ r := by
    have hk : shell x.val ≤ k := by
      dsimp [k]
      have : max (shell x.val) N + 1 ≤ (max (shell x.val) N + 1) * d :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    dsimp [r]
    split_ifs <;> omega
  have hr_ge_N : N ≤ r := by
    have hk : N ≤ k := by
      dsimp [k]
      have : max (shell x.val) N + 1 ≤ (max (shell x.val) N + 1) * d :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    dsimp [r]
    split_ifs <;> omega
  have hdir : bridgeDir hd r = i := by
    apply Fin.ext
    change (r / 2) % d = i.val
    have hr2 : r / 2 = k := by
      dsimp [r]
      split_ifs <;> omega
    rw [hr2]
    dsimp [k]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hsign : bridgeSign r = s := by
    dsimp [bridgeSign, s, r]
    split_ifs with h1 h2 h3 <;> omega
  have hmiss : bridgeHi hd r ∉ HalfSpace a c := by
    simp only [HalfSpace, Set.mem_setOf_eq, not_le]
    have hsum : ∑ j : Fin d, a j * (bridgeHi hd r j : ℝ) =
        a i * (s : ℝ) * ((r : ℝ) + 1) := by
      rw [Finset.sum_eq_single i]
      · simp [bridgeHi, hdir, hsign, axisPt]
        ring
      · intro j _ hji
        simp [bridgeHi, hdir, axisPt, hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum]
    have hN' : c < (N : ℝ) * (a i * (s : ℝ)) := (div_lt_iff₀ hpos).mp hN
    have hNr : (N : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr_ge_N
    nlinarith
  have hsub : Subtype.val '' {y | ((shellGraph hd).induce (HalfSpace a c)).Reachable x y} ⊆
      {z : Lattice d | shell z ≤ r} := by
    rintro z ⟨y, ⟨w⟩, rfl⟩
    exact shell_le_of_walk_halfspace hd hmiss w hr_ge_x
  exact Set.Finite.of_finite_image ((finite_shell_le r).subset hsub)
    (Subtype.val_injective.injOn)

lemma infinite_lattice {d : ℕ} (hd : 2 ≤ d) : (Set.univ : Set (Lattice d)).Infinite := by
  let i0 : Fin d := ⟨0, by omega⟩
  have hinj : Function.Injective (fun n : ℕ => axisPt i0 (n : ℤ)) := by
    intro a b hab
    have h := congrFun hab i0
    simp only [axisPt, Function.update_self] at h
    exact Int.ofNat.inj h
  exact (Set.infinite_range_of_injective hinj).mono (Set.subset_univ _)

end OMA.P_mo_87761

theorem OMA.solution : type_of% @OMA.S_mo_87761.main := by
  refine ⟨?_, ?_⟩
  · intro d G hnear i t hle hge
    exact OMA.P_mo_87761.repeated_crossings G hnear i t hle hge
  · intro d hd
    refine ⟨OMA.P_mo_87761.shellGraph hd,
      fun _ _ h => OMA.P_mo_87761.shellGraph_nearest hd h,
      OMA.P_mo_87761.shellGraph_connected hd,
      OMA.P_mo_87761.infinite_lattice hd,
      fun a ha c => OMA.P_mo_87761.shellGraph_finite_clusters_halfspace hd a ha c⟩
