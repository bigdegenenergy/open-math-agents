import OMAStatements.S_mo_81129

open OMA.S_mo_81129

namespace OMA.P_mo_81129

/-! Section 1: Basic lemmas on intSumFin -/

lemma intSumFin_zero {n : Nat} (f : Fin n → Int) (hf : ∀ i, f i = 0) :
    intSumFin f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intSumFin]
    rw [hf ⟨0, Nat.zero_lt_succ m⟩, ih (fun j => f j.succ) (fun j => hf j.succ)]
    omega

lemma intSumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    intSumFin f = intSumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intSumFin]
    rw [h ⟨0, Nat.zero_lt_succ m⟩, ih (fun j => h j.succ)]

lemma intSumFin_add {n : Nat} (f g : Fin n → Int) :
    intSumFin (fun i => f i + g i) = intSumFin f + intSumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [intSumFin]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    omega

lemma intSumFin_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    intSumFin (fun i => c * f i) = c * intSumFin f := by
  induction n with
  | zero => simp [intSumFin]
  | succ m ih =>
    simp only [intSumFin]
    rw [ih (fun j => f j.succ), Int.mul_add]

lemma intSumFin_const {n : Nat} (c : Int) :
    intSumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => simp [intSumFin]
  | succ m ih =>
    simp only [intSumFin]
    rw [ih]
    have hcoe : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hcoe, Int.add_mul, Int.one_mul]
    omega

lemma intSumFin_nonneg {n : Nat} (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ intSumFin f := by
  induction n with
  | zero => simp [intSumFin]
  | succ m ih =>
    simp only [intSumFin]
    have h0 := hf ⟨0, Nat.zero_lt_succ m⟩
    have hrest := ih (fun j => f j.succ) (fun j => hf j.succ)
    omega

lemma intSumFin_zero_of_nonneg {n : Nat} (f : Fin n → Int)
    (hf : ∀ i, 0 ≤ f i) (hsum : intSumFin f ≤ 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    simp only [intSumFin] at hsum
    have h0 : 0 ≤ f ⟨0, Nat.zero_lt_succ m⟩ := hf ⟨0, Nat.zero_lt_succ m⟩
    have hrest : 0 ≤ intSumFin (fun j : Fin m => f j.succ) :=
      intSumFin_nonneg (fun j => f j.succ) (fun j => hf j.succ)
    have hf0 : f ⟨0, Nat.zero_lt_succ m⟩ = 0 := by omega
    have hrest0 : intSumFin (fun j : Fin m => f j.succ) ≤ 0 := by omega
    have hsucc := ih (fun j => f j.succ) (fun j => hf j.succ) hrest0
    intro i
    rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
    · have heq : i = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hi0
      rw [heq]; exact hf0
    · let j : Fin m := ⟨i.1 - 1, by omega⟩
      have heq : i = j.succ := Fin.ext (by simp [j, Fin.succ]; omega)
      rw [heq]; exact hsucc j

lemma intSumFin_eq_single_add_erase {n : Nat} (f : Fin n → Int) (a : Fin n) :
    intSumFin f = f a + intSumFin (fun j => if j = a then 0 else f j) := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ m ih =>
    rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
    · have ha : a = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext ha0
      rw [ha]
      simp only [intSumFin, if_true]
      have hcongr : intSumFin (fun j : Fin m => f j.succ) =
          intSumFin (fun j : Fin m => if j.succ = ⟨0, Nat.zero_lt_succ m⟩ then 0 else f j.succ) := by
        apply intSumFin_congr
        intro j
        have hne : j.succ ≠ ⟨0, Nat.zero_lt_succ m⟩ := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.succ] at hv
        rw [if_neg hne]
      rw [hcongr]
      omega
    · let k : Fin m := ⟨a.1 - 1, by omega⟩
      have ha : a = k.succ := Fin.ext (by simp [k, Fin.succ]; omega)
      rw [ha]
      simp only [intSumFin]
      have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ k.succ := by
        intro h
        have hv := congrArg Fin.val h
        simp [Fin.succ] at hv
      rw [if_neg h0ne]
      have ihk := ih (fun j : Fin m => f j.succ) k
      have hcongr : intSumFin (fun j : Fin m => if j = k then 0 else f j.succ) =
          intSumFin (fun j : Fin m => if j.succ = k.succ then 0 else f j.succ) := by
        apply intSumFin_congr
        intro j
        by_cases hjk : j = k
        · subst hjk; rw [if_pos rfl, if_pos rfl]
        · have hne : j.succ ≠ k.succ := by
            intro h
            apply hjk
            exact Fin.ext (by have hv := congrArg Fin.val h; simp [Fin.succ] at hv; omega)
          rw [if_neg hjk, if_neg hne]
      rw [ihk, hcongr]
      omega

lemma intSumFin_support1 {n : Nat} (a : Fin n) (f : Fin n → Int)
    (hf : ∀ j, j ≠ a → f j = 0) : intSumFin f = f a := by
  rw [intSumFin_eq_single_add_erase f a]
  have hzero : intSumFin (fun j => if j = a then 0 else f j) = 0 := by
    apply intSumFin_zero
    intro j
    by_cases h : j = a
    · rw [if_pos h]
    · rw [if_neg h, hf j h]
  rw [hzero]; omega

lemma intSumFin_support2 {n : Nat} (a b : Fin n) (hab : a ≠ b) (f : Fin n → Int)
    (hf : ∀ j, j ≠ a → j ≠ b → f j = 0) : intSumFin f = f a + f b := by
  rw [intSumFin_eq_single_add_erase f a]
  have hrest : intSumFin (fun j => if j = a then 0 else f j) = f b := by
    rw [intSumFin_support1 b (fun j => if j = a then 0 else f j)]
    · rw [if_neg hab.symm]
    · intro j hjb
      by_cases hja : j = a
      · rw [if_pos hja]
      · rw [if_neg hja, hf j hja hjb]
  rw [hrest]

lemma intSumFin_support3 {n : Nat} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin n → Int) (hf : ∀ j, j ≠ a → j ≠ b → j ≠ c → f j = 0) :
    intSumFin f = f a + f b + f c := by
  rw [intSumFin_eq_single_add_erase f a]
  have hrest : intSumFin (fun j => if j = a then 0 else f j) = f b + f c := by
    rw [intSumFin_support2 b c hbc (fun j => if j = a then 0 else f j)]
    · rw [if_neg hab.symm, if_neg hac.symm]
    · intro j hjb hjc
      by_cases hja : j = a
      · rw [if_pos hja]
      · rw [if_neg hja, hf j hja hjb hjc]
  rw [hrest]; omega

lemma intSumFin_snoc {n : Nat} (f : Fin (n + 1) → Int) :
    intSumFin f = intSumFin (fun j : Fin n => f ⟨j.1, by omega⟩) + f ⟨n, Nat.lt_succ_self n⟩ := by
  induction n with
  | zero => simp [intSumFin]
  | succ m ih =>
    conv => lhs; unfold intSumFin; dsimp only
    conv => rhs; lhs; unfold intSumFin; dsimp only
    have h1 := ih (fun j : Fin (m + 1) => f j.succ)
    have hcongr : intSumFin (fun j : Fin m => f (Fin.succ ⟨j.1, by omega⟩)) =
        intSumFin (fun j : Fin m => f ⟨j.succ.1, by omega⟩) := by
      apply intSumFin_congr
      intro j; rfl
    have hlast : f (Fin.succ ⟨m, Nat.lt_succ_self m⟩) = f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
    rw [hcongr, hlast] at h1
    rw [h1, ← Int.add_assoc]

lemma intSumFin_rev {n : Nat} (f : Fin n → Int) :
    intSumFin f = intSumFin (fun i : Fin n => f ⟨n - 1 - i.1, by omega⟩) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [intSumFin_snoc f]
    have hcongr0 : intSumFin (fun i : Fin (m + 1) => f ⟨m + 1 - 1 - i.1, by omega⟩) =
        intSumFin (fun i : Fin (m + 1) => f ⟨m - i.1, by omega⟩) :=
      intSumFin_congr (fun i => congrArg f (Fin.ext (by dsimp only; omega)))
    rw [hcongr0]
    have hrhs : intSumFin (fun i : Fin (m + 1) => f ⟨m - i.1, by omega⟩) =
        f ⟨m, Nat.lt_succ_self m⟩ +
        intSumFin (fun j : Fin m => f ⟨m - (j.1 + 1), by omega⟩) := by
      simp [intSumFin, Fin.succ]
    rw [hrhs]
    have ihf := ih (fun j : Fin m => f ⟨j.1, by omega⟩)
    have hcongr : intSumFin (fun i : Fin m => f ⟨m - 1 - i.1, by omega⟩) =
        intSumFin (fun j : Fin m => f ⟨m - (j.1 + 1), by omega⟩) := by
      apply intSumFin_congr
      intro j
      have heq : (⟨m - 1 - j.1, by omega⟩ : Fin (m + 1)) = ⟨m - (j.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq]
    rw [ihf, hcongr]
    omega

/-! Section 2: Reachability and Part 1 -/

lemma adj_symm {n : Nat} (M : IntMatrix n) {u v : Fin n} (h : Adj M u v) : Adj M v u := by
  refine ⟨fun e => h.1 e.symm, ?_⟩
  rw [M.symm v u]
  exact h.2

lemma reachableIn_step {n : Nat} (M : IntMatrix n) {u v : Fin n} (h : Adj M u v) :
    ReachableIn M 1 u v :=
  Or.inr ⟨u, rfl, h⟩

lemma reachableIn_trans {n : Nat} (M : IntMatrix n) {k1 k2 : Nat} {u v w : Fin n}
    (h1 : ReachableIn M k1 u v) (h2 : ReachableIn M k2 v w) :
    ReachableIn M (k1 + k2) u w := by
  induction k2 generalizing w with
  | zero =>
    rw [Nat.add_zero]
    have hvw : v = w := h2
    subst hvw
    exact h1
  | succ m ih =>
    rcases h2 with h2 | ⟨x, hx, hadj⟩
    · exact Or.inl (ih h2)
    · exact Or.inr ⟨x, ih hx, hadj⟩

lemma reachableIn_symm {n : Nat} (M : IntMatrix n) {k : Nat} {u v : Fin n}
    (h : ReachableIn M k u v) : ReachableIn M k v u := by
  induction k generalizing v with
  | zero => exact h.symm
  | succ m ih =>
    rcases h with h | ⟨w, hw, hadj⟩
    · exact Or.inl (ih h)
    · have h1 : ReachableIn M 1 v w := reachableIn_step M (adj_symm M hadj)
      have h2 : ReachableIn M m w u := ih hw
      have hsum := reachableIn_trans M h1 h2
      rw [Nat.add_comm] at hsum
      exact hsum

lemma antinef_zero_propagate {n : Nat} (M : IntMatrix n) (Z : Cycle n)
    (hanti : IsAntinef M Z) {w i : Fin n} (hadj : Adj M w i) (hi : Z i = 0) :
    Z w = 0 := by
  have hdot : cycleDot M Z i ≤ 0 := hanti i
  dsimp [cycleDot] at hdot
  rw [intSumFin_eq_single_add_erase _ i] at hdot
  have hself : (Z i : Int) * M.entry i i = 0 := by rw [hi]; simp
  rw [hself, Int.zero_add] at hdot
  have hnonneg : ∀ j : Fin n, 0 ≤ (if j = i then (0 : Int) else (Z j : Int) * M.entry j i) := by
    intro j
    by_cases hj : j = i
    · rw [if_pos hj]; omega
    · rw [if_neg hj]
      exact Int.mul_nonneg (Int.natCast_nonneg (Z j)) (M.off_nonneg j i hj)
  have hall0 := intSumFin_zero_of_nonneg _ hnonneg hdot w
  rw [if_neg hadj.1] at hall0
  rcases Int.mul_eq_zero.mp hall0 with hzw | hme
  · omega
  · have hle := hadj.2
    omega

lemma reachableIn_zero_propagate {n : Nat} (M : IntMatrix n) (Z : Cycle n)
    (hanti : IsAntinef M Z) {k : Nat} :
    ∀ u v : Fin n, ReachableIn M k u v → Z v = 0 → Z u = 0 := by
  induction k with
  | zero =>
    intro u v huv hv
    have heq : u = v := huv
    subst heq
    exact hv
  | succ m ih =>
    intro u v huv hv
    rcases huv with huv | ⟨w, hw, hadj⟩
    · exact ih u v huv hv
    · exact ih u w hw (antinef_zero_propagate M Z hanti hadj hv)

lemma connected_antinef_pos {n : Nat} (M : IntMatrix n) (hconn : IsConnected M)
    (Z : Cycle n) (hpos : IsPosCycle Z) (hanti : IsAntinef M Z) :
    ∀ i : Fin n, 1 ≤ Z i := by
  intro i
  rcases hpos with ⟨i0, hi0⟩
  rcases hconn i0 i with ⟨k, hk⟩
  by_cases hzi : Z i = 0
  · have hzi0 := reachableIn_zero_propagate M Z hanti i0 i hk hzi
    omega
  · omega

lemma cycleDot_ones {n : Nat} (M : IntMatrix n) (i : Fin n) :
    cycleDot M (onesCycle n) i = M.entry i i + offDiagSum M i := by
  dsimp [cycleDot, offDiagSum, onesCycle]
  have hcongr : intSumFin (fun j : Fin n => (1 : Int) * M.entry j i) =
      intSumFin (fun j : Fin n => M.entry j i) := by
    apply intSumFin_congr
    intro j; simp
  rw [hcongr]
  exact intSumFin_eq_single_add_erase (fun j => M.entry j i) i

lemma part1_proof : Part1ArtinFundamentalCycleCriterion := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact @connected_antinef_pos
  · intro n M Z1 Z2 h1 h2 i
    have hle1 : Z1 i ≤ Z2 i := h1.2.2 Z2 h2.1 h2.2.1 i
    have hle2 : Z2 i ≤ Z1 i := h2.2.2 Z1 h1.1 h1.2.1 i
    omega
  · intro n hn M hconn
    constructor
    · intro hfund i
      have hdot := hfund.2.1 i
      rw [cycleDot_ones] at hdot
      omega
    · intro hoff
      refine ⟨⟨⟨0, by omega⟩, by simp [onesCycle]⟩, ?_, ?_⟩
      · intro i
        rw [cycleDot_ones]
        have hi := hoff i
        omega
      · intro W hposW hantiW i
        have hi := connected_antinef_pos M hconn W hposW hantiW i
        simpa [onesCycle] using hi
  · intro n hn M hconn hcrep
    have hiff : IsFundamentalCycle M (onesCycle n) ↔ ∀ i : Fin n, offDiagSum M i ≤ -M.entry i i := by
      refine ⟨fun hfund i => ?_, fun hoff => ?_⟩
      · have hdot := hfund.2.1 i
        rw [cycleDot_ones] at hdot
        omega
      · refine ⟨⟨⟨0, by omega⟩, by simp [onesCycle]⟩, ?_, ?_⟩
        · intro i
          rw [cycleDot_ones]
          have hi := hoff i
          omega
        · intro W hposW hantiW i
          have hi := connected_antinef_pos M hconn W hposW hantiW i
          simpa [onesCycle] using hi
    rw [hiff]
    constructor
    · intro h i
      have hi := h i
      have hd := hcrep.1 i
      omega
    · intro h i
      have hi := h i
      have hd := hcrep.1 i
      omega

/-! Section 3: Part 2 ADE Classification -/

lemma matA_reachable_add {n : Nat} :
    ∀ (d : Nat) (u v : Fin n), u.1 + d = v.1 → ReachableIn (matA n) d u v := by
  intro d
  induction d with
  | zero =>
    intro u v huv
    exact Fin.ext (by omega)
  | succ m ih =>
    intro u v huv
    let w : Fin n := ⟨u.1 + 1, by omega⟩
    have hadj : Adj (matA n) u w := by
      refine ⟨?_, ?_⟩
      · intro h
        have hv := congrArg Fin.val h
        simp [w] at hv
      · have hne : u ≠ w := by
          intro h; have hv := congrArg Fin.val h; simp [w] at hv
        have hcond : u.1 + 1 = w.1 ∨ w.1 + 1 = u.1 := Or.inl rfl
        dsimp [matA]
        rw [if_neg hne, if_pos hcond]
        omega
    have hwv : w.1 + m = v.1 := by simp [w]; omega
    have h1 : ReachableIn (matA n) 1 u w := reachableIn_step (matA n) hadj
    have h2 : ReachableIn (matA n) m w v := ih w v hwv
    have hsum := reachableIn_trans (matA n) h1 h2
    rw [Nat.add_comm] at hsum
    exact hsum

lemma matA_connected (n : Nat) : IsConnected (matA n) := by
  intro u v
  by_cases huv : u.1 ≤ v.1
  · exact ⟨v.1 - u.1, matA_reachable_add (v.1 - u.1) u v (by omega)⟩
  · exact ⟨u.1 - v.1, reachableIn_symm (matA n) (matA_reachable_add (u.1 - v.1) v u (by omega))⟩

lemma matA_crepant (n : Nat) : IsCrepant (matA n) := by
  constructor
  · intro i
    dsimp [matA]
    rw [if_pos rfl]
  · intro i j hij
    dsimp [matA]
    rw [if_neg hij]
    by_cases h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · rw [if_pos h]; right; rfl
    · rw [if_neg h]; left; rfl

lemma matA_offDiagSum (n : Nat) (hn : 1 ≤ n) (i : Fin n) :
    offDiagSum (matA n) i =
      if n = 1 then 0
      else if i.1 = 0 ∨ i.1 = n - 1 then 1
      else 2 := by
  dsimp [offDiagSum, matA]
  by_cases hn1 : n = 1
  · subst hn1
    rw [if_pos rfl]
    apply intSumFin_zero
    intro j
    have hji : j = i := Fin.ext (by omega)
    rw [if_pos hji]
  · rw [if_neg hn1]
    by_cases hi0 : i.1 = 0
    · rw [if_pos (Or.inl hi0)]
      let a : Fin n := ⟨1, by omega⟩
      have hsup := intSumFin_support1 a
        (fun j : Fin n => if j = i then (0 : Int) else if j = i then -2 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then 1 else 0)
        (by
          intro j hja
          by_cases hji : j = i
          · rw [if_pos hji]
          · rw [if_neg hji, if_neg hji]
            have hnot : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := by
              intro h
              apply hja
              exact Fin.ext (by simp [a]; omega)
            rw [if_neg hnot])
      rw [hsup]
      have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; omega
      have hcond : a.1 + 1 = i.1 ∨ i.1 + 1 = a.1 := Or.inr (by simp [a]; omega)
      rw [if_neg hai, if_neg hai, if_pos hcond]
    · by_cases hilast : i.1 = n - 1
      · rw [if_pos (Or.inr hilast)]
        let a : Fin n := ⟨n - 2, by omega⟩
        have hsup := intSumFin_support1 a
          (fun j : Fin n => if j = i then (0 : Int) else if j = i then -2 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then 1 else 0)
          (by
            intro j hja
            by_cases hji : j = i
            · rw [if_pos hji]
            · rw [if_neg hji, if_neg hji]
              have hnot : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := by
                intro h
                apply hja
                exact Fin.ext (by simp [a]; omega)
              rw [if_neg hnot])
        rw [hsup]
        have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; omega
        have hcond : a.1 + 1 = i.1 ∨ i.1 + 1 = a.1 := Or.inl (by simp [a]; omega)
        rw [if_neg hai, if_neg hai, if_pos hcond]
      · have hnot : ¬ (i.1 = 0 ∨ i.1 = n - 1) := by omega
        rw [if_neg hnot]
        let a : Fin n := ⟨i.1 - 1, by omega⟩
        let b : Fin n := ⟨i.1 + 1, by omega⟩
        have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; simp [a, b] at hv
        have hsup := intSumFin_support2 a b hab
          (fun j : Fin n => if j = i then (0 : Int) else if j = i then -2 else if j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 then 1 else 0)
          (by
            intro j hja hjb
            by_cases hji : j = i
            · rw [if_pos hji]
            · rw [if_neg hji, if_neg hji]
              have hno : ¬ (j.1 + 1 = i.1 ∨ i.1 + 1 = j.1) := by
                intro h
                rcases h with h1 | h2
                · apply hja; exact Fin.ext (by simp [a]; omega)
                · apply hjb; exact Fin.ext (by simp [b]; omega)
              rw [if_neg hno])
        rw [hsup]
        have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; omega
        have hbi : b ≠ i := by intro h; have hv := congrArg Fin.val h; simp [b] at hv
        have hca : a.1 + 1 = i.1 ∨ i.1 + 1 = a.1 := Or.inl (by simp [a]; omega)
        have hcb : b.1 + 1 = i.1 ∨ i.1 + 1 = b.1 := Or.inr (by simp [b])
        rw [if_neg hai, if_neg hai, if_pos hca, if_neg hbi, if_neg hbi, if_pos hcb]
        omega

lemma matA_selfInt (n : Nat) (hn : 1 ≤ n) :
    cycleSelfInt (matA n) (onesCycle n) = -2 := by
  dsimp [cycleSelfInt]
  have hcongr : intSumFin (fun i : Fin n => (onesCycle n i : Int) * cycleDot (matA n) (onesCycle n) i) =
      intSumFin (fun i : Fin n => -2 + offDiagSum (matA n) i) := by
    apply intSumFin_congr
    intro i
    rw [cycleDot_ones]
    have hdiag : (matA n).entry i i = -2 := by dsimp [matA]; rw [if_pos rfl]
    rw [hdiag]
    simp [onesCycle]
  rw [hcongr]
  by_cases hn1 : n = 1
  · subst hn1
    let a : Fin 1 := ⟨0, by omega⟩
    rw [intSumFin_support1 a _ (fun j hja => False.elim (hja (Fin.ext (by omega))))]
    rw [matA_offDiagSum 1 (by omega) a]
    simp
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨n - 1, by omega⟩
    have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; simp [a, b] at hv; omega
    have hsup := intSumFin_support2 a b hab (fun i : Fin n => -2 + offDiagSum (matA n) i)
      (by
        intro j hja hjb
        rw [matA_offDiagSum n hn j, if_neg hn1]
        have hj0 : j.1 ≠ 0 := fun h => hja (Fin.ext h)
        have hjlast : j.1 ≠ n - 1 := fun h => hjb (Fin.ext h)
        have hnot : ¬ (j.1 = 0 ∨ j.1 = n - 1) := by omega
        rw [if_neg hnot]
        omega)
    rw [hsup, matA_offDiagSum n hn a, matA_offDiagSum n hn b]
    rw [if_neg hn1, if_neg hn1]
    have ha0 : a.1 = 0 ∨ a.1 = n - 1 := Or.inl rfl
    have hb0 : b.1 = 0 ∨ b.1 = n - 1 := Or.inr rfl
    rw [if_pos ha0, if_pos hb0]
    omega

lemma matD_reach_spine {n : Nat} (hn : 4 ≤ n) :
    ∀ k : Nat, (hk : k < n - 1) → ReachableIn (matD n) k ⟨0, by omega⟩ ⟨k, by omega⟩ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    let u : Fin n := ⟨m, by omega⟩
    let v : Fin n := ⟨m + 1, by omega⟩
    have hadj : Adj (matD n) u v := by
      refine ⟨?_, ?_⟩
      · intro h; have hv := congrArg Fin.val h; simp [u, v] at hv
      · have hne : u ≠ v := by intro h; have hv := congrArg Fin.val h; simp [u, v] at hv
        have hcond : (u.1 + 1 = v.1 ∧ v.1 < n - 1) ∨ (v.1 + 1 = u.1 ∧ u.1 < n - 1) ∨
            (u.1 = n - 3 ∧ v.1 = n - 1) ∨ (v.1 = n - 3 ∧ u.1 = n - 1) :=
          Or.inl ⟨rfl, by simp [v]; omega⟩
        dsimp [matD]
        rw [if_neg hne, if_pos hcond]
        omega
    have hsum := reachableIn_trans (matD n) ih' (reachableIn_step (matD n) hadj)
    exact hsum

lemma matD_reach_from_zero {n : Nat} (hn : 4 ≤ n) (u : Fin n) :
    ∃ k : Nat, ReachableIn (matD n) k ⟨0, by omega⟩ u := by
  by_cases hu : u.1 < n - 1
  · refine ⟨u.1, ?_⟩
    have h := matD_reach_spine hn u.1 hu
    have heq : (⟨u.1, by omega⟩ : Fin n) = u := Fin.ext rfl
    rw [heq] at h
    exact h
  · have hulast : u.1 = n - 1 := by omega
    have hspine := matD_reach_spine hn (n - 3) (by omega)
    let w : Fin n := ⟨n - 3, by omega⟩
    have hadj : Adj (matD n) w u := by
      refine ⟨?_, ?_⟩
      · intro h; have hv := congrArg Fin.val h; simp [w] at hv; omega
      · have hne : w ≠ u := by intro h; have hv := congrArg Fin.val h; simp [w] at hv; omega
        have hcond : (w.1 + 1 = u.1 ∧ u.1 < n - 1) ∨ (u.1 + 1 = w.1 ∧ w.1 < n - 1) ∨
            (w.1 = n - 3 ∧ u.1 = n - 1) ∨ (u.1 = n - 3 ∧ w.1 = n - 1) :=
          Or.inr (Or.inr (Or.inl ⟨rfl, hulast⟩))
        dsimp [matD]
        rw [if_neg hne, if_pos hcond]
        omega
    exact ⟨(n - 3) + 1, reachableIn_trans (matD n) hspine (reachableIn_step (matD n) hadj)⟩

lemma matD_connected (n : Nat) (hn : 4 ≤ n) : IsConnected (matD n) := by
  intro u v
  rcases matD_reach_from_zero hn u with ⟨ku, hku⟩
  rcases matD_reach_from_zero hn v with ⟨kv, hkv⟩
  exact ⟨ku + kv, reachableIn_trans (matD n) (reachableIn_symm (matD n) hku) hkv⟩

lemma matD_crepant (n : Nat) : IsCrepant (matD n) := by
  constructor
  · intro i; dsimp [matD]; rw [if_pos rfl]
  · intro i j hij
    dsimp [matD]; rw [if_neg hij]
    by_cases h : (i.1 + 1 = j.1 ∧ j.1 < n - 1) ∨ (j.1 + 1 = i.1 ∧ i.1 < n - 1) ∨
        (i.1 = n - 3 ∧ j.1 = n - 1) ∨ (j.1 = n - 3 ∧ i.1 = n - 1)
    · rw [if_pos h]; right; rfl
    · rw [if_neg h]; left; rfl

lemma matD_entry_symm_val {n : Nat} (i j : Fin n) (hij : i ≠ j) :
    (matD n).entry j i =
      if (j.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = j.1 ∧ j.1 < n - 1) ∨
          (j.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ j.1 = n - 1) then 1 else 0 := by
  dsimp [matD]
  rw [if_neg hij.symm]

lemma matD_dot_formula {n : Nat} (hn : 4 ≤ n) (Z : Cycle n) (i : Fin n) :
    cycleDot (matD n) Z i =
      if i.1 = 0 then (Z ⟨1, by omega⟩ : Int) - 2 * (Z i : Int)
      else if i.1 = 1 then
        if n = 4 then (Z ⟨0, by omega⟩ : Int) + (Z ⟨2, by omega⟩ : Int) + (Z ⟨3, by omega⟩ : Int) - 2 * (Z i : Int)
        else (Z ⟨0, by omega⟩ : Int) + (Z ⟨2, by omega⟩ : Int) - 2 * (Z i : Int)
      else if _ : i.1 < n - 3 then
        (Z ⟨i.1 - 1, by omega⟩ : Int) + (Z ⟨i.1 + 1, by omega⟩ : Int) - 2 * (Z i : Int)
      else if i.1 = n - 3 then
        (Z ⟨n - 4, by omega⟩ : Int) + (Z ⟨n - 2, by omega⟩ : Int) + (Z ⟨n - 1, by omega⟩ : Int) - 2 * (Z i : Int)
      else if i.1 = n - 2 then
        (Z ⟨n - 3, by omega⟩ : Int) - 2 * (Z i : Int)
      else
        (Z ⟨n - 3, by omega⟩ : Int) - 2 * (Z i : Int) := by
  dsimp [cycleDot]
  rw [intSumFin_eq_single_add_erase _ i]
  have hdiag : (matD n).entry i i = -2 := by dsimp [matD]; rw [if_pos rfl]
  rw [hdiag]
  by_cases hi0 : i.1 = 0
  · rw [if_pos hi0]
    let a : Fin n := ⟨1, by omega⟩
    have hsup := intSumFin_support1 a
      (fun j : Fin n => if j = i then (0 : Int) else (Z j : Int) * (matD n).entry j i)
      (by
        intro j hja
        by_cases hji : j = i
        · rw [if_pos hji]
        · rw [if_neg hji, matD_entry_symm_val i j (fun e => hji e.symm)]
          have hno : ¬ ((j.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = j.1 ∧ j.1 < n - 1) ∨
              (j.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ j.1 = n - 1)) := by
            intro h
            rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · omega
            · apply hja; exact Fin.ext (by simp [a]; omega)
            · omega
            · omega
          rw [if_neg hno]; simp)
    rw [hsup]
    have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; omega
    rw [if_neg hai, matD_entry_symm_val i a (fun e => hai e.symm)]
    have hcond : (a.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = a.1 ∧ a.1 < n - 1) ∨
        (a.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ a.1 = n - 1) :=
      Or.inr (Or.inl ⟨by simp [a]; omega, by simp [a]; omega⟩)
    rw [if_pos hcond]
    dsimp only [a]
    omega
  · rw [if_neg hi0]
    by_cases hi1 : i.1 = 1
    · rw [if_pos hi1]
      by_cases hn4 : n = 4
      · subst hn4
        rw [if_pos rfl]
        let a : Fin 4 := ⟨0, by omega⟩
        let b : Fin 4 := ⟨2, by omega⟩
        let c : Fin 4 := ⟨3, by omega⟩
        have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; simp [a, b] at hv
        have hac : a ≠ c := by intro h; have hv := congrArg Fin.val h; simp [a, c] at hv
        have hbc : b ≠ c := by intro h; have hv := congrArg Fin.val h; simp [b, c] at hv
        have hsup := intSumFin_support3 a b c hab hac hbc
          (fun j : Fin 4 => if j = i then (0 : Int) else (Z j : Int) * (matD 4).entry j i)
          (by
            intro j hja hjb hjc
            have hji : j = i := Fin.ext (by
              have ha' : j.1 ≠ 0 := fun e => hja (Fin.ext e)
              have hb' : j.1 ≠ 2 := fun e => hjb (Fin.ext e)
              have hc' : j.1 ≠ 3 := fun e => hjc (Fin.ext e)
              omega)
            rw [if_pos hji])
        rw [hsup]
        have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; omega
        have hbi : b ≠ i := by intro h; have hv := congrArg Fin.val h; simp [b] at hv; omega
        have hci : c ≠ i := by intro h; have hv := congrArg Fin.val h; simp [c] at hv; omega
        rw [if_neg hai, if_neg hbi, if_neg hci]
        rw [matD_entry_symm_val i a (fun e => hai e.symm), matD_entry_symm_val i b (fun e => hbi e.symm), matD_entry_symm_val i c (fun e => hci e.symm)]
        have hca : (a.1 + 1 = i.1 ∧ i.1 < 4 - 1) ∨ (i.1 + 1 = a.1 ∧ a.1 < 4 - 1) ∨
            (a.1 = 4 - 3 ∧ i.1 = 4 - 1) ∨ (i.1 = 4 - 3 ∧ a.1 = 4 - 1) := Or.inl ⟨by simp [a]; omega, by omega⟩
        have hcb : (b.1 + 1 = i.1 ∧ i.1 < 4 - 1) ∨ (i.1 + 1 = b.1 ∧ b.1 < 4 - 1) ∨
            (b.1 = 4 - 3 ∧ i.1 = 4 - 1) ∨ (i.1 = 4 - 3 ∧ b.1 = 4 - 1) := Or.inr (Or.inl ⟨by simp [b]; omega, by simp [b]⟩)
        have hcc : (c.1 + 1 = i.1 ∧ i.1 < 4 - 1) ∨ (i.1 + 1 = c.1 ∧ c.1 < 4 - 1) ∨
            (c.1 = 4 - 3 ∧ i.1 = 4 - 1) ∨ (i.1 = 4 - 3 ∧ c.1 = 4 - 1) := Or.inr (Or.inr (Or.inr ⟨by omega, by simp [c]⟩))
        rw [if_pos hca, if_pos hcb, if_pos hcc]
        dsimp only [a, b, c]
        omega
      · rw [if_neg hn4]
        let a : Fin n := ⟨0, by omega⟩
        let b : Fin n := ⟨2, by omega⟩
        have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; simp [a, b] at hv
        have hsup := intSumFin_support2 a b hab
          (fun j : Fin n => if j = i then (0 : Int) else (Z j : Int) * (matD n).entry j i)
          (by
            intro j hja hjb
            by_cases hji : j = i
            · rw [if_pos hji]
            · rw [if_neg hji, matD_entry_symm_val i j (fun e => hji e.symm)]
              have hno : ¬ ((j.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = j.1 ∧ j.1 < n - 1) ∨
                  (j.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ j.1 = n - 1)) := by
                intro h
                rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                · apply hja; exact Fin.ext (by simp [a]; omega)
                · apply hjb; exact Fin.ext (by simp [b]; omega)
                · omega
                · omega
              rw [if_neg hno]; simp)
        rw [hsup]
        have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; omega
        have hbi : b ≠ i := by intro h; have hv := congrArg Fin.val h; simp [b] at hv; omega
        rw [if_neg hai, if_neg hbi, matD_entry_symm_val i a (fun e => hai e.symm), matD_entry_symm_val i b (fun e => hbi e.symm)]
        have hca : (a.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = a.1 ∧ a.1 < n - 1) ∨
            (a.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ a.1 = n - 1) := Or.inl ⟨by simp [a]; omega, by omega⟩
        have hcb : (b.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = b.1 ∧ b.1 < n - 1) ∨
            (b.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ b.1 = n - 1) := Or.inr (Or.inl ⟨by simp [b]; omega, by simp [b]; omega⟩)
        rw [if_pos hca, if_pos hcb]
        dsimp only [a, b]
        omega
    · rw [if_neg hi1]
      by_cases hilt : i.1 < n - 3
      · rw [dif_pos hilt]
        let a : Fin n := ⟨i.1 - 1, by omega⟩
        let b : Fin n := ⟨i.1 + 1, by omega⟩
        have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; simp [a, b] at hv
        have hsup := intSumFin_support2 a b hab
          (fun j : Fin n => if j = i then (0 : Int) else (Z j : Int) * (matD n).entry j i)
          (by
            intro j hja hjb
            by_cases hji : j = i
            · rw [if_pos hji]
            · rw [if_neg hji, matD_entry_symm_val i j (fun e => hji e.symm)]
              have hno : ¬ ((j.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = j.1 ∧ j.1 < n - 1) ∨
                  (j.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ j.1 = n - 1)) := by
                intro h
                rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                · apply hja; exact Fin.ext (by simp [a]; omega)
                · apply hjb; exact Fin.ext (by simp [b]; omega)
                · omega
                · omega
              rw [if_neg hno]; simp)
        rw [hsup]
        have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; omega
        have hbi : b ≠ i := by intro h; have hv := congrArg Fin.val h; simp [b] at hv
        rw [if_neg hai, if_neg hbi, matD_entry_symm_val i a (fun e => hai e.symm), matD_entry_symm_val i b (fun e => hbi e.symm)]
        have hca : (a.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = a.1 ∧ a.1 < n - 1) ∨
            (a.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ a.1 = n - 1) := Or.inl ⟨by simp [a]; omega, by omega⟩
        have hcb : (b.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = b.1 ∧ b.1 < n - 1) ∨
            (b.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ b.1 = n - 1) := Or.inr (Or.inl ⟨by simp [b], by simp [b]; omega⟩)
        rw [if_pos hca, if_pos hcb]
        dsimp only [a, b]
        omega
      · rw [dif_neg hilt]
        by_cases hi3 : i.1 = n - 3
        · rw [if_pos hi3]
          let a : Fin n := ⟨n - 4, by omega⟩
          let b : Fin n := ⟨n - 2, by omega⟩
          let c : Fin n := ⟨n - 1, by omega⟩
          have hab : a ≠ b := by intro h; have hv := congrArg Fin.val h; simp [a, b] at hv; omega
          have hac : a ≠ c := by intro h; have hv := congrArg Fin.val h; simp [a, c] at hv; omega
          have hbc : b ≠ c := by intro h; have hv := congrArg Fin.val h; simp [b, c] at hv; omega
          have hsup := intSumFin_support3 a b c hab hac hbc
            (fun j : Fin n => if j = i then (0 : Int) else (Z j : Int) * (matD n).entry j i)
            (by
              intro j hja hjb hjc
              by_cases hji : j = i
              · rw [if_pos hji]
              · rw [if_neg hji, matD_entry_symm_val i j (fun e => hji e.symm)]
                have hno : ¬ ((j.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = j.1 ∧ j.1 < n - 1) ∨
                    (j.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ j.1 = n - 1)) := by
                  intro h
                  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                  · apply hja; exact Fin.ext (by simp [a]; omega)
                  · apply hjb; exact Fin.ext (by simp [b]; omega)
                  · omega
                  · apply hjc; exact Fin.ext (by simp [c]; omega)
                rw [if_neg hno]; simp)
          rw [hsup]
          have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; omega
          have hbi : b ≠ i := by intro h; have hv := congrArg Fin.val h; simp [b] at hv; omega
          have hci : c ≠ i := by intro h; have hv := congrArg Fin.val h; simp [c] at hv; omega
          rw [if_neg hai, if_neg hbi, if_neg hci, matD_entry_symm_val i a (fun e => hai e.symm),
              matD_entry_symm_val i b (fun e => hbi e.symm), matD_entry_symm_val i c (fun e => hci e.symm)]
          have hca : (a.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = a.1 ∧ a.1 < n - 1) ∨
              (a.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ a.1 = n - 1) := Or.inl ⟨by simp [a]; omega, by omega⟩
          have hcb : (b.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = b.1 ∧ b.1 < n - 1) ∨
              (b.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ b.1 = n - 1) := Or.inr (Or.inl ⟨by simp [b]; omega, by simp [b]; omega⟩)
          have hcc : (c.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = c.1 ∧ c.1 < n - 1) ∨
              (c.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ c.1 = n - 1) := Or.inr (Or.inr (Or.inr ⟨hi3, rfl⟩))
          rw [if_pos hca, if_pos hcb, if_pos hcc]
          dsimp only [a, b, c]
          omega
        · rw [if_neg hi3]
          by_cases hi2 : i.1 = n - 2
          · rw [if_pos hi2]
            let a : Fin n := ⟨n - 3, by omega⟩
            have hsup := intSumFin_support1 a
              (fun j : Fin n => if j = i then (0 : Int) else (Z j : Int) * (matD n).entry j i)
              (by
                intro j hja
                by_cases hji : j = i
                · rw [if_pos hji]
                · rw [if_neg hji, matD_entry_symm_val i j (fun e => hji e.symm)]
                  have hno : ¬ ((j.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = j.1 ∧ j.1 < n - 1) ∨
                      (j.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ j.1 = n - 1)) := by
                    intro h
                    rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                    · apply hja; exact Fin.ext (by simp [a]; omega)
                    · omega
                    · omega
                    · omega
                  rw [if_neg hno]; simp)
            rw [hsup]
            have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; omega
            rw [if_neg hai, matD_entry_symm_val i a (fun e => hai e.symm)]
            have hca : (a.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = a.1 ∧ a.1 < n - 1) ∨
                (a.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ a.1 = n - 1) := Or.inl ⟨by simp [a]; omega, by omega⟩
            rw [if_pos hca]
            dsimp only [a]
            omega
          · rw [if_neg hi2]
            have hi1' : i.1 = n - 1 := by omega
            let a : Fin n := ⟨n - 3, by omega⟩
            have hsup := intSumFin_support1 a
              (fun j : Fin n => if j = i then (0 : Int) else (Z j : Int) * (matD n).entry j i)
              (by
                intro j hja
                by_cases hji : j = i
                · rw [if_pos hji]
                · rw [if_neg hji, matD_entry_symm_val i j (fun e => hji e.symm)]
                  have hno : ¬ ((j.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = j.1 ∧ j.1 < n - 1) ∨
                      (j.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ j.1 = n - 1)) := by
                    intro h
                    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                    · omega
                    · omega
                    · apply hja; exact Fin.ext (by simp [a]; omega)
                    · omega
                  rw [if_neg hno]; simp)
            rw [hsup]
            have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; omega
            rw [if_neg hai, matD_entry_symm_val i a (fun e => hai e.symm)]
            have hca : (a.1 + 1 = i.1 ∧ i.1 < n - 1) ∨ (i.1 + 1 = a.1 ∧ a.1 < n - 1) ∨
                (a.1 = n - 3 ∧ i.1 = n - 1) ∨ (i.1 = n - 3 ∧ a.1 = n - 1) := Or.inr (Or.inr (Or.inl ⟨rfl, hi1'⟩))
            rw [if_pos hca]
            dsimp only [a]
            omega

lemma matD_zFund_dot (n : Nat) (hn : 4 ≤ n) (i : Fin n) :
    cycleDot (matD n) (zFundD n) i = if i.1 = 1 then -1 else 0 := by
  rw [matD_dot_formula hn (zFundD n) i]
  dsimp [zFundD]
  by_cases hi0 : i.1 = 0
  · rw [if_pos hi0, if_neg (by omega : i.1 ≠ 1)]
    have h1 : ¬ ((1 : Nat) = 0 ∨ (1 : Nat) = n - 2 ∨ (1 : Nat) = n - 1) := by omega
    have hi : i.1 = 0 ∨ i.1 = n - 2 ∨ i.1 = n - 1 := Or.inl hi0
    rw [if_neg h1, if_pos hi]
    omega
  · rw [if_neg hi0]
    by_cases hi1 : i.1 = 1
    · rw [if_pos hi1, if_pos hi1]
      have hi : ¬ (i.1 = 0 ∨ i.1 = n - 2 ∨ i.1 = n - 1) := by omega
      rw [if_neg hi]
      by_cases hn4 : n = 4
      · subst hn4
        rw [if_pos rfl]
        have h2 : (2 : Nat) = 0 ∨ (2 : Nat) = 4 - 2 ∨ (2 : Nat) = 4 - 1 := Or.inr (Or.inl rfl)
        have h3 : (3 : Nat) = 0 ∨ (3 : Nat) = 4 - 2 ∨ (3 : Nat) = 4 - 1 := Or.inr (Or.inr rfl)
        rw [if_pos h2, if_pos h3]
        omega
      · rw [if_neg hn4]
        have h2 : ¬ ((2 : Nat) = 0 ∨ (2 : Nat) = n - 2 ∨ (2 : Nat) = n - 1) := by omega
        rw [if_neg h2]
        omega
    · rw [if_neg hi1, if_neg hi1]
      by_cases hilt : i.1 < n - 3
      · rw [dif_pos hilt]
        have hi : ¬ (i.1 = 0 ∨ i.1 = n - 2 ∨ i.1 = n - 1) := by omega
        have hm1 : ¬ (i.1 - 1 = 0 ∨ i.1 - 1 = n - 2 ∨ i.1 - 1 = n - 1) := by omega
        have hp1 : ¬ (i.1 + 1 = 0 ∨ i.1 + 1 = n - 2 ∨ i.1 + 1 = n - 1) := by omega
        rw [if_neg hi, if_neg hm1, if_neg hp1]
        omega
      · rw [dif_neg hilt]
        by_cases hi3 : i.1 = n - 3
        · rw [if_pos hi3]
          have hi : ¬ (i.1 = 0 ∨ i.1 = n - 2 ∨ i.1 = n - 1) := by omega
          have hm4 : ¬ (n - 4 = 0 ∨ n - 4 = n - 2 ∨ n - 4 = n - 1) := by omega
          have hm2 : n - 2 = 0 ∨ n - 2 = n - 2 ∨ n - 2 = n - 1 := Or.inr (Or.inl rfl)
          have hm1 : n - 1 = 0 ∨ n - 1 = n - 2 ∨ n - 1 = n - 1 := Or.inr (Or.inr rfl)
          rw [if_neg hi, if_neg hm4, if_pos hm2, if_pos hm1]
          omega
        · rw [if_neg hi3]
          by_cases hi2 : i.1 = n - 2
          · rw [if_pos hi2]
            have hi : i.1 = 0 ∨ i.1 = n - 2 ∨ i.1 = n - 1 := Or.inr (Or.inl hi2)
            have hm3 : ¬ (n - 3 = 0 ∨ n - 3 = n - 2 ∨ n - 3 = n - 1) := by omega
            rw [if_pos hi, if_neg hm3]
            omega
          · rw [if_neg hi2]
            have hi : i.1 = 0 ∨ i.1 = n - 2 ∨ i.1 = n - 1 := Or.inr (Or.inr (by omega))
            have hm3 : ¬ (n - 3 = 0 ∨ n - 3 = n - 2 ∨ n - 3 = n - 1) := by omega
            rw [if_pos hi, if_neg hm3]
            omega

lemma matD_zFund_fundamental (n : Nat) (hn : 4 ≤ n) :
    IsFundamentalCycle (matD n) (zFundD n) := by
  refine ⟨⟨⟨0, by omega⟩, by simp [zFundD]⟩, ?_, ?_⟩
  · intro i
    rw [matD_zFund_dot n hn i]
    split <;> omega
  · intro W hposW hantiW i
    have hall1 := connected_antinef_pos (matD n) (matD_connected n hn) W hposW hantiW
    have hge2 : ∀ k : Nat, k ≤ n - 4 → 2 ≤ W ⟨n - 3 - k, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        let v : Fin n := ⟨n - 3 - 0, by omega⟩
        have hdot := hantiW v
        rw [matD_dot_formula hn W v] at hdot
        by_cases hn4 : n = 4
        · subst hn4
          have hv0 : v.1 ≠ 0 := by simp [v]
          have hv1 : v.1 = 1 := by simp [v]
          rw [if_neg hv0, if_pos hv1, if_pos rfl] at hdot
          have h0 := hall1 ⟨0, by omega⟩
          have h2 := hall1 ⟨2, by omega⟩
          have h3 := hall1 ⟨3, by omega⟩
          have hv : 2 ≤ W v := by omega
          exact hv
        · have hv0 : v.1 ≠ 0 := by simp [v]; omega
          have hv1 : v.1 ≠ 1 := by simp [v]; omega
          have hvlt : ¬ (v.1 < n - 3) := by simp [v]
          have hv3 : v.1 = n - 3 := by simp [v]
          rw [if_neg hv0, if_neg hv1, dif_neg hvlt, if_pos hv3] at hdot
          have hm4 := hall1 ⟨n - 4, by omega⟩
          have hm2 := hall1 ⟨n - 2, by omega⟩
          have hm1 := hall1 ⟨n - 1, by omega⟩
          have hv : 2 ≤ W v := by omega
          exact hv
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        let v : Fin n := ⟨n - 3 - (m + 1), by omega⟩
        have hdot := hantiW v
        rw [matD_dot_formula hn W v] at hdot
        have hv0 : v.1 ≠ 0 := by simp [v]; omega
        rw [if_neg hv0] at hdot
        by_cases hv1 : v.1 = 1
        · rw [if_pos hv1] at hdot
          have hn4 : n ≠ 4 := by omega
          rw [if_neg hn4] at hdot
          have h0 := hall1 ⟨0, by omega⟩
          have heq2 : (⟨2, by omega⟩ : Fin n) = ⟨n - 3 - m, by omega⟩ :=
            Fin.ext (by dsimp only; simp [v] at hv1; omega)
          rw [heq2] at hdot
          have hv : 2 ≤ W v := by omega
          exact hv
        · rw [if_neg hv1] at hdot
          have hvlt : v.1 < n - 3 := by simp [v]; omega
          rw [dif_pos hvlt] at hdot
          have hm1 := hall1 ⟨v.1 - 1, by omega⟩
          have heqp1 : (⟨v.1 + 1, by omega⟩ : Fin n) = ⟨n - 3 - m, by omega⟩ :=
            Fin.ext (by dsimp only; simp [v]; omega)
          rw [heqp1] at hdot
          have hv : 2 ≤ W v := by omega
          exact hv
    dsimp [zFundD]
    by_cases hi : i.1 = 0 ∨ i.1 = n - 2 ∨ i.1 = n - 1
    · rw [if_pos hi]; exact hall1 i
    · rw [if_neg hi]
      have hilt := i.isLt
      have h2 := hge2 (n - 3 - i.1) (by omega)
      have heq : (⟨n - 3 - (n - 3 - i.1), by omega⟩ : Fin n) = i :=
        Fin.ext (by dsimp only; omega)
      rw [heq] at h2
      exact h2

lemma matD_selfInt (n : Nat) (hn : 4 ≤ n) :
    cycleSelfInt (matD n) (zFundD n) = -2 := by
  dsimp [cycleSelfInt]
  let a : Fin n := ⟨1, by omega⟩
  have hsup := intSumFin_support1 a
    (fun i : Fin n => (zFundD n i : Int) * cycleDot (matD n) (zFundD n) i)
    (by
      intro j hja
      rw [matD_zFund_dot n hn j]
      have hj1 : j.1 ≠ 1 := fun h => hja (Fin.ext h)
      rw [if_neg hj1]
      simp)
  rw [hsup, matD_zFund_dot n hn a]
  have ha1 : a.1 = 1 := rfl
  rw [if_pos ha1]
  have hza : zFundD n a = 2 := by
    dsimp [zFundD]
    have hno : ¬ (a.1 = 0 ∨ a.1 = n - 2 ∨ a.1 = n - 1) := by simp [a]; omega
    rw [if_neg hno]
  rw [hza]
  omega

lemma matD_ones_not_fund (n : Nat) (hn : 4 ≤ n) :
    ¬ IsFundamentalCycle (matD n) (onesCycle n) := by
  intro h
  have hdot := h.2.1 ⟨n - 3, by omega⟩
  rw [matD_dot_formula hn (onesCycle n) ⟨n - 3, by omega⟩] at hdot
  by_cases hn4 : n = 4
  · subst hn4
    simp [onesCycle] at hdot
  · have hv0 : (n - 3 : Nat) ≠ 0 := by omega
    have hv1 : (n - 3 : Nat) ≠ 1 := by omega
    have hvlt : ¬ (n - 3 < n - 3) := by omega
    rw [if_neg hv0, if_neg hv1, dif_neg hvlt, if_pos rfl] at hdot
    simp [onesCycle] at hdot

lemma cycleDot_fin6_eval (M : IntMatrix 6) (W : Cycle 6) (i : Fin 6)
    (e0 e1 e2 e3 e4 e5 : Int)
    (h : M.entry 0 i = e0 ∧ M.entry 1 i = e1 ∧ M.entry 2 i = e2 ∧
         M.entry 3 i = e3 ∧ M.entry 4 i = e4 ∧ M.entry 5 i = e5) :
    cycleDot M W i =
      (W 0 : Int) * e0 + (W 1 : Int) * e1 + (W 2 : Int) * e2 +
      (W 3 : Int) * e3 + (W 4 : Int) * e4 + (W 5 : Int) * e5 := by
  simp only [cycleDot, intSumFin]
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  have f0 : (⟨0, Nat.zero_lt_succ 5⟩ : Fin 6) = 0 := rfl
  have f1 : ((⟨0, Nat.zero_lt_succ 4⟩ : Fin 5).succ : Fin 6) = 1 := rfl
  have f2 : (((⟨0, Nat.zero_lt_succ 3⟩ : Fin 4).succ).succ : Fin 6) = 2 := rfl
  have f3 : ((((⟨0, Nat.zero_lt_succ 2⟩ : Fin 3).succ).succ).succ : Fin 6) = 3 := rfl
  have f4 : (((((⟨0, Nat.zero_lt_succ 1⟩ : Fin 2).succ).succ).succ).succ : Fin 6) = 4 := rfl
  have f5 : ((((((⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ).succ).succ).succ).succ : Fin 6) = 5 := rfl
  rw [f0, f1, f2, f3, f4, f5, h0, h1, h2, h3, h4, h5]
  omega

lemma cycleDot_fin7_eval (M : IntMatrix 7) (W : Cycle 7) (i : Fin 7)
    (e0 e1 e2 e3 e4 e5 e6 : Int)
    (h : M.entry 0 i = e0 ∧ M.entry 1 i = e1 ∧ M.entry 2 i = e2 ∧
         M.entry 3 i = e3 ∧ M.entry 4 i = e4 ∧ M.entry 5 i = e5 ∧ M.entry 6 i = e6) :
    cycleDot M W i =
      (W 0 : Int) * e0 + (W 1 : Int) * e1 + (W 2 : Int) * e2 +
      (W 3 : Int) * e3 + (W 4 : Int) * e4 + (W 5 : Int) * e5 + (W 6 : Int) * e6 := by
  simp only [cycleDot, intSumFin]
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6⟩
  have f0 : (⟨0, Nat.zero_lt_succ 6⟩ : Fin 7) = 0 := rfl
  have f1 : ((⟨0, Nat.zero_lt_succ 5⟩ : Fin 6).succ : Fin 7) = 1 := rfl
  have f2 : (((⟨0, Nat.zero_lt_succ 4⟩ : Fin 5).succ).succ : Fin 7) = 2 := rfl
  have f3 : ((((⟨0, Nat.zero_lt_succ 3⟩ : Fin 4).succ).succ).succ : Fin 7) = 3 := rfl
  have f4 : (((((⟨0, Nat.zero_lt_succ 2⟩ : Fin 3).succ).succ).succ).succ : Fin 7) = 4 := rfl
  have f5 : ((((((⟨0, Nat.zero_lt_succ 1⟩ : Fin 2).succ).succ).succ).succ).succ : Fin 7) = 5 := rfl
  have f6 : (((((((⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ).succ).succ).succ).succ).succ : Fin 7) = 6 := rfl
  rw [f0, f1, f2, f3, f4, f5, f6, h0, h1, h2, h3, h4, h5, h6]
  omega

lemma cycleDot_fin8_eval (M : IntMatrix 8) (W : Cycle 8) (i : Fin 8)
    (e0 e1 e2 e3 e4 e5 e6 e7 : Int)
    (h : M.entry 0 i = e0 ∧ M.entry 1 i = e1 ∧ M.entry 2 i = e2 ∧ M.entry 3 i = e3 ∧
         M.entry 4 i = e4 ∧ M.entry 5 i = e5 ∧ M.entry 6 i = e6 ∧ M.entry 7 i = e7) :
    cycleDot M W i =
      (W 0 : Int) * e0 + (W 1 : Int) * e1 + (W 2 : Int) * e2 + (W 3 : Int) * e3 +
      (W 4 : Int) * e4 + (W 5 : Int) * e5 + (W 6 : Int) * e6 + (W 7 : Int) * e7 := by
  simp only [cycleDot, intSumFin]
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have f0 : (⟨0, Nat.zero_lt_succ 7⟩ : Fin 8) = 0 := rfl
  have f1 : ((⟨0, Nat.zero_lt_succ 6⟩ : Fin 7).succ : Fin 8) = 1 := rfl
  have f2 : (((⟨0, Nat.zero_lt_succ 5⟩ : Fin 6).succ).succ : Fin 8) = 2 := rfl
  have f3 : ((((⟨0, Nat.zero_lt_succ 4⟩ : Fin 5).succ).succ).succ : Fin 8) = 3 := rfl
  have f4 : (((((⟨0, Nat.zero_lt_succ 3⟩ : Fin 4).succ).succ).succ).succ : Fin 8) = 4 := rfl
  have f5 : ((((((⟨0, Nat.zero_lt_succ 2⟩ : Fin 3).succ).succ).succ).succ).succ : Fin 8) = 5 := rfl
  have f6 : (((((((⟨0, Nat.zero_lt_succ 1⟩ : Fin 2).succ).succ).succ).succ).succ).succ : Fin 8) = 6 := rfl
  have f7 : ((((((((⟨0, Nat.zero_lt_succ 0⟩ : Fin 1).succ).succ).succ).succ).succ).succ).succ : Fin 8) = 7 := rfl
  rw [f0, f1, f2, f3, f4, f5, f6, f7, h0, h1, h2, h3, h4, h5, h6, h7]
  omega

lemma matE6_connected : IsConnected matE6 := by
  have hreach : ∀ u : Fin 6, ReachableIn matE6 3 ⟨2, by omega⟩ u := by
    intro u
    have h21 : ReachableIn matE6 1 ⟨2, by omega⟩ ⟨1, by omega⟩ := reachableIn_step matE6 (by dsimp [Adj]; decide)
    have h10 : ReachableIn matE6 1 ⟨1, by omega⟩ ⟨0, by omega⟩ := reachableIn_step matE6 (by dsimp [Adj]; decide)
    have h23 : ReachableIn matE6 1 ⟨2, by omega⟩ ⟨3, by omega⟩ := reachableIn_step matE6 (by dsimp [Adj]; decide)
    have h34 : ReachableIn matE6 1 ⟨3, by omega⟩ ⟨4, by omega⟩ := reachableIn_step matE6 (by dsimp [Adj]; decide)
    have h25 : ReachableIn matE6 1 ⟨2, by omega⟩ ⟨5, by omega⟩ := reachableIn_step matE6 (by dsimp [Adj]; decide)
    rcases u with ⟨uval, hu⟩
    match uval with
    | 0 => exact Or.inl (reachableIn_trans matE6 h21 h10)
    | 1 => exact Or.inl (Or.inl h21)
    | 2 => exact Or.inl (Or.inl (Or.inl rfl))
    | 3 => exact Or.inl (Or.inl h23)
    | 4 => exact Or.inl (reachableIn_trans matE6 h23 h34)
    | 5 => exact Or.inl (Or.inl h25)
  intro u v
  exact ⟨3 + 3, reachableIn_trans matE6 (reachableIn_symm matE6 (hreach u)) (hreach v)⟩

lemma matE6_fundamental : IsFundamentalCycle matE6 zFundE6 := by
  refine ⟨by dsimp [IsPosCycle]; decide, by dsimp [IsAntinef]; decide, ?_⟩
  intro W hposW hantiW i
  have hall1 := connected_antinef_pos matE6 matE6_connected W hposW hantiW
  have h0 := hall1 0
  have h1 := hall1 1
  have h2 := hall1 2
  have h3 := hall1 3
  have h4 := hall1 4
  have h5 := hall1 5
  have d1 := hantiW 1
  have d2 := hantiW 2
  have d3 := hantiW 3
  have d5 := hantiW 5
  rw [cycleDot_fin6_eval matE6 W 1 1 (-2) 1 0 0 0 (by decide)] at d1
  rw [cycleDot_fin6_eval matE6 W 2 0 1 (-2) 1 0 1 (by decide)] at d2
  rw [cycleDot_fin6_eval matE6 W 3 0 0 1 (-2) 1 0 (by decide)] at d3
  rw [cycleDot_fin6_eval matE6 W 5 0 0 1 0 0 (-2) (by decide)] at d5
  have w2_2 : 2 ≤ W 2 := by omega
  have w1_2 : 2 ≤ W 1 := by omega
  have w3_2 : 2 ≤ W 3 := by omega
  have w2_3 : 3 ≤ W 2 := by omega
  have w5_2 : 2 ≤ W 5 := by omega
  rcases i with ⟨ival, hi⟩
  match ival with
  | 0 => exact h0
  | 1 => exact w1_2
  | 2 => exact w2_3
  | 3 => exact w3_2
  | 4 => exact h4
  | 5 => exact w5_2

lemma matE7_connected : IsConnected matE7 := by
  have hreach : ∀ u : Fin 7, ReachableIn matE7 3 ⟨3, by omega⟩ u := by
    intro u
    have h32 : ReachableIn matE7 1 ⟨3, by omega⟩ ⟨2, by omega⟩ := reachableIn_step matE7 (by dsimp [Adj]; decide)
    have h21 : ReachableIn matE7 1 ⟨2, by omega⟩ ⟨1, by omega⟩ := reachableIn_step matE7 (by dsimp [Adj]; decide)
    have h10 : ReachableIn matE7 1 ⟨1, by omega⟩ ⟨0, by omega⟩ := reachableIn_step matE7 (by dsimp [Adj]; decide)
    have h34 : ReachableIn matE7 1 ⟨3, by omega⟩ ⟨4, by omega⟩ := reachableIn_step matE7 (by dsimp [Adj]; decide)
    have h45 : ReachableIn matE7 1 ⟨4, by omega⟩ ⟨5, by omega⟩ := reachableIn_step matE7 (by dsimp [Adj]; decide)
    have h36 : ReachableIn matE7 1 ⟨3, by omega⟩ ⟨6, by omega⟩ := reachableIn_step matE7 (by dsimp [Adj]; decide)
    rcases u with ⟨uval, hu⟩
    match uval with
    | 0 => exact reachableIn_trans matE7 (reachableIn_trans matE7 h32 h21) h10
    | 1 => exact Or.inl (reachableIn_trans matE7 h32 h21)
    | 2 => exact Or.inl (Or.inl h32)
    | 3 => exact Or.inl (Or.inl (Or.inl rfl))
    | 4 => exact Or.inl (Or.inl h34)
    | 5 => exact Or.inl (reachableIn_trans matE7 h34 h45)
    | 6 => exact Or.inl (Or.inl h36)
  intro u v
  exact ⟨3 + 3, reachableIn_trans matE7 (reachableIn_symm matE7 (hreach u)) (hreach v)⟩

lemma matE7_fundamental : IsFundamentalCycle matE7 zFundE7 := by
  refine ⟨by dsimp [IsPosCycle]; decide, by dsimp [IsAntinef]; decide, ?_⟩
  intro W hposW hantiW i
  have hall1 := connected_antinef_pos matE7 matE7_connected W hposW hantiW
  have h0 := hall1 0
  have h1 := hall1 1
  have h2 := hall1 2
  have h3 := hall1 3
  have h4 := hall1 4
  have h5 := hall1 5
  have h6 := hall1 6
  have d1 := hantiW 1
  have d2 := hantiW 2
  have d3 := hantiW 3
  have d4 := hantiW 4
  have d5 := hantiW 5
  have d6 := hantiW 6
  rw [cycleDot_fin7_eval matE7 W 1 1 (-2) 1 0 0 0 0 (by decide)] at d1
  rw [cycleDot_fin7_eval matE7 W 2 0 1 (-2) 1 0 0 0 (by decide)] at d2
  rw [cycleDot_fin7_eval matE7 W 3 0 0 1 (-2) 1 0 1 (by decide)] at d3
  rw [cycleDot_fin7_eval matE7 W 4 0 0 0 1 (-2) 1 0 (by decide)] at d4
  rw [cycleDot_fin7_eval matE7 W 5 0 0 0 0 1 (-2) 0 (by decide)] at d5
  rw [cycleDot_fin7_eval matE7 W 6 0 0 0 1 0 0 (-2) (by decide)] at d6
  have w3_2 : 2 ≤ W 3 := by omega
  have w2_2 : 2 ≤ W 2 := by omega
  have w4_2 : 2 ≤ W 4 := by omega
  have w3_3 : 3 ≤ W 3 := by omega
  have w6_2 : 2 ≤ W 6 := by omega
  have w1_2 : 2 ≤ W 1 := by omega
  have w2_3 : 3 ≤ W 2 := by omega
  have w3_4 : 4 ≤ W 3 := by omega
  have w4_3 : 3 ≤ W 4 := by omega
  have w5_2 : 2 ≤ W 5 := by omega
  rcases i with ⟨ival, hi⟩
  match ival with
  | 0 => exact h0
  | 1 => exact w1_2
  | 2 => exact w2_3
  | 3 => exact w3_4
  | 4 => exact w4_3
  | 5 => exact w5_2
  | 6 => exact w6_2

lemma matE8_connected : IsConnected matE8 := by
  have hreach : ∀ u : Fin 8, ReachableIn matE8 4 ⟨2, by omega⟩ u := by
    intro u
    have h21 : ReachableIn matE8 1 ⟨2, by omega⟩ ⟨1, by omega⟩ := reachableIn_step matE8 (by dsimp [Adj]; decide)
    have h10 : ReachableIn matE8 1 ⟨1, by omega⟩ ⟨0, by omega⟩ := reachableIn_step matE8 (by dsimp [Adj]; decide)
    have h23 : ReachableIn matE8 1 ⟨2, by omega⟩ ⟨3, by omega⟩ := reachableIn_step matE8 (by dsimp [Adj]; decide)
    have h34 : ReachableIn matE8 1 ⟨3, by omega⟩ ⟨4, by omega⟩ := reachableIn_step matE8 (by dsimp [Adj]; decide)
    have h45 : ReachableIn matE8 1 ⟨4, by omega⟩ ⟨5, by omega⟩ := reachableIn_step matE8 (by dsimp [Adj]; decide)
    have h56 : ReachableIn matE8 1 ⟨5, by omega⟩ ⟨6, by omega⟩ := reachableIn_step matE8 (by dsimp [Adj]; decide)
    have h27 : ReachableIn matE8 1 ⟨2, by omega⟩ ⟨7, by omega⟩ := reachableIn_step matE8 (by dsimp [Adj]; decide)
    rcases u with ⟨uval, hu⟩
    match uval with
    | 0 => exact Or.inl (Or.inl (reachableIn_trans matE8 h21 h10))
    | 1 => exact Or.inl (Or.inl (Or.inl h21))
    | 2 => exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
    | 3 => exact Or.inl (Or.inl (Or.inl h23))
    | 4 => exact Or.inl (Or.inl (reachableIn_trans matE8 h23 h34))
    | 5 => exact Or.inl (reachableIn_trans matE8 (reachableIn_trans matE8 h23 h34) h45)
    | 6 => exact reachableIn_trans matE8 (reachableIn_trans matE8 (reachableIn_trans matE8 h23 h34) h45) h56
    | 7 => exact Or.inl (Or.inl (Or.inl h27))
  intro u v
  exact ⟨4 + 4, reachableIn_trans matE8 (reachableIn_symm matE8 (hreach u)) (hreach v)⟩

lemma matE8_fundamental : IsFundamentalCycle matE8 zFundE8 := by
  refine ⟨by dsimp [IsPosCycle]; decide, by dsimp [IsAntinef]; decide, ?_⟩
  intro W hposW hantiW i
  have hall1 := connected_antinef_pos matE8 matE8_connected W hposW hantiW
  have h0 := hall1 0
  have h1 := hall1 1
  have h2 := hall1 2
  have h3 := hall1 3
  have h4 := hall1 4
  have h5 := hall1 5
  have h6 := hall1 6
  have h7 := hall1 7
  have d0 := hantiW 0
  have d1 := hantiW 1
  have d2 := hantiW 2
  have d3 := hantiW 3
  have d4 := hantiW 4
  have d5 := hantiW 5
  have d6 := hantiW 6
  have d7 := hantiW 7
  rw [cycleDot_fin8_eval matE8 W 0 (-2) 1 0 0 0 0 0 0 (by decide)] at d0
  rw [cycleDot_fin8_eval matE8 W 1 1 (-2) 1 0 0 0 0 0 (by decide)] at d1
  rw [cycleDot_fin8_eval matE8 W 2 0 1 (-2) 1 0 0 0 1 (by decide)] at d2
  rw [cycleDot_fin8_eval matE8 W 3 0 0 1 (-2) 1 0 0 0 (by decide)] at d3
  rw [cycleDot_fin8_eval matE8 W 4 0 0 0 1 (-2) 1 0 0 (by decide)] at d4
  rw [cycleDot_fin8_eval matE8 W 5 0 0 0 0 1 (-2) 1 0 (by decide)] at d5
  rw [cycleDot_fin8_eval matE8 W 6 0 0 0 0 0 1 (-2) 0 (by decide)] at d6
  rw [cycleDot_fin8_eval matE8 W 7 0 0 1 0 0 0 0 (-2) (by decide)] at d7
  have w2_2 : 2 ≤ W 2 := by omega
  have w1_2 : 2 ≤ W 1 := by omega
  have w3_2 : 2 ≤ W 3 := by omega
  have w2_3 : 3 ≤ W 2 := by omega
  have w7_2 : 2 ≤ W 7 := by omega
  have w4_2 : 2 ≤ W 4 := by omega
  have w3_3 : 3 ≤ W 3 := by omega
  have w2_4 : 4 ≤ W 2 := by omega
  have w1_3 : 3 ≤ W 1 := by omega
  have w0_2 : 2 ≤ W 0 := by omega
  have w5_2 : 2 ≤ W 5 := by omega
  have w4_3 : 3 ≤ W 4 := by omega
  have w3_4 : 4 ≤ W 3 := by omega
  have w2_5 : 5 ≤ W 2 := by omega
  have w7_3 : 3 ≤ W 7 := by omega
  have w1_4 : 4 ≤ W 1 := by omega
  have w2_6 : 6 ≤ W 2 := by omega
  have w3_5 : 5 ≤ W 3 := by omega
  have w4_4 : 4 ≤ W 4 := by omega
  have w5_3 : 3 ≤ W 5 := by omega
  have w6_2 : 2 ≤ W 6 := by omega
  rcases i with ⟨ival, hi⟩
  match ival with
  | 0 => exact w0_2
  | 1 => exact w1_4
  | 2 => exact w2_6
  | 3 => exact w3_5
  | 4 => exact w4_4
  | 5 => exact w5_3
  | 6 => exact w6_2
  | 7 => exact w7_3

lemma part2_proof : Part2ADECrepantClassification := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨matA_connected n, matA_crepant n, ?_, matA_selfInt n hn⟩
    rw [part1_proof.2.2.2 n hn (matA n) (matA_connected n) (matA_crepant n)]
    intro i
    rw [matA_offDiagSum n hn i]
    by_cases hn1 : n = 1
    · rw [if_pos hn1]; omega
    · rw [if_neg hn1]
      by_cases hi : i.1 = 0 ∨ i.1 = n - 1
      · rw [if_pos hi]; omega
      · rw [if_neg hi]; omega
  · intro n hn
    refine ⟨matD_connected n hn, matD_crepant n, matD_zFund_fundamental n hn,
      matD_selfInt n hn, matD_ones_not_fund n hn⟩
  · refine ⟨matE6_connected, by dsimp [IsCrepant]; decide, matE6_fundamental,
      by dsimp [cycleSelfInt, cycleDot]; decide, rfl, ?_⟩
    intro h
    have hd := h.2.1 2
    rw [cycleDot_fin6_eval matE6 (onesCycle 6) 2 0 1 (-2) 1 0 1 (by decide)] at hd
    simp [onesCycle] at hd
  · refine ⟨matE7_connected, by dsimp [IsCrepant]; decide, matE7_fundamental,
      by dsimp [cycleSelfInt, cycleDot]; decide, rfl, ?_⟩
    intro h
    have hd := h.2.1 3
    rw [cycleDot_fin7_eval matE7 (onesCycle 7) 3 0 0 1 (-2) 1 0 1 (by decide)] at hd
    simp [onesCycle] at hd
  · refine ⟨matE8_connected, by dsimp [IsCrepant]; decide, matE8_fundamental,
      by dsimp [cycleSelfInt, cycleDot]; decide, rfl, ?_⟩
    intro h
    have hd := h.2.1 2
    rw [cycleDot_fin8_eval matE8 (onesCycle 8) 2 0 1 (-2) 1 0 0 0 1 (by decide)] at hd
    simp [onesCycle] at hd

/-! Section 4: Part 3 Explicit Blowup Rings -/

lemma polyCoeff_add (p q : IntPoly) (k : Nat) :
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k := by
  induction p generalizing q k with
  | nil => cases q <;> simp [polyAdd, polyCoeff]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, polyCoeff]
    | cons b qs =>
      cases k with
      | zero => simp [polyAdd, polyCoeff]
      | succ m => simp [polyAdd, polyCoeff, ih]

lemma polyCoeff_scale (c : Int) (p : IntPoly) (k : Nat) :
    polyCoeff (polyScale c p) k = c * polyCoeff p k := by
  induction p generalizing k with
  | nil => simp [polyScale, polyCoeff]
  | cons a ps ih =>
    cases k with
    | zero => simp [polyScale, polyCoeff]
    | succ m => simp [polyScale, polyCoeff, ih]

lemma polyCoeff_mul (p q : IntPoly) (k : Nat) :
    polyCoeff (polyMul p q) k =
      intSumFin (fun i : Fin (k + 1) => polyCoeff p i.1 * polyCoeff q (k - i.1)) := by
  induction p generalizing q k with
  | nil =>
    simp only [polyMul, polyCoeff]
    symm
    apply intSumFin_zero
    intro i; simp [polyCoeff]
  | cons a ps ih =>
    simp only [polyMul]
    rw [polyCoeff_add, polyCoeff_scale]
    cases k with
    | zero =>
      simp [polyCoeff, intSumFin]
    | succ m =>
      have hcons : polyCoeff (0 :: polyMul ps q) (m + 1) = polyCoeff (polyMul ps q) m := rfl
      rw [hcons, ih q m]
      have hrhs : intSumFin (fun i : Fin (m + 2) => polyCoeff (a :: ps) i.1 * polyCoeff q (m + 1 - i.1)) =
          a * polyCoeff q (m + 1) +
          intSumFin (fun j : Fin (m + 1) => polyCoeff ps j.1 * polyCoeff q (m - j.1)) := by
        conv => lhs; unfold intSumFin; dsimp only
        have h0 : polyCoeff (a :: ps) 0 * polyCoeff q (m + 1 - 0) = a * polyCoeff q (m + 1) := by
          simp [polyCoeff]
        rw [h0]
        have hcongr : intSumFin (fun j : Fin (m + 1) => polyCoeff (a :: ps) j.succ.1 * polyCoeff q (m + 1 - j.succ.1)) =
            intSumFin (fun j : Fin (m + 1) => polyCoeff ps j.1 * polyCoeff q (m - j.1)) := by
          apply intSumFin_congr
          intro j
          have heq1 : polyCoeff (a :: ps) j.succ.1 = polyCoeff ps j.1 := rfl
          have heq2 : m + 1 - j.succ.1 = m - j.1 := by simp [Fin.succ]
          rw [heq1, heq2]
        rw [hcongr]
      rw [hrhs]

lemma polyEq_refl (p : IntPoly) : polyEq p p := fun _ => rfl
lemma polyEq_symm {p q : IntPoly} (h : polyEq p q) : polyEq q p := fun k => (h k).symm
lemma polyEq_trans {p q r : IntPoly} (h1 : polyEq p q) (h2 : polyEq q r) : polyEq p r :=
  fun k => (h1 k).trans (h2 k)

lemma polyAdd_congr {p p' q q' : IntPoly} (hp : polyEq p p') (hq : polyEq q q') :
    polyEq (polyAdd p q) (polyAdd p' q') := by
  intro k; rw [polyCoeff_add, polyCoeff_add, hp k, hq k]

lemma polyScale_congr {c : Int} {p p' : IntPoly} (hp : polyEq p p') :
    polyEq (polyScale c p) (polyScale c p') := by
  intro k; rw [polyCoeff_scale, polyCoeff_scale, hp k]

lemma polyMul_congr {p p' q q' : IntPoly} (hp : polyEq p p') (hq : polyEq q q') :
    polyEq (polyMul p q) (polyMul p' q') := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul]
  apply intSumFin_congr
  intro i
  rw [hp i.1, hq (k - i.1)]

lemma polyAdd_comm (p q : IntPoly) : polyEq (polyAdd p q) (polyAdd q p) := by
  intro k; rw [polyCoeff_add, polyCoeff_add]; omega

lemma polyAdd_assoc (p q r : IntPoly) : polyEq (polyAdd (polyAdd p q) r) (polyAdd p (polyAdd q r)) := by
  intro k; simp only [polyCoeff_add]; omega

lemma polyMul_comm (p q : IntPoly) : polyEq (polyMul p q) (polyMul q p) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_mul, intSumFin_rev]
  apply intSumFin_congr
  intro i
  dsimp only
  have heq : k - (k + 1 - 1 - i.1) = i.1 := by omega
  have heq2 : k + 1 - 1 - i.1 = k - i.1 := by omega
  rw [heq, heq2, Int.mul_comm]

lemma polyMul_add_left (p q r : IntPoly) :
    polyEq (polyMul p (polyAdd q r)) (polyAdd (polyMul p q) (polyMul p r)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, ← intSumFin_add]
  apply intSumFin_congr
  intro i
  rw [polyCoeff_add, Int.mul_add]

lemma polyMul_add_right (p q r : IntPoly) :
    polyEq (polyMul (polyAdd p q) r) (polyAdd (polyMul p r) (polyMul q r)) := by
  exact polyEq_trans (polyMul_comm (polyAdd p q) r)
    (polyEq_trans (polyMul_add_left r p q) (polyAdd_congr (polyMul_comm r p) (polyMul_comm r q)))

lemma polyMul_scale_left (c : Int) (p q : IntPoly) :
    polyEq (polyMul (polyScale c p) q) (polyScale c (polyMul p q)) := by
  intro k
  rw [polyCoeff_mul, polyCoeff_scale, polyCoeff_mul, ← intSumFin_mul_left]
  apply intSumFin_congr
  intro i
  rw [polyCoeff_scale, Int.mul_assoc]

lemma polyMul_assoc (p q r : IntPoly) :
    polyEq (polyMul (polyMul p q) r) (polyMul p (polyMul q r)) := by
  induction p with
  | nil => intro k; rfl
  | cons a ps ih =>
    have h1 : polyEq (polyMul (polyMul (a :: ps) q) r)
        (polyAdd (polyMul (polyScale a q) r) (polyMul (0 :: polyMul ps q) r)) :=
      polyMul_add_right (polyScale a q) (0 :: polyMul ps q) r
    have h2 : polyEq (polyMul (0 :: polyMul ps q) r) (0 :: polyMul (polyMul ps q) r) := by
      intro k
      simp only [polyMul]
      rw [polyCoeff_add, polyCoeff_scale]
      simp
    have h3 : polyEq (0 :: polyMul (polyMul ps q) r) (0 :: polyMul ps (polyMul q r)) := by
      intro k
      cases k with
      | zero => rfl
      | succ m => exact ih m
    have h4 : polyEq (polyAdd (polyMul (polyScale a q) r) (polyMul (0 :: polyMul ps q) r))
        (polyAdd (polyScale a (polyMul q r)) (0 :: polyMul ps (polyMul q r))) :=
      polyAdd_congr (polyMul_scale_left a q r) (polyEq_trans h2 h3)
    exact polyEq_trans h1 h4

lemma polyMul_eq_zero_of_ne (p q : IntPoly) (h : polyEq (polyMul p q) []) :
    polyEq p [] ∨ polyEq q [] := by
  induction p generalizing q with
  | nil => left; exact polyEq_refl []
  | cons a ps ihp =>
    by_cases ha : a = 0
    · subst ha
      have hps : polyEq (polyMul ps q) [] := by
        intro k
        have hk := h (k + 1)
        simp only [polyMul] at hk
        rw [polyCoeff_add, polyCoeff_scale] at hk
        have hcons : polyCoeff (0 :: polyMul ps q) (k + 1) = polyCoeff (polyMul ps q) k := rfl
        rw [hcons] at hk
        simpa [polyCoeff] using hk
      rcases ihp q hps with hp | hq
      · left
        intro k
        cases k with
        | zero => rfl
        | succ m => exact hp m
      · exact Or.inr hq
    · induction q with
      | nil => right; exact polyEq_refl []
      | cons b qs ihq =>
        by_cases hb : b = 0
        · subst hb
          have hqs : polyEq (polyMul (a :: ps) qs) [] := by
            intro k
            have hk := polyEq_trans (polyMul_comm (0 :: qs) (a :: ps)) h (k + 1)
            simp only [polyMul] at hk
            rw [polyCoeff_add, polyCoeff_scale] at hk
            have hcons : polyCoeff (0 :: polyMul qs (a :: ps)) (k + 1) = polyCoeff (polyMul qs (a :: ps)) k := rfl
            rw [hcons] at hk
            have hz : polyCoeff (polyMul qs (a :: ps)) k = 0 := by simpa [polyCoeff] using hk
            exact (polyMul_comm (a :: ps) qs k).trans hz
          rcases ihq hqs with hp | hq
          · exact Or.inl hp
          · right
            intro k
            cases k with
            | zero => rfl
            | succ m => exact hq m
        · have h0 := h 0
          rw [polyCoeff_mul] at h0
          have hab : a * b = 0 := by
            dsimp only [intSumFin] at h0
            change a * b + 0 = 0 at h0
            rw [Int.add_zero] at h0
            exact h0
          rcases Int.mul_eq_zero.mp hab with ha0 | hb0
          · exact absurd ha0 ha
          · exact absurd hb0 hb

lemma part3_proof : Part3ExplicitBlowupRings := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine ⟨polyMul_comm a.1 b.1, ?_⟩
    exact polyEq_trans (polyAdd_congr (polyMul_comm a.1 b.2) (polyMul_comm a.2 b.1))
      (polyEq_trans (polyAdd_comm (polyMul b.2 a.1) (polyMul b.1 a.2)) (polyEq_refl _))
  · intro a b c
    refine ⟨polyMul_assoc a.1 b.1 c.1, ?_⟩
    dsimp [d4Mul]
    have hL1 : polyEq (polyMul (polyAdd (polyMul a.1 b.2) (polyMul a.2 b.1)) c.1)
        (polyAdd (polyMul (polyMul a.1 b.2) c.1) (polyMul (polyMul a.2 b.1) c.1)) :=
      polyMul_add_right (polyMul a.1 b.2) (polyMul a.2 b.1) c.1
    have hL : polyEq (polyAdd (polyMul (polyMul a.1 b.1) c.2)
          (polyMul (polyAdd (polyMul a.1 b.2) (polyMul a.2 b.1)) c.1))
        (polyAdd (polyMul a.1 (polyMul b.1 c.2))
          (polyAdd (polyMul a.1 (polyMul b.2 c.1)) (polyMul a.2 (polyMul b.1 c.1)))) := by
      refine polyAdd_congr (polyMul_assoc a.1 b.1 c.2) ?_
      exact polyEq_trans hL1 (polyAdd_congr (polyMul_assoc a.1 b.2 c.1) (polyMul_assoc a.2 b.1 c.1))
    have hR1 : polyEq (polyMul a.1 (polyAdd (polyMul b.1 c.2) (polyMul b.2 c.1)))
        (polyAdd (polyMul a.1 (polyMul b.1 c.2)) (polyMul a.1 (polyMul b.2 c.1))) :=
      polyMul_add_left a.1 (polyMul b.1 c.2) (polyMul b.2 c.1)
    have hR : polyEq (polyAdd (polyMul a.1 (polyAdd (polyMul b.1 c.2) (polyMul b.2 c.1)))
          (polyMul a.2 (polyMul b.1 c.1)))
        (polyAdd (polyMul a.1 (polyMul b.1 c.2))
          (polyAdd (polyMul a.1 (polyMul b.2 c.1)) (polyMul a.2 (polyMul b.1 c.1)))) :=
      polyEq_trans (polyAdd_congr hR1 (polyEq_refl _))
        (polyAdd_assoc (polyMul a.1 (polyMul b.1 c.2)) (polyMul a.1 (polyMul b.2 c.1)) (polyMul a.2 (polyMul b.1 c.1)))
    exact polyEq_trans hL (polyEq_symm hR)
  · constructor
    · intro h
      have h0 := h.2 0
      simp [d4X1, polyCoeff] at h0
    · refine ⟨fun _ => rfl, fun k => ?_⟩
      dsimp [d4Mul, d4X1, polyMul, polyScale, polyAdd]
      cases k <;> simp [polyCoeff]
  · exact polyMul_eq_zero_of_ne
  · intro p hp
    rcases polyMul_eq_zero_of_ne p p hp with h | h <;> exact h

/-! Section 5: Part 4 Star Graph Threshold -/

lemma matStar_connected (d k : Nat) (hk : 2 ≤ k) : IsConnected (matStar d k hk) := by
  have h0 : ∀ u : Fin (d + 1), ReachableIn (matStar d k hk) 1 0 u := by
    intro u
    by_cases hu0 : u.1 = 0
    · exact Or.inl (Fin.ext hu0.symm)
    · apply reachableIn_step
      refine ⟨?_, ?_⟩
      · intro h; have hv := congrArg Fin.val h; simp at hv; exact hu0 hv.symm
      · have hne : (0 : Fin (d + 1)) ≠ u := by
          intro h; have hv := congrArg Fin.val h; simp at hv; exact hu0 hv.symm
        dsimp [matStar]
        rw [if_neg hne]
        omega
  intro u v
  exact ⟨1 + 1, reachableIn_trans (matStar d k hk) (reachableIn_symm (matStar d k hk) (h0 u)) (h0 v)⟩

lemma matStar_offDiagSum (d k : Nat) (hk : 2 ≤ k) (i : Fin (d + 1)) :
    offDiagSum (matStar d k hk) i = if i.1 = 0 then (d : Int) else 1 := by
  dsimp [offDiagSum]
  by_cases hi0 : i.1 = 0
  · rw [if_pos hi0]
    have hi : i = 0 := Fin.ext hi0
    subst hi
    unfold intSumFin
    dsimp only
    have h0 : (if (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = 0 then (0 : Int) else (matStar d k hk).entry ⟨0, Nat.zero_lt_succ d⟩ 0) = 0 := by simp
    rw [h0]
    have hcongr : intSumFin (fun j : Fin d =>
          if j.succ = (0 : Fin (d + 1)) then 0
          else (matStar d k hk).entry j.succ 0) =
        intSumFin (fun _ : Fin d => (1 : Int)) := by
      apply intSumFin_congr
      intro j
      have hne : j.succ ≠ (0 : Fin (d + 1)) := by
        intro h; have hv := congrArg Fin.val h; simp [Fin.succ] at hv
      rw [if_neg hne]
      dsimp [matStar]
      rw [if_neg hne]
    rw [hcongr, intSumFin_const]
    omega
  · rw [if_neg hi0]
    let a : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
    have hsup := intSumFin_support1 a
      (fun j : Fin (d + 1) => if j = i then (0 : Int) else (matStar d k hk).entry j i)
      (by
        intro j hja
        by_cases hji : j = i
        · rw [if_pos hji]
        · rw [if_neg hji]
          dsimp [matStar]
          rw [if_neg hji]
          have hno : ¬ (j.1 = 0 ∨ i.1 = 0) := by
            intro h
            rcases h with hj0 | hi0'
            · apply hja; exact Fin.ext hj0
            · exact hi0 hi0'
          rw [if_neg hno])
    rw [hsup]
    have hai : a ≠ i := by intro h; have hv := congrArg Fin.val h; simp [a] at hv; exact hi0 hv.symm
    rw [if_neg hai]
    dsimp [matStar]
    rw [if_neg hai, if_pos (Or.inl rfl)]

lemma part4_proof : Part4StarGraphThreshold := by
  intro d k hk
  refine ⟨matStar_connected d k hk, ?_⟩
  rw [part1_proof.2.2.1 (d + 1) (by omega) (matStar d k hk) (matStar_connected d k hk)]
  constructor
  · intro h
    have h0 := h ⟨0, Nat.zero_lt_succ d⟩
    rw [matStar_offDiagSum d k hk ⟨0, Nat.zero_lt_succ d⟩, if_pos rfl] at h0
    have hdiag : (matStar d k hk).entry ⟨0, Nat.zero_lt_succ d⟩ ⟨0, Nat.zero_lt_succ d⟩ = -(k : Int) := by
      rfl
    rw [hdiag] at h0
    omega
  · intro hdk i
    rw [matStar_offDiagSum d k hk i]
    by_cases hi0 : i.1 = 0
    · rw [if_pos hi0]
      have hdiag : (matStar d k hk).entry i i = -(k : Int) := by
        dsimp [matStar]; rw [if_pos rfl, if_pos hi0]
      rw [hdiag]
      omega
    · rw [if_neg hi0]
      have hdiag : (matStar d k hk).entry i i = -2 := by
        dsimp [matStar]; rw [if_pos rfl, if_neg hi0]
      rw [hdiag]
      omega

end OMA.P_mo_81129

theorem OMA.solution : type_of% @OMA.S_mo_81129.main :=
  ⟨OMA.P_mo_81129.part1_proof, OMA.P_mo_81129.part2_proof, OMA.P_mo_81129.part3_proof, OMA.P_mo_81129.part4_proof⟩
