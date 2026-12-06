import OMAStatements.S_oeis_a080968

open OMA.S_oeis_a080968

namespace OMA.P_oeis_a080968

def leftAppend (s : BT) : BT → BT
  | .nil => s
  | .node _ l r => .node () (leftAppend s l) r

def btSize : BT → ℕ
  | .nil => 0
  | .node _ l r => 1 + btSize l + btSize r

lemma btSize_eq_zero {t : BT} : btSize t = 0 ↔ t = .nil := by
  cases t with
  | nil => simp [btSize]
  | node u l r => simp [btSize]

lemma forestAppend_nil_right (t : BT) : forestAppend t .nil = t := by
  induction t with
  | nil => rfl
  | node u l r _ ihr => simp [forestAppend, ihr]

lemma forestAppend_assoc (a b c : BT) :
    forestAppend (forestAppend a b) c = forestAppend a (forestAppend b c) := by
  induction a with
  | nil => rfl
  | node u l r _ ihr => simp [forestAppend, ihr]

lemma btSize_forestAppend (a b : BT) :
    btSize (forestAppend a b) = btSize a + btSize b := by
  induction a with
  | nil => simp [forestAppend, btSize]
  | node u l r _ ihr =>
    simp [forestAppend, btSize, ihr]
    omega

lemma btSize_leftAppend (s t : BT) :
    btSize (leftAppend s t) = btSize s + btSize t := by
  induction t with
  | nil => simp [leftAppend, btSize]
  | node u l r ihl _ =>
    simp [leftAppend, btSize, ihl]
    omega

lemma forestAppend_ne_nil_of_right {a b : BT} (hb : b ≠ .nil) :
    forestAppend a b ≠ .nil := by
  cases a with
  | nil => exact hb
  | node u l r => simp [forestAppend]

lemma leftAppend_ne_nil_of_left {s t : BT} (hs : s ≠ .nil) :
    leftAppend s t ≠ .nil := by
  cases t with
  | nil => exact hs
  | node u l r => simp [leftAppend]

lemma forestAppend_right_cancel {a b c : BT}
    (h : forestAppend a c = forestAppend b c) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | node u l r =>
      have hs := congrArg btSize h
      simp [forestAppend, btSize_forestAppend, btSize] at hs
      omega
  | node u l r _ ihr =>
    cases b with
    | nil =>
      have hs := congrArg btSize h
      simp [forestAppend, btSize_forestAppend, btSize] at hs
      omega
    | node u' l' r' =>
      simp [forestAppend] at h
      rcases h with ⟨hl, hr⟩
      subst hl
      rw [ihr hr]

lemma btSize_binaryReflect (t : BT) : btSize (binaryReflect t) = btSize t := by
  induction t with
  | nil => rfl
  | node u l r ihl ihr =>
    simp [binaryReflect, btSize, ihl, ihr]
    omega

lemma btSize_planeReflect (t : BT) : btSize (planeReflect t) = btSize t := by
  induction t with
  | nil => rfl
  | node u l r ihl ihr =>
    simp [planeReflect, btSize_forestAppend, btSize, ihl, ihr]
    omega

lemma binaryReflect_eq_nil_iff {t : BT} : binaryReflect t = .nil ↔ t = .nil := by
  rw [← btSize_eq_zero, btSize_binaryReflect, btSize_eq_zero]

lemma planeReflect_eq_nil_iff {t : BT} : planeReflect t = .nil ↔ t = .nil := by
  rw [← btSize_eq_zero, btSize_planeReflect, btSize_eq_zero]

lemma binaryReflect_invol (t : BT) : binaryReflect (binaryReflect t) = t := by
  induction t with
  | nil => rfl
  | node u l r ihl ihr => simp [binaryReflect, ihl, ihr]

lemma binaryReflect_forestAppend (a b : BT) :
    binaryReflect (forestAppend a b) = leftAppend (binaryReflect b) (binaryReflect a) := by
  induction a with
  | nil => simp [forestAppend, binaryReflect, leftAppend]
  | node u l r _ ihr => simp [forestAppend, binaryReflect, leftAppend, ihr]

lemma binaryReflect_leftAppend (s t : BT) :
    binaryReflect (leftAppend s t) = forestAppend (binaryReflect t) (binaryReflect s) := by
  have h := binaryReflect_forestAppend (binaryReflect t) (binaryReflect s)
  rw [binaryReflect_invol, binaryReflect_invol] at h
  rw [← h, binaryReflect_invol]

lemma planeReflect_forestAppend (a b : BT) :
    planeReflect (forestAppend a b) = forestAppend (planeReflect b) (planeReflect a) := by
  induction a with
  | nil => simp [forestAppend, planeReflect, forestAppend_nil_right]
  | node u l r _ ihr =>
    simp [forestAppend, planeReflect, ihr, forestAppend_assoc]

lemma planeReflect_invol (t : BT) : planeReflect (planeReflect t) = t := by
  induction t with
  | nil => rfl
  | node u l r ihl ihr =>
    simp [planeReflect, planeReflect_forestAppend, forestAppend, ihl, ihr]

lemma mapM_invol_iff (t : BT) :
    mapM (mapM t) = t ↔ planeReflect (binaryReflect t) = binaryReflect (planeReflect t) := by
  constructor
  · intro h
    have h1 := congrArg planeReflect h
    simp [mapM, planeReflect_invol] at h1
    have h2 := congrArg binaryReflect h1
    simp [binaryReflect_invol] at h2
    exact h2
  · intro h
    simp [mapM, h, binaryReflect_invol, planeReflect_invol]

lemma btSize_symmetryTree (n : ℕ) : btSize (symmetryTree n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [symmetryTree, btSize_binaryReflect, btSize, btSize_planeReflect, ih]
    omega

lemma symmetryTree_ne_nil {n : ℕ} (hn : n ≠ 0) : symmetryTree n ≠ .nil := by
  intro h
  have hs := congrArg btSize h
  rw [btSize_symmetryTree] at hs
  exact hn hs

lemma planeReflect_last_le {l r l' r' : BT} (hr : r ≠ .nil)
    (h : planeReflect (.node () l r) = .node () l' r') :
    1 + btSize l ≤ btSize r' := by
  have hpr : planeReflect r ≠ .nil := by rw [ne_eq, planeReflect_eq_nil_iff]; exact hr
  cases hpr_eq : planeReflect r with
  | nil => exact absurd hpr_eq hpr
  | node u a b =>
    simp [planeReflect, hpr_eq, forestAppend] at h
    rcases h with ⟨_, hr'⟩
    rw [← hr', btSize_forestAppend, btSize, btSize_planeReflect]
    omega

def flipDir : Option Direction → Option Direction
  | none => none
  | some .left => some .right
  | some .right => some .left

lemma br_binaryReflect (d : Option Direction) (t : BT) :
    branchReducedFrom (flipDir d) (binaryReflect t) = branchReducedFrom d t := by
  induction t generalizing d with
  | nil => rfl
  | node u l r ihl ihr =>
    have h1 := ihl (some .left)
    have h2 := ihr (some .right)
    simp only [flipDir] at h1 h2
    cases d with
    | none =>
      simp [flipDir, binaryReflect, branchReducedFrom, h1, h2, Bool.and_comm]
    | some dir =>
      cases dir with
      | left =>
        simp [flipDir, binaryReflect, branchReducedFrom, h1, h2,
          binaryReflect_eq_nil_iff, Bool.and_right_comm]
      | right =>
        simp [flipDir, binaryReflect, branchReducedFrom, h1, h2,
          binaryReflect_eq_nil_iff, Bool.and_right_comm]

def allNonNilAndBrLeft : BT → Bool
  | .nil => true
  | .node _ l r => decide (l ≠ .nil) && branchReducedFrom (some .left) l && allNonNilAndBrLeft r

lemma allNonNilAndBrLeft_forestAppend (a b : BT) :
    allNonNilAndBrLeft (forestAppend a b) = (allNonNilAndBrLeft a && allNonNilAndBrLeft b) := by
  induction a with
  | nil => simp [forestAppend, allNonNilAndBrLeft]
  | node u l r _ ihr =>
    simp [forestAppend, allNonNilAndBrLeft, ihr, Bool.and_assoc]

lemma br_right_forestAppend_single (a c : BT) :
    branchReducedFrom (some .right) (forestAppend a (.node () c .nil)) =
      (allNonNilAndBrLeft a && branchReducedFrom (some .left) c) := by
  induction a with
  | nil => simp [forestAppend, branchReducedFrom, allNonNilAndBrLeft]
  | node u l r _ ihr =>
    have hne : forestAppend r (.node () c .nil) ≠ .nil :=
      forestAppend_ne_nil_of_right (by simp)
    simp [forestAppend, branchReducedFrom, allNonNilAndBrLeft, hne, ihr, Bool.and_assoc]

lemma br_none_forestAppend_single (a c : BT) :
    branchReducedFrom none (forestAppend a (.node () c .nil)) =
      match a with
      | .nil => branchReducedFrom (some .left) c
      | .node _ l r =>
          branchReducedFrom (some .left) l && allNonNilAndBrLeft r &&
            branchReducedFrom (some .left) c := by
  cases a with
  | nil => simp [forestAppend, branchReducedFrom]
  | node u l r =>
    simp [forestAppend, branchReducedFrom, br_right_forestAppend_single, Bool.and_assoc]

lemma br_left_forestAppend_single (a c : BT) :
    branchReducedFrom (some .left) (forestAppend a (.node () c .nil)) =
      match a with
      | .nil => decide (c = .nil)
      | .node _ l r =>
          branchReducedFrom (some .left) l && allNonNilAndBrLeft r &&
            branchReducedFrom (some .left) c := by
  cases a with
  | nil =>
    cases c with
    | nil => simp [forestAppend, branchReducedFrom]
    | node _ _ _ => simp [forestAppend, branchReducedFrom]
  | node u l r =>
    have hne : forestAppend r (.node () c .nil) ≠ .nil :=
      forestAppend_ne_nil_of_right (by simp)
    simp [forestAppend, branchReducedFrom, hne, br_right_forestAppend_single, Bool.and_assoc]

lemma br_planeReflect_aux : ∀ n (t : BT), btSize t ≤ n →
    branchReducedFrom none (planeReflect t) = branchReducedFrom none t ∧
    branchReducedFrom (some .left) (planeReflect t) = branchReducedFrom (some .left) t ∧
    allNonNilAndBrLeft (planeReflect t) = allNonNilAndBrLeft t := by
  intro n
  induction n with
  | zero =>
    intro t ht
    have hnil : t = .nil := btSize_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
    subst hnil
    simp [planeReflect]
  | succ n ih =>
    intro t ht
    cases t with
    | nil => simp [planeReflect]
    | node u l r =>
      have hl_sz : btSize l ≤ n := by simp [btSize] at ht; omega
      have hr_sz : btSize r ≤ n := by simp [btSize] at ht; omega
      have ⟨_, ihl_L, _⟩ := ih l hl_sz
      have ⟨_, _, ihr_A⟩ := ih r hr_sz
      have hA : allNonNilAndBrLeft (planeReflect (.node () l r)) =
          allNonNilAndBrLeft (.node () l r) := by
        simp [planeReflect, allNonNilAndBrLeft_forestAppend, allNonNilAndBrLeft,
          ihr_A, ihl_L, planeReflect_eq_nil_iff, Bool.and_comm, Bool.and_assoc]
      have hnone : branchReducedFrom none (planeReflect (.node () l r)) =
          branchReducedFrom none (.node () l r) := by
        cases r with
        | nil =>
          simp [planeReflect, forestAppend, branchReducedFrom, ihl_L]
        | node u' rl rr =>
          have hne : planeReflect (.node () rl rr) ≠ .nil := by
            rw [ne_eq, planeReflect_eq_nil_iff]; simp
          cases hpr : planeReflect (.node () rl rr) with
          | nil => exact absurd hpr hne
          | node u'' a b =>
            have hA_pr : allNonNilAndBrLeft (.node () a b) =
                allNonNilAndBrLeft (.node () rl rr) := by
              rw [← hpr, ihr_A]
            have hrev : .node () rl rr = planeReflect (.node () a b) := by
              rw [← hpr, planeReflect_invol]
            have hsz_a : btSize a ≤ n := by
              have hsz_ab : btSize (.node () a b) = btSize (.node () rl rr) := by
                rw [← hpr, btSize_planeReflect]
              simp [btSize] at hsz_ab hr_sz
              omega
            have hsz_b : btSize b ≤ n := by
              have hsz_ab : btSize (.node () a b) = btSize (.node () rl rr) := by
                rw [← hpr, btSize_planeReflect]
              simp [btSize] at hsz_ab hr_sz
              omega
            have ⟨_, iha_L, _⟩ := ih a hsz_a
            have ⟨_, _, ihb_A⟩ := ih b hsz_b
            have h1 : branchReducedFrom none (planeReflect (.node () l (.node () rl rr))) =
                (branchReducedFrom (some .left) a && allNonNilAndBrLeft b &&
                  branchReducedFrom (some .left) l) := by
              rw [planeReflect, hpr, br_none_forestAppend_single]
              simp [ihl_L]
            have h2 : branchReducedFrom none (.node () l (.node () rl rr)) =
                (branchReducedFrom (some .left) l &&
                  branchReducedFrom (some .right) (forestAppend (planeReflect b)
                    (.node () (planeReflect a) .nil))) := by
              conv_lhs => rw [hrev]
              simp [planeReflect, branchReducedFrom]
            rw [h1, h2, br_right_forestAppend_single, ihb_A, iha_L]
            cases branchReducedFrom (some .left) l <;>
              cases branchReducedFrom (some .left) a <;>
              cases allNonNilAndBrLeft b <;> rfl
      have hleft : branchReducedFrom (some .left) (planeReflect (.node () l r)) =
          branchReducedFrom (some .left) (.node () l r) := by
        cases r with
        | nil =>
          cases l with
          | nil => simp [planeReflect, forestAppend, branchReducedFrom]
          | node _ _ _ =>
            simp [planeReflect, forestAppend, branchReducedFrom]
            intro h
            exact absurd h (forestAppend_ne_nil_of_right (by simp))
        | node u' rl rr =>
          have hne : planeReflect (.node () rl rr) ≠ .nil := by
            rw [ne_eq, planeReflect_eq_nil_iff]; simp
          cases hpr : planeReflect (.node () rl rr) with
          | nil => exact absurd hpr hne
          | node u'' a b =>
            have hrev : .node () rl rr = planeReflect (.node () a b) := by
              rw [← hpr, planeReflect_invol]
            have hsz_a : btSize a ≤ n := by
              have hsz_ab : btSize (.node () a b) = btSize (.node () rl rr) := by
                rw [← hpr, btSize_planeReflect]
              simp [btSize] at hsz_ab hr_sz
              omega
            have hsz_b : btSize b ≤ n := by
              have hsz_ab : btSize (.node () a b) = btSize (.node () rl rr) := by
                rw [← hpr, btSize_planeReflect]
              simp [btSize] at hsz_ab hr_sz
              omega
            have ⟨_, iha_L, _⟩ := ih a hsz_a
            have ⟨_, _, ihb_A⟩ := ih b hsz_b
            have h1 : branchReducedFrom (some .left)
                (planeReflect (.node () l (.node () rl rr))) =
                (branchReducedFrom (some .left) a && allNonNilAndBrLeft b &&
                  branchReducedFrom (some .left) l) := by
              rw [planeReflect, hpr, br_left_forestAppend_single]
              simp [ihl_L]
            have h2 : branchReducedFrom (some .left) (.node () l (.node () rl rr)) =
                (branchReducedFrom (some .left) l &&
                  branchReducedFrom (some .right) (forestAppend (planeReflect b)
                    (.node () (planeReflect a) .nil))) := by
              change (decide (l = .nil ∨ (BinaryTree.node () rl rr : BT) ≠ .nil) &&
                branchReducedFrom (some .left) l &&
                branchReducedFrom (some .right) (.node () rl rr)) = _
              have htrue : decide (l = .nil ∨ (BinaryTree.node () rl rr : BT) ≠ .nil) = true := by
                simp
              rw [htrue, Bool.true_and, hrev, planeReflect]
            rw [h1, h2, br_right_forestAppend_single, ihb_A, iha_L]
            cases branchReducedFrom (some .left) l <;>
              cases branchReducedFrom (some .left) a <;>
              cases allNonNilAndBrLeft b <;> rfl
      exact ⟨hnone, hleft, hA⟩

lemma br_none_planeReflect (t : BT) :
    branchReducedFrom none (planeReflect t) = branchReducedFrom none t :=
  (br_planeReflect_aux (btSize t) t (le_refl _)).1

lemma br_left_planeReflect (t : BT) :
    branchReducedFrom (some .left) (planeReflect t) = branchReducedFrom (some .left) t :=
  (br_planeReflect_aux (btSize t) t (le_refl _)).2.1

lemma allNonNilAndBrLeft_planeReflect (t : BT) :
    allNonNilAndBrLeft (planeReflect t) = allNonNilAndBrLeft t :=
  (br_planeReflect_aux (btSize t) t (le_refl _)).2.2

lemma br_none_mapM (t : BT) :
    branchReducedFrom none (mapM t) = branchReducedFrom none t := by
  simp only [mapM, br_none_planeReflect]
  exact br_binaryReflect none t

lemma br_right_forestAppend_planeReflect (d c : BT) :
    branchReducedFrom (some .right) (forestAppend (planeReflect d) (.node () c .nil)) =
      branchReducedFrom (some .right) (forestAppend d (.node () c .nil)) := by
  simp [br_right_forestAppend_single, allNonNilAndBrLeft_planeReflect]

lemma not_both_nonnil {l r : BT} (hl : l ≠ .nil) (hr : r ≠ .nil) :
    planeReflect (binaryReflect (.node () l r)) ≠
      binaryReflect (planeReflect (.node () l r)) := by
  intro h
  have h1 : planeReflect (binaryReflect l) ≠ .nil := by
    rw [ne_eq, planeReflect_eq_nil_iff, binaryReflect_eq_nil_iff]; exact hl
  have h2 : binaryReflect (planeReflect r) ≠ .nil := by
    rw [ne_eq, binaryReflect_eq_nil_iff, planeReflect_eq_nil_iff]; exact hr
  cases hpbl : planeReflect (binaryReflect l) with
  | nil => exact absurd hpbl h1
  | node u a b =>
    cases hbpr : binaryReflect (planeReflect r) with
    | nil => exact absurd hbpr h2
    | node u' c d =>
      simp [binaryReflect, planeReflect, binaryReflect_forestAppend, hpbl, hbpr,
        forestAppend, leftAppend] at h
      rcases h with ⟨hleft, _⟩
      have hsa : btSize a < btSize l := by
        have hsz : btSize (.node () a b) = btSize l := by
          rw [← hpbl, btSize_planeReflect, btSize_binaryReflect]
        simp [btSize] at hsz
        omega
      have hsc := congrArg btSize hleft
      rw [btSize_leftAppend, btSize, btSize_binaryReflect, btSize_planeReflect] at hsc
      omega

def PairStep (k : ℕ) (d : BT) : Prop :=
  let c := planeReflect (symmetryTree (2 * k))
  let R1 := forestAppend d (.node () c .nil)
  let R2 := forestAppend (planeReflect d) (.node () c .nil)
  planeReflect (binaryReflect R1) = binaryReflect R2 ∧
  branchReducedFrom (some .right) R2 = true

lemma from_l_nil {r : BT} (hr : r ≠ .nil)
    (hbr : branchReducedFrom none (.node () .nil r) = true)
    (hcomm : planeReflect (binaryReflect (.node () .nil r)) =
      binaryReflect (planeReflect (.node () .nil r))) :
    ∃ d : BT, PairStep 0 d ∧ r = forestAppend (planeReflect d) (.node () .nil .nil) := by
  have hbpr_ne : binaryReflect (planeReflect r) ≠ .nil := by
    rw [ne_eq, binaryReflect_eq_nil_iff, planeReflect_eq_nil_iff]; exact hr
  cases hbpr : binaryReflect (planeReflect r) with
  | nil => exact absurd hbpr hbpr_ne
  | node u X Y =>
    simp [binaryReflect, planeReflect, forestAppend, binaryReflect_forestAppend,
      leftAppend, hbpr] at hcomm
    rcases hcomm with ⟨hleft, hY⟩
    subst hY
    refine ⟨binaryReflect X, ?_, ?_⟩
    · have hpr : planeReflect r = .node () .nil (binaryReflect X) := by
        have h1 := congrArg binaryReflect hbpr
        simp [binaryReflect_invol, binaryReflect] at h1
        exact h1
      have hr_eq : r = forestAppend (planeReflect (binaryReflect X)) (.node () .nil .nil) := by
        have h1 := congrArg planeReflect hpr
        simp [planeReflect_invol, planeReflect] at h1
        exact h1
      have hcomm' : planeReflect (binaryReflect (forestAppend (binaryReflect X) (.node () .nil .nil))) =
          binaryReflect r := by
        have h1 := congrArg planeReflect hleft
        simp [planeReflect_invol] at h1
        have h2 : binaryReflect (forestAppend (binaryReflect X) (.node () .nil .nil)) =
            leftAppend (.node () .nil .nil) X := by
          simp [binaryReflect_forestAppend, binaryReflect_invol, binaryReflect]
        rw [h2, ← h1]
      refine ⟨?_, ?_⟩
      · simpa [PairStep, symmetryTree, planeReflect, hr_eq] using hcomm'
      · simp [branchReducedFrom] at hbr
        simpa [PairStep, symmetryTree, planeReflect, hr_eq] using hbr
    · have hpr : planeReflect r = .node () .nil (binaryReflect X) := by
        have h1 := congrArg binaryReflect hbpr
        simp [binaryReflect_invol, binaryReflect] at h1
        exact h1
      have h1 := congrArg planeReflect hpr
      simp [planeReflect_invol, planeReflect] at h1
      exact h1

lemma pairStep_elim {k : ℕ} {d : BT} (h : PairStep k d) :
    (d = .nil ∧ planeReflect (symmetryTree (2 * k + 1)) = symmetryTree (2 * k + 1)) ∨
    (d = .node () (symmetryTree (2 * k + 2)) .nil ∧
      planeReflect (symmetryTree (2 * k + 2)) = symmetryTree (2 * k + 2)) ∨
    (∃ d' : BT, btSize d' < btSize d ∧ PairStep (k + 1) d' ∧
      d = .node () (.node () (symmetryTree (2 * k + 2))
        (forestAppend (planeReflect d')
          (.node () (planeReflect (symmetryTree (2 * k + 2))) .nil))) .nil) := by
  rcases h with ⟨hcomm, hbr2⟩
  set c := planeReflect (symmetryTree (2 * k)) with hc_def
  set R1 := forestAppend d (.node () c .nil) with hR1_def
  set R2 := forestAppend (planeReflect d) (.node () c .nil) with hR2_def
  have hbr1 : branchReducedFrom (some .right) R1 = true := by
    rwa [hR1_def, ← br_right_forestAppend_planeReflect]
  cases d with
  | nil =>
    left
    refine ⟨rfl, ?_⟩
    simp only [hR1_def, hR2_def, planeReflect, forestAppend] at hcomm
    simpa [symmetryTree, hc_def] using hcomm
  | node u dL dR =>
    have hpd_ne : planeReflect (.node () dL dR) ≠ .nil := by
      rw [ne_eq, planeReflect_eq_nil_iff]; simp
    cases hpd : planeReflect (.node () dL dR) with
    | nil => exact absurd hpd hpd_ne
    | node u' eL eR =>
      set R1' := forestAppend dR (.node () c .nil) with hR1'_def
      set R2' := forestAppend eR (.node () c .nil) with hR2'_def
      have hR1_eq : R1 = .node () dL R1' := by simp [hR1_def, hR1'_def, forestAppend]
      have hR2_eq : R2 = .node () eL R2' := by simp [hR2_def, hR2'_def, hpd, forestAppend]
      have hR1'_ne : R1' ≠ .nil := forestAppend_ne_nil_of_right (by simp)
      have hR2'_ne : R2' ≠ .nil := forestAppend_ne_nil_of_right (by simp)
      have hdL_ne : dL ≠ .nil := by
        rw [hR1_eq] at hbr1
        simp [branchReducedFrom, hR1'_ne] at hbr1
        exact hbr1.1.1
      have hbr_dL : branchReducedFrom (some .left) dL = true := by
        rw [hR1_eq] at hbr1
        simp [branchReducedFrom, hR1'_ne] at hbr1
        exact hbr1.1.2
      have hpbdL_ne : planeReflect (binaryReflect dL) ≠ .nil := by
        rw [ne_eq, planeReflect_eq_nil_iff, binaryReflect_eq_nil_iff]; exact hdL_ne
      cases hpbdL : planeReflect (binaryReflect dL) with
      | nil => exact absurd hpbdL hpbdL_ne
      | node u'' a b' =>
        rw [hR1_eq, hR2_eq] at hcomm
        simp [binaryReflect, planeReflect, hpbdL, forestAppend] at hcomm
        rcases hcomm with ⟨ha, hbeL⟩
        have hdR_nil : dR = .nil := by
          by_contra hdR_ne
          have hle := planeReflect_last_le hdR_ne hpd
          have hsz_dL : btSize dL = 1 + btSize a + btSize b' := by
            have h1 := congrArg btSize hpbdL
            rw [btSize_planeReflect, btSize_binaryReflect, btSize] at h1
            exact h1
          have hsz_a : btSize a = btSize eR + 1 + btSize c := by
            rw [ha, btSize_binaryReflect, hR2'_def, btSize_forestAppend, btSize]
            simp [btSize]
            omega
          omega
        subst hdR_nil
        simp [planeReflect, forestAppend] at hpd
        rcases hpd with ⟨heL, heR⟩
        subst heL
        subst heR
        have hBR1' : binaryReflect R1' = symmetryTree (2 * k + 1) := by
          simp [hR1'_def, forestAppend, symmetryTree, hc_def]
        have hBR2' : binaryReflect R2' = symmetryTree (2 * k + 1) := by
          simp [hR2'_def, forestAppend, symmetryTree, hc_def]
        rw [hBR2'] at ha
        rw [hBR1'] at hbeL
        subst ha
        have hdL_eq : dL = leftAppend (symmetryTree (2 * k + 2))
            (binaryReflect (planeReflect b')) := by
          have h1 := congrArg planeReflect hpbdL
          simp [planeReflect_invol, planeReflect] at h1
          have h2 := congrArg binaryReflect h1
          simp [binaryReflect_invol, binaryReflect_forestAppend] at h2
          simpa [symmetryTree] using h2
        have hpdL_eq : planeReflect dL = leftAppend (symmetryTree (2 * k + 2))
            (binaryReflect b') := by
          have h1 := congrArg binaryReflect hbeL
          simp [binaryReflect_invol, binaryReflect_forestAppend] at h1
          simpa [symmetryTree] using h1.symm
        cases hb' : b' with
        | nil =>
          right; left
          rw [hb'] at hdL_eq hpdL_eq
          simp [planeReflect, binaryReflect, leftAppend] at hdL_eq hpdL_eq
          rw [hdL_eq] at hpdL_eq
          exact ⟨by rw [hdL_eq], hpdL_eq⟩
        | node ub' b'L b'R =>
          right; right
          have hbb'_ne : binaryReflect (.node () b'L b'R) ≠ .nil := by
            rw [ne_eq, binaryReflect_eq_nil_iff]; simp
          have hbpb'_ne : binaryReflect (planeReflect (.node () b'L b'R)) ≠ .nil := by
            rw [ne_eq, binaryReflect_eq_nil_iff, planeReflect_eq_nil_iff]; simp
          cases hB1 : binaryReflect (.node () b'L b'R) with
          | nil => exact absurd hB1 hbb'_ne
          | node u1 L1 K1 =>
            cases hB2 : binaryReflect (planeReflect (.node () b'L b'R)) with
            | nil => exact absurd hB2 hbpb'_ne
            | node u2 L2 K2 =>
              rw [hb', hB2] at hdL_eq
              rw [hb', hB1] at hpdL_eq
              simp [leftAppend] at hdL_eq hpdL_eq
              have hsym_ne : symmetryTree (2 * k + 2) ≠ .nil :=
                symmetryTree_ne_nil (by omega)
              have hbr_pdL : branchReducedFrom (some .left) (planeReflect dL) = true := by
                rwa [br_left_planeReflect]
              have hK2_ne : K2 ≠ .nil := by
                rw [hdL_eq] at hbr_dL
                have hne := leftAppend_ne_nil_of_left (t := L2) hsym_ne
                simp [branchReducedFrom, hne] at hbr_dL
                exact hbr_dL.1.1
              have hK1_ne : K1 ≠ .nil := by
                rw [hpdL_eq] at hbr_pdL
                have hne := leftAppend_ne_nil_of_left (t := L1) hsym_ne
                simp [branchReducedFrom, hne] at hbr_pdL
                exact hbr_pdL.1.1
              have hK1_ge : 1 + (2 * k + 2) + btSize L2 ≤ btSize K1 := by
                have hpr_eq : planeReflect (.node () (leftAppend (symmetryTree (2 * k + 2)) L2) K2) =
                    .node () (leftAppend (symmetryTree (2 * k + 2)) L1) K1 := by
                  rw [← hdL_eq, hpdL_eq]
                have h1 := planeReflect_last_le hK2_ne hpr_eq
                rw [btSize_leftAppend, btSize_symmetryTree] at h1
                omega
              have hK2_ge : 1 + (2 * k + 2) + btSize L1 ≤ btSize K2 := by
                have hpr_eq : planeReflect (.node () (leftAppend (symmetryTree (2 * k + 2)) L1) K1) =
                    .node () (leftAppend (symmetryTree (2 * k + 2)) L2) K2 := by
                  rw [← hpdL_eq, planeReflect_invol, hdL_eq]
                have h1 := planeReflect_last_le hK1_ne hpr_eq
                rw [btSize_leftAppend, btSize_symmetryTree] at h1
                omega
              have hb1_eq : BinaryTree.node () b'L b'R =
                  .node () (binaryReflect K1) (binaryReflect L1) := by
                have h1 := congrArg binaryReflect hB1
                simpa [binaryReflect_invol, binaryReflect] using h1
              have hb2_eq : planeReflect (.node () b'L b'R) =
                  .node () (binaryReflect K2) (binaryReflect L2) := by
                have h1 := congrArg binaryReflect hB2
                simpa [binaryReflect_invol, binaryReflect] using h1
              have hL1_nil : L1 = .nil := by
                by_contra hL1_ne
                have hBL1_ne : binaryReflect L1 ≠ .nil := by
                  rw [ne_eq, binaryReflect_eq_nil_iff]
                  exact hL1_ne
                have hpr_eq : planeReflect (.node () (binaryReflect K1) (binaryReflect L1)) =
                    .node () (binaryReflect K2) (binaryReflect L2) := by
                  rw [← hb1_eq, hb2_eq]
                have h1 := planeReflect_last_le hBL1_ne hpr_eq
                rw [btSize_binaryReflect, btSize_binaryReflect] at h1
                omega
              have hL2_nil : L2 = .nil := by
                by_contra hL2_ne
                have hBL2_ne : binaryReflect L2 ≠ .nil := by
                  rw [ne_eq, binaryReflect_eq_nil_iff]
                  exact hL2_ne
                have hpr_eq : planeReflect (.node () (binaryReflect K2) (binaryReflect L2)) =
                    .node () (binaryReflect K1) (binaryReflect L1) := by
                  rw [← hb2_eq, planeReflect_invol, hb1_eq]
                have h1 := planeReflect_last_le hBL2_ne hpr_eq
                rw [btSize_binaryReflect, btSize_binaryReflect] at h1
                omega
              subst hL1_nil
              subst hL2_nil
              simp [leftAppend] at hdL_eq hpdL_eq
              rw [binaryReflect] at hb1_eq hb2_eq
              have hPK1_eq : planeReflect (binaryReflect K1) = binaryReflect K2 := by
                have h1 := congrArg planeReflect hb1_eq
                rw [hb2_eq] at h1
                simp [planeReflect, forestAppend] at h1
                exact h1.symm
              have hPK2_ne : planeReflect K2 ≠ .nil := by
                rw [ne_eq, planeReflect_eq_nil_iff]
                exact hK2_ne
              cases hPK2 : planeReflect K2 with
              | nil => exact absurd hPK2 hPK2_ne
              | node uk2 c' d' =>
                have hpdL_from_dL : planeReflect dL =
                    forestAppend (planeReflect K2)
                      (.node () (planeReflect (symmetryTree (2 * k + 2))) .nil) := by
                  rw [hdL_eq, planeReflect]
                rw [hpdL_eq, hPK2, forestAppend] at hpdL_from_dL
                simp at hpdL_from_dL
                rcases hpdL_from_dL with ⟨hc', hK1_eq⟩
                subst hc'
                have hK2_eq : K2 = forestAppend (planeReflect d')
                    (.node () (planeReflect (symmetryTree (2 * k + 2))) .nil) := by
                  have h1 := congrArg planeReflect hPK2
                  simpa [planeReflect_invol, planeReflect] using h1
                have hbr_K2 : branchReducedFrom (some .right) K2 = true := by
                  rw [hdL_eq] at hbr_dL
                  simp [branchReducedFrom, hK2_ne] at hbr_dL
                  exact hbr_dL.2
                have hps : PairStep (k + 1) d' := by
                  have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
                  refine ⟨?_, ?_⟩
                  · simpa [h2k2, ← hK1_eq, ← hK2_eq] using hPK1_eq
                  · simpa [h2k2, ← hK2_eq] using hbr_K2
                refine ⟨d', ?_, hps, ?_⟩
                · have hsz_K2 : btSize K2 = btSize d' + 1 + (2 * k + 2) := by
                    rw [hK2_eq, btSize_forestAppend, btSize_planeReflect, btSize,
                      btSize_planeReflect, btSize_symmetryTree]
                    simp [btSize]
                    omega
                  have hsz_dL : btSize dL = 1 + (2 * k + 2) + btSize K2 := by
                    rw [hdL_eq, btSize, btSize_symmetryTree]
                  simp [btSize]
                  omega
                · rw [hdL_eq, hK2_eq]

lemma pairStep_ge_two_false
    (hsym : ∀ n : ℕ, planeReflect (symmetryTree n) = symmetryTree n →
      n ∈ ({0, 1, 2, 4} : Finset ℕ)) :
    ∀ m k (d : BT), btSize d ≤ m → 2 ≤ k → ¬ PairStep k d := by
  intro m
  induction m with
  | zero =>
    intro k d hd hk hps
    have hnil : d = .nil := btSize_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    rcases pairStep_elim hps with ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, _, _, h3⟩
    · have hmem := hsym _ h1
      simp at hmem
      omega
    · rw [hnil] at h2; cases h2
    · rw [hnil] at h3; cases h3
  | succ m ih =>
    intro k d hd hk hps
    rcases pairStep_elim hps with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨d', hlt, hps', _⟩
    · have hmem := hsym _ h1
      simp at hmem
      omega
    · have hmem := hsym _ h2
      simp at hmem
      omega
    · exact ih (k + 1) d' (by omega) (by omega) hps'

def t2 : BT := .node () .nil (.node () .nil .nil)

def t5 : BT := .node () .nil (.node () (symmetryTree 2) (.node () .nil .nil))

def t14 : BT :=
  .node () .nil (.node ()
    (.node () (symmetryTree 2) (.node () (symmetryTree 4) (.node () (symmetryTree 2) .nil)))
    (.node () .nil .nil))

lemma pairStep_zero_cases
    (hsym : ∀ n : ℕ, planeReflect (symmetryTree n) = symmetryTree n →
      n ∈ ({0, 1, 2, 4} : Finset ℕ))
    {d : BT} (h : PairStep 0 d) :
    forestAppend (planeReflect d) (.node () .nil .nil) =
      .node () .nil .nil ∨
    forestAppend (planeReflect d) (.node () .nil .nil) =
      .node () (symmetryTree 2) (.node () .nil .nil) ∨
    forestAppend (planeReflect d) (.node () .nil .nil) =
      .node ()
        (.node () (symmetryTree 2) (.node () (symmetryTree 4) (.node () (symmetryTree 2) .nil)))
        (.node () .nil .nil) := by
  rcases pairStep_elim h with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨d', _, hps1, hd⟩
  · left; subst hd; rfl
  · right; left; subst hd; decide
  · rcases pairStep_elim hps1 with ⟨_, h3⟩ | ⟨hd', _⟩ | ⟨d'', _, hps2, _⟩
    · exfalso
      have hmem := hsym _ h3
      simp at hmem
    · right; right
      subst hd
      subst hd'
      decide
    · exfalso
      exact pairStep_ge_two_false hsym (btSize d'') 2 d'' (le_refl _) (le_refl _) hps2

lemma contributesTwo_l_nil
    (hsym : ∀ n : ℕ, planeReflect (symmetryTree n) = symmetryTree n →
      n ∈ ({0, 1, 2, 4} : Finset ℕ))
    {r : BT} (hc : contributesTwo (.node () .nil r)) :
    BinaryTree.node () .nil r = t2 ∨
    BinaryTree.node () .nil r = t5 ∨
    BinaryTree.node () .nil r = t14 := by
  rcases hc with ⟨hbr, hne, hinv⟩
  have hr : r ≠ .nil := by
    intro hr0
    subst hr0
    exact hne (by decide)
  have hcomm := (mapM_invol_iff _).mp hinv
  rcases from_l_nil hr hbr hcomm with ⟨d, hps, hr_eq⟩
  rcases pairStep_zero_cases hsym hps with h1 | h2 | h3
  · left; rw [hr_eq, h1]; rfl
  · right; left; rw [hr_eq, h2]; rfl
  · right; right; rw [hr_eq, h3]; rfl

lemma contributesTwo_iff
    (hsym : ∀ n : ℕ, planeReflect (symmetryTree n) = symmetryTree n →
      n ∈ ({0, 1, 2, 4} : Finset ℕ))
    (t : BT) :
    contributesTwo t ↔
      t ∈ ({t2, mapM t2, t5, mapM t5, t14, mapM t14} : Finset BT) := by
  constructor
  · intro hc
    rcases hc with ⟨hbr, hne, hinv⟩
    cases t with
    | nil => exact absurd (by decide) hne
    | node u l r =>
      have hcomm := (mapM_invol_iff _).mp hinv
      by_cases hl : l = .nil
      · subst hl
        rcases contributesTwo_l_nil hsym ⟨hbr, hne, hinv⟩ with h | h | h <;>
          simp [h]
      · have hr : r = .nil := by
          by_contra hr_ne
          exact not_both_nonnil hl hr_ne hcomm
        subst hr
        have hc' : contributesTwo (mapM (.node () l .nil)) := by
          refine ⟨?_, ?_, ?_⟩
          · rw [br_none_mapM]; exact hbr
          · rw [hinv]; exact Ne.symm hne
          · rw [hinv]
        have hml_ne : mapM l ≠ .nil := by
          rw [mapM, ne_eq, planeReflect_eq_nil_iff, binaryReflect_eq_nil_iff]
          exact hl
        have hm_eq : mapM (.node () l .nil) =
            forestAppend (mapM l) (.node () .nil .nil) := by
          simp [mapM, binaryReflect, planeReflect]
        cases hml : mapM l with
        | nil => exact absurd hml hml_ne
        | node u' a b =>
          rw [hml, forestAppend] at hm_eq
          have hb_ne : forestAppend b (.node () .nil .nil) ≠ .nil :=
            forestAppend_ne_nil_of_right (by simp)
          have ha_nil : a = .nil := by
            by_contra ha_ne
            have hcomm' := (mapM_invol_iff _).mp hc'.2.2
            rw [hm_eq] at hcomm'
            exact not_both_nonnil ha_ne hb_ne hcomm'
          subst ha_nil
          rw [hm_eq] at hc'
          have hmem := contributesTwo_l_nil hsym hc'
          rw [← hm_eq] at hmem
          have hback : BinaryTree.node () l .nil = mapM (mapM (.node () l .nil)) := hinv.symm
          rcases hmem with h | h | h
          · rw [hback, h]; simp
          · rw [hback, h]; simp
          · rw [hback, h]; simp
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, by decide, by decide⟩

end OMA.P_oeis_a080968

theorem OMA.solution : type_of% @OMA.S_oeis_a080968.main := by
  intro hsym
  have hset : {t : BT | contributesTwo t} =
      ({OMA.P_oeis_a080968.t2, mapM OMA.P_oeis_a080968.t2,
        OMA.P_oeis_a080968.t5, mapM OMA.P_oeis_a080968.t5,
        OMA.P_oeis_a080968.t14, mapM OMA.P_oeis_a080968.t14} : Finset BT) := by
    ext t
    exact OMA.P_oeis_a080968.contributesTwo_iff hsym t
  rw [hset, Set.ncard_coe_finset]
  decide
