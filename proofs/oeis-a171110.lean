import OMAStatements.S_oeis_a171110

open OMA.S_oeis_a171110

namespace OMA.P_oeis_a171110

/-- A query records the count and all its inputs. -/
private inductive Query where
  | rel (r : ℕ) (s : RelativeInput)
  | irr (r d : ℕ)
  deriving DecidableEq

private def Query.value : Query → ℕ
  | .rel r s => relative r s
  | .irr r d => irreducible d r

private def Query.rank : Query → ℕ
  | .rel r _ => 2 * r
  | .irr r _ => 2 * r + 1

private def absolute (r d : ℕ) : Query := .rel r (absoluteInput d)

private def sumSome (f : α → Option ℕ) : List α → Option ℕ
  | [] => some 0
  | x :: xs => do
    let a ← f x
    let b ← sumSome f xs
    return a + b

private theorem sumSome_sound {f : α → Option ℕ} {g : α → ℕ} {xs : List α} {n : ℕ}
    (good : ∀ x ∈ xs, ∀ a, f x = some a → g x = a)
    (h : sumSome f xs = some n) : (xs.map g).sum = n := by
  induction xs generalizing n with
  | nil => simpa [sumSome] using h
  | cons x xs ih =>
    cases hx : f x with
    | none => simp [sumSome, hx] at h
    | some a =>
      cases hs : sumSome f xs with
      | none => simp [sumSome, hx, hs] at h
      | some b =>
        have ha := good x (by simp) a hx
        have hb := ih (fun y hy => good y (by simp [hy])) hs
        simp [sumSome, hx, hs] at h
        simpa [ha, hb] using h

private def predict (get : Query → Option ℕ) : Query → Option ℕ
  | .rel 0 s => some (if s.degree = 0 then 1 else 0)
  | .rel (r + 1) s =>
    if rangeOK (r + 1) s then
      sumSome (fun (m, s') => (get (.rel r s')).map (m * ·)) (relativeTerms s)
    else some 0
  | .irr r d =>
    if r = 0 then some 0
    else do
      let all ← get (absolute r d)
      let rest ← sumSome (fun (i, j) => do
        let other ← get (absolute (r - (j.val + 1)) (d - (i.val + 1)))
        if other = 0 then return 0
        let c ← get (.irr (j.val + 1) (i.val + 1))
        return choose (r - 1) j.val * c * other) (properSplits d r)
      return all - rest

private theorem predict_sound {get : Query → Option ℕ} {q : Query} {n : ℕ}
    (good : ∀ p v, p.rank < q.rank → get p = some v → p.value = v)
    (h : predict get q = some n) : q.value = n := by
  cases q with
  | rel r s =>
    cases r with
    | zero => simpa [predict, Query.value, relative] using h
    | succ r =>
      by_cases hr : rangeOK (r + 1) s = true
      · simp only [predict, hr, if_true] at h
        simp only [Query.value, relative, hr, if_true]
        apply sumSome_sound (h := h)
        intro x _ z hz
        obtain ⟨m, s'⟩ := x
        cases hs : get (.rel r s') with
        | none => simp [hs] at hz
        | some a =>
          have hv := good (.rel r s') a (by simp [Query.rank]) hs
          simp [hs] at hz
          exact (congrArg (m * ·) hv).trans hz
      · simpa [predict, Query.value, relative, hr] using h
  | irr r d =>
    by_cases hr : r = 0
    · subst r
      simpa [predict, Query.value, irreducible] using h
    · simp only [predict, hr, if_false] at h
      change irreducible d r = n
      rw [irreducible]
      simp only [hr, if_false]
      cases ha : get (absolute r d) with
      | none => simp [ha] at h
      | some all =>
        have ha' : total d r = all :=
          good (absolute r d) all (by simp [absolute, Query.rank]) ha
        rw [ha']
        let term : Fin (d - 1) × Fin (r - 1) → Option ℕ := fun (i, j) => do
          let other ← get (absolute (r - (j.val + 1)) (d - (i.val + 1)))
          if other = 0 then return 0
          let c ← get (.irr (j.val + 1) (i.val + 1))
          return choose (r - 1) j.val * c * other
        change (get (absolute r d) >>= fun a =>
          sumSome term (properSplits d r) >>= fun b => some (a - b)) = some n at h
        cases hs : sumSome term (properSplits d r) with
        | none => simp [ha, hs] at h
        | some rest =>
          have h' : all - rest = n := by simpa [ha, hs] using h
          refine Eq.trans (congrArg (all - ·) ?_) h'
          apply sumSome_sound (h := hs)
          intro x _ z hz
          obtain ⟨i, j⟩ := x
          have hj := j.isLt
          let qOther := absolute (r - (j.val + 1)) (d - (i.val + 1))
          change (get qOther >>= _) = some z at hz
          cases ho : get qOther with
          | none => simp [ho] at hz
          | some other =>
            have ho' : total (d - (i.val + 1)) (r - (j.val + 1)) = other :=
              good qOther other (by dsimp [qOther, absolute, Query.rank]; omega) ho
            simp only [ho']
            by_cases hn : other = 0
            · simpa [ho, hn] using hz
            · cases hc : get (.irr (j.val + 1) (i.val + 1)) with
              | none => simp [ho, hn, hc] at hz
              | some c =>
                have hc' : irreducible (i.val + 1) (j.val + 1) = c :=
                  good (.irr (j.val + 1) (i.val + 1)) c (by simp [Query.rank]; omega) hc
                simpa [ho, hn, hc, hc'] using hz

/-- The key orders the rows for search. The full query is checked on every hit. -/
private def contactKey (xs : Contacts) : ℕ :=
  xs.foldl (fun n x => 11 * n + x) 0

private def relativeKey (r d a b : ℕ) : ℕ :=
  2 * (((16 * r + d) * 11^10 + a) * 11^10 + b)

private def irreducibleKey (r d : ℕ) : ℕ := 2 * (16 * r + d) + 1

private def Query.key : Query → ℕ
  | .rel r s => relativeKey r s.degree (contactKey s.fixed) (contactKey s.free)
  | .irr r d => irreducibleKey r d

private inductive Table where
  | empty
  | row (key : ℕ) (q : Query) (v : ℕ) (left right : Table)

/-- Recover d contact entries from the stored base-eleven numeral. -/
private def decodeContacts : ℕ → ℕ → Contacts
  | 0, _ => []
  | d + 1, a => decodeContacts d (a / 11) ++ [a % 11]

private def relRow (r d a b v : ℕ) : Table → Table → Table :=
  .row (relativeKey r d a b) (.rel r ⟨d, decodeContacts d a, decodeContacts d b⟩) v

private def irrRow (r d v : ℕ) : Table → Table → Table :=
  .row (irreducibleKey r d) (.irr r d) v

private def Table.lookupAt (q : Query) (key : ℕ) : Table → Option ℕ
  | .empty => none
  | .row k p v l r =>
    if key < k then l.lookupAt q key
    else if k < key then r.lookupAt q key
    else if q = p then some v else none

private def Table.lookup (q : Query) (t : Table) : Option ℕ :=
  t.lookupAt q q.key

private def read (t : Table) : Query → Option ℕ
  | .rel 0 s => some (if s.degree = 0 then 1 else 0)
  | .rel (r + 1) s => if rangeOK (r + 1) s then t.lookup (.rel (r + 1) s) else some 0
  | .irr 0 _ => some 0
  | .irr (r + 1) d => t.lookup (.irr (r + 1) d)

private def Table.checked (get : Query → Option ℕ) : Table → Bool
  | .empty => true
  | .row _ q v l r => (predict get q == some v) && (l.checked get && r.checked get)

private theorem checked_lookup {t : Table} {get : Query → Option ℕ}
    (h : t.checked get = true) {q : Query} {n : ℕ} (hn : t.lookup q = some n) :
    predict get q = some n := by
  unfold Table.lookup at hn
  induction t with
  | empty => simp [Table.lookupAt] at hn
  | row key p v l r ihL ihR =>
    simp only [Table.checked, Bool.and_eq_true, beq_iff_eq] at h
    simp only [Table.lookupAt] at hn
    split at hn
    · exact ihL h.2.1 hn
    · split at hn
      · exact ihR h.2.2 hn
      · split at hn
        · have hqp : q = p := by assumption
          subst p
          simpa [Option.some.inj hn] using h.1
        · cases hn

private theorem checked_read {t : Table} (h : t.checked (read t) = true)
    {q : Query} {n : ℕ} (hn : read t q = some n) : q.value = n := by
  suffices aux : ∀ k q, q.rank = k → ∀ n, read t q = some n → q.value = n from
    aux q.rank q rfl n hn
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro q hq n hn
    have lower : ∀ p v, p.rank < q.rank → read t p = some v → p.value = v := by
      intro p v hp hv
      exact ih p.rank (hq ▸ hp) p rfl v hv
    have found (hl : t.lookup q = some n) : q.value = n :=
      predict_sound lower (checked_lookup h hl)
    cases q with
    | rel r s =>
      cases r with
      | zero => simpa [read, Query.value, relative] using hn
      | succ r =>
        by_cases hr : rangeOK (r + 1) s = true
        · exact found (by simpa [read, hr] using hn)
        · simpa [read, Query.value, relative, hr] using hn
    | irr r d =>
      cases r with
      | zero => simpa [read, Query.value, irreducible] using hn
      | succ r => exact found (by simpa [read] using hn)

/-- The rows list intermediate relative and irreducible counts for the three evaluations. -/
private def chunk0 : Table :=
  irrRow 13 4 27
    (irrRow 8 1 0
      (irrRow 4 4 0
        (irrRow 3 1 0
          (irrRow 2 1 1
          (irrRow 1 2 0
          (irrRow 1 1 0 .empty .empty)
          (irrRow 1 3 0 .empty .empty))
          (irrRow 2 3 0
          (irrRow 2 2 0 .empty .empty)
          (.empty)))
          (irrRow 4 1 0
          (irrRow 3 3 0
          (irrRow 3 2 0 .empty .empty)
          (.empty))
          (irrRow 4 3 0
          (irrRow 4 2 0 .empty .empty)
          (.empty))))
        (irrRow 6 3 0
          (irrRow 5 4 0
          (irrRow 5 2 1
          (irrRow 5 1 0 .empty .empty)
          (irrRow 5 3 0 .empty .empty))
          (irrRow 6 2 0
          (irrRow 6 1 0 .empty .empty)
          (.empty)))
          (irrRow 7 2 0
          (irrRow 7 1 0
          (irrRow 6 4 0 .empty .empty)
          (.empty))
          (irrRow 7 4 0
          (irrRow 7 3 0 .empty .empty)
          (.empty)))))
      (irrRow 11 2 0
        (irrRow 9 4 0
          (irrRow 9 1 0
          (irrRow 8 3 12
          (irrRow 8 2 0 .empty .empty)
          (irrRow 8 4 0 .empty .empty))
          (irrRow 9 3 1
          (irrRow 9 2 0 .empty .empty)
          (.empty)))
          (irrRow 10 3 0
          (irrRow 10 2 0
          (irrRow 10 1 0 .empty .empty)
          (.empty))
          (irrRow 11 1 0
          (irrRow 10 4 0 .empty .empty)
          (.empty))))
        (irrRow 12 3 0
          (irrRow 11 5 0
          (irrRow 11 4 620
          (irrRow 11 3 0 .empty .empty)
          (.empty))
          (irrRow 12 2 0
          (irrRow 12 1 0 .empty .empty)
          (.empty)))
          (irrRow 13 1 0
          (irrRow 12 5 0
          (irrRow 12 4 225 .empty .empty)
          (.empty))
          (irrRow 13 3 0
          (irrRow 13 2 0 .empty .empty)
          (.empty))))))
    (irrRow 21 6 12587820
      (irrRow 17 3 0
        (irrRow 15 3 0
          (irrRow 14 4 1
          (irrRow 14 2 0
          (irrRow 13 5 0 .empty .empty)
          (irrRow 14 3 0 .empty .empty))
          (irrRow 15 2 0
          (irrRow 14 5 87304 .empty .empty)
          (.empty)))
          (irrRow 16 3 0
          (irrRow 15 5 87192
          (irrRow 15 4 0 .empty .empty)
          (.empty))
          (irrRow 16 5 36855
          (irrRow 16 4 0 .empty .empty)
          (.empty))))
        (irrRow 19 4 0
          (irrRow 18 4 0
          (irrRow 17 5 7915
          (irrRow 17 4 0 .empty .empty)
          (irrRow 17 6 26312976 .empty .empty))
          (irrRow 18 6 57435240
          (irrRow 18 5 882 .empty .empty)
          (.empty)))
          (irrRow 20 5 1
          (irrRow 19 6 58444767
          (irrRow 19 5 48 .empty .empty)
          (.empty))
          (irrRow 21 5 0
          (irrRow 20 6 34435125 .empty .empty)
          (.empty)))))
      (relRow 1 1 1 0 1
        (irrRow 25 8 346860150644700
          (irrRow 23 7 153796445095
          (irrRow 22 7 122824720116
          (irrRow 22 6 2931600 .empty .empty)
          (irrRow 23 6 437517 .empty .empty))
          (irrRow 25 7 74677515864
          (irrRow 24 7 128618514477 .empty .empty)
          (.empty)))
          (irrRow 28 9 1301798459308709880
          (irrRow 27 8 1286155009185984
          (irrRow 26 8 800457740515775 .empty .empty)
          (.empty))
          (irrRow 31 10 6383405726993645784000
          (irrRow 29 9 5039930694167991360 .empty .empty)
          (.empty))))
        (relRow 3 2 11 11 3
          (relRow 2 2 22 0 2
          (relRow 2 2 1 0 0
          (relRow 2 1 0 1 1 .empty .empty)
          (.empty))
          (relRow 3 2 1 0 1
          (relRow 3 2 0 1 0 .empty .empty)
          (.empty)))
          (relRow 3 3 132 0 0
          (relRow 3 3 1 0 0
          (relRow 3 2 22 0 1 .empty .empty)
          (.empty))
          (relRow 4 2 0 1 2
          (relRow 3 3 363 0 6 .empty .empty)
          (.empty))))))

private def chunk1 : Table :=
  relRow 6 3 242 121 12
    (relRow 5 4 11 1331 0
      (relRow 4 4 5324 0 24
        (relRow 4 3 242 121 12
          (relRow 4 3 11 121 0
          (relRow 4 3 0 1 0
          (relRow 4 2 11 11 1 .empty .empty)
          (relRow 4 3 1 0 0 .empty .empty))
          (relRow 4 3 132 0 4
          (relRow 4 3 121 11 0 .empty .empty)
          (.empty)))
          (relRow 4 4 242 0 0
          (relRow 4 4 1 0 0
          (relRow 4 3 363 0 12 .empty .empty)
          (.empty))
          (relRow 4 4 2783 0 0
          (relRow 4 4 1342 0 0 .empty .empty)
          (.empty))))
        (relRow 5 3 121 242 15
          (relRow 5 3 1 0 7
          (relRow 5 3 0 1 0
          (relRow 5 2 0 22 1 .empty .empty)
          (relRow 5 3 0 132 0 .empty .empty))
          (relRow 5 3 121 11 10
          (relRow 5 3 11 121 10 .empty .empty)
          (.empty)))
          (relRow 5 3 363 0 10
          (relRow 5 3 242 121 20
          (relRow 5 3 132 0 8 .empty .empty)
          (.empty))
          (relRow 5 4 1 0 0
          (relRow 5 4 0 1 0 .empty .empty)
          (.empty)))))
      (relRow 5 5 17303 0 0
        (relRow 5 4 2783 0 20
          (relRow 5 4 1342 0 0
          (relRow 5 4 242 0 0
          (relRow 5 4 121 121 0 .empty .empty)
          (relRow 5 4 1331 11 0 .empty .empty))
          (relRow 5 4 2662 121 0
          (relRow 5 4 1452 1331 0 .empty .empty)
          (.empty)))
          (relRow 5 5 1 0 0
          (relRow 5 4 5324 0 120
          (relRow 5 4 3993 1331 60 .empty .empty)
          (.empty))
          (relRow 5 5 14652 0 0
          (relRow 5 5 1452 0 0 .empty .empty)
          (.empty))))
        (relRow 6 3 0 363 15
          (relRow 5 5 73205 0 120
          (relRow 5 5 45254 0 0
          (relRow 5 5 29403 0 0 .empty .empty)
          (.empty))
          (relRow 6 3 0 132 30
          (relRow 6 3 0 1 21 .empty .empty)
          (.empty)))
          (relRow 6 3 121 11 16
          (relRow 6 3 11 121 10
          (relRow 6 3 1 0 1 .empty .empty)
          (.empty))
          (relRow 6 3 132 0 1
          (relRow 6 3 121 242 21 .empty .empty)
          (.empty))))))
    (relRow 6 5 2662 14641 0
      (relRow 6 4 1452 1331 60
        (relRow 6 4 121 121 0
          (relRow 6 4 0 1342 0
          (relRow 6 4 0 1 0
          (relRow 6 3 363 0 1 .empty .empty)
          (relRow 6 4 0 242 0 .empty .empty))
          (relRow 6 4 11 1331 0
          (relRow 6 4 1 0 0 .empty .empty)
          (.empty)))
          (relRow 6 4 1331 11 0
          (relRow 6 4 242 0 20
          (relRow 6 4 121 2662 0 .empty .empty)
          (.empty))
          (relRow 6 4 1342 0 42
          (relRow 6 4 1331 1452 0 .empty .empty)
          (.empty))))
        (relRow 6 5 0 1 0
          (relRow 6 4 2783 0 116
          (relRow 6 4 2662 2662 90
          (relRow 6 4 2662 121 60 .empty .empty)
          (.empty))
          (relRow 6 4 5324 0 300
          (relRow 6 4 3993 1331 270 .empty .empty)
          (.empty)))
          (relRow 6 5 121 1331 0
          (relRow 6 5 11 14641 0
          (relRow 6 5 1 0 0 .empty .empty)
          (.empty))
          (relRow 6 5 1452 0 0
          (relRow 6 5 1331 121 0 .empty .empty)
          (.empty)))))
      (relRow 6 6 1 0 0
        (relRow 6 5 29403 0 0
          (relRow 6 5 15972 1331 0
          (relRow 6 5 14652 0 0
          (relRow 6 5 14641 11 0 .empty .empty)
          (relRow 6 5 14762 14641 0 .empty .empty))
          (relRow 6 5 29282 121 0
          (relRow 6 5 17303 0 0 .empty .empty)
          (.empty)))
          (relRow 6 5 45254 0 120
          (relRow 6 5 43923 1331 0
          (relRow 6 5 30613 14641 0 .empty .empty)
          (.empty))
          (relRow 6 5 73205 0 1200
          (relRow 6 5 58564 14641 360 .empty .empty)
          (.empty))))
        (relRow 6 6 322223 0 0
          (relRow 6 6 43923 0 0
          (relRow 6 6 14762 0 0
          (relRow 6 6 2662 0 0 .empty .empty)
          (.empty))
          (relRow 6 6 177023 0 0
          (relRow 6 6 161062 0 0 .empty .empty)
          (.empty)))
          (relRow 6 6 658845 0 0
          (relRow 6 6 484484 0 0
          (relRow 6 6 351384 0 0 .empty .empty)
          (.empty))
          (relRow 7 3 0 1 3
          (relRow 6 6 966306 0 720 .empty .empty)
          (.empty))))))

private def chunk2 : Table :=
  relRow 7 5 58564 14641 3360
    (relRow 7 5 0 1452 0
      (relRow 7 4 121 2662 105
        (relRow 7 4 0 242 0
          (relRow 7 3 121 242 12
          (relRow 7 3 11 121 1
          (relRow 7 3 0 363 21 .empty .empty)
          (relRow 7 3 121 11 2 .empty .empty))
          (relRow 7 4 0 1 0
          (relRow 7 3 242 121 1 .empty .empty)
          (.empty)))
          (relRow 7 4 1 0 138
          (relRow 7 4 0 2783 0
          (relRow 7 4 0 1342 0 .empty .empty)
          (.empty))
          (relRow 7 4 121 121 70
          (relRow 7 4 11 1331 147 .empty .empty)
          (.empty))))
        (relRow 7 4 2662 121 294
          (relRow 7 4 1331 3993 105
          (relRow 7 4 1331 11 147
          (relRow 7 4 242 0 158 .empty .empty)
          (relRow 7 4 1331 1452 210 .empty .empty))
          (relRow 7 4 1452 1331 273
          (relRow 7 4 1342 0 192 .empty .empty)
          (.empty)))
          (relRow 7 4 3993 1331 567
          (relRow 7 4 2783 0 268
          (relRow 7 4 2662 2662 357 .empty .empty)
          (.empty))
          (relRow 7 5 0 1 0
          (relRow 7 4 5324 0 426 .empty .empty)
          (.empty)))))
      (relRow 7 5 14652 0 0
        (relRow 7 5 1331 15972 0
          (relRow 7 5 121 1331 0
          (relRow 7 5 1 0 0
          (relRow 7 5 0 14652 0 .empty .empty)
          (relRow 7 5 11 14641 0 .empty .empty))
          (relRow 7 5 1331 121 0
          (relRow 7 5 121 29282 0 .empty .empty)
          (.empty)))
          (relRow 7 5 14641 11 0
          (relRow 7 5 2662 14641 0
          (relRow 7 5 1452 0 0 .empty .empty)
          (.empty))
          (relRow 7 5 14641 14762 0
          (relRow 7 5 14641 2662 0 .empty .empty)
          (.empty))))
        (relRow 7 5 29282 15972 0
          (relRow 7 5 15972 29282 0
          (relRow 7 5 15972 1331 0
          (relRow 7 5 14762 14641 0 .empty .empty)
          (.empty))
          (relRow 7 5 29282 121 0
          (relRow 7 5 17303 0 140 .empty .empty)
          (.empty)))
          (relRow 7 5 43923 1331 420
          (relRow 7 5 30613 14641 420
          (relRow 7 5 29403 0 294 .empty .empty)
          (.empty))
          (relRow 7 5 45254 0 1428
          (relRow 7 5 43923 29282 630 .empty .empty)
          (.empty))))))
    (relRow 7 6 483153 1331 0
      (relRow 7 6 161051 11 0
        (relRow 7 6 2662 0 0
          (relRow 7 6 11 161051 0
          (relRow 7 6 0 1 0
          (relRow 7 5 73205 0 6300 .empty .empty)
          (relRow 7 6 1 0 0 .empty .empty))
          (relRow 7 6 1331 1331 0
          (relRow 7 6 121 14641 0 .empty .empty)
          (.empty)))
          (relRow 7 6 15972 161051 0
          (relRow 7 6 14762 0 0
          (relRow 7 6 14641 121 0 .empty .empty)
          (.empty))
          (relRow 7 6 43923 0 0
          (relRow 7 6 29282 14641 0 .empty .empty)
          (.empty))))
        (relRow 7 6 190333 161051 0
          (relRow 7 6 162382 14641 0
          (relRow 7 6 161172 161051 0
          (relRow 7 6 161062 0 0 .empty .empty)
          (.empty))
          (relRow 7 6 177023 0 0
          (relRow 7 6 175692 1331 0 .empty .empty)
          (.empty)))
          (relRow 7 6 323433 161051 0
          (relRow 7 6 322223 0 0
          (relRow 7 6 322102 121 0 .empty .empty)
          (.empty))
          (relRow 7 6 351384 0 0
          (relRow 7 6 336743 14641 0 .empty .empty)
          (.empty)))))
      (relRow 7 7 1933943 0 0
        (relRow 7 7 1 0 0
          (relRow 7 6 658845 0 840
          (relRow 7 6 497794 161051 0
          (relRow 7 6 484484 0 0 .empty .empty)
          (relRow 7 6 644204 14641 0 .empty .empty))
          (relRow 7 6 966306 0 12600
          (relRow 7 6 805255 161051 2520 .empty .empty)
          (.empty)))
          (relRow 7 7 336743 0 0
          (relRow 7 7 161172 0 0
          (relRow 7 7 15972 0 0 .empty .empty)
          (.empty))
          (relRow 7 7 1800843 0 0
          (relRow 7 7 1771572 0 0 .empty .empty)
          (.empty))))
        (relRow 7 7 7100885 0 0
          (relRow 7 7 3718814 0 0
          (relRow 7 7 3543243 0 0
          (relRow 7 7 2254714 0 0 .empty .empty)
          (.empty))
          (relRow 7 7 5636785 0 0
          (relRow 7 7 5316014 0 0 .empty .empty)
          (.empty)))
          (relRow 8 3 0 132 4
          (relRow 7 7 12400927 0 5040
          (relRow 7 7 9018856 0 0 .empty .empty)
          (.empty))
          (relRow 8 3 121 242 1
          (relRow 8 3 0 363 12 .empty .empty)
          (.empty))))))

private def chunk3 : Table :=
  relRow 8 5 58564 14641 15792
    (relRow 8 5 11 14641 0
      (relRow 8 4 1342 0 118
        (relRow 8 4 121 121 352
          (relRow 8 4 0 5324 105
          (relRow 8 4 0 1342 588
          (relRow 8 4 0 242 140 .empty .empty)
          (relRow 8 4 0 2783 420 .empty .empty))
          (relRow 8 4 11 1331 327
          (relRow 8 4 1 0 102 .empty .empty)
          (.empty)))
          (relRow 8 4 1331 11 579
          (relRow 8 4 242 0 104
          (relRow 8 4 121 2662 336 .empty .empty)
          (.empty))
          (relRow 8 4 1331 3993 378
          (relRow 8 4 1331 1452 876 .empty .empty)
          (.empty))))
        (relRow 8 5 0 1 0
          (relRow 8 4 2783 0 136
          (relRow 8 4 2662 121 576
          (relRow 8 4 1452 1331 428 .empty .empty)
          (relRow 8 4 2662 2662 654 .empty .empty))
          (relRow 8 4 5324 0 172
          (relRow 8 4 3993 1331 636 .empty .empty)
          (.empty)))
          (relRow 8 5 0 17303 0
          (relRow 8 5 0 14652 0
          (relRow 8 5 0 1452 0 .empty .empty)
          (.empty))
          (relRow 8 5 1 0 0
          (relRow 8 5 0 29403 0 .empty .empty)
          (.empty)))))
      (relRow 8 5 14762 14641 1176
        (relRow 8 5 2662 14641 560
          (relRow 8 5 1331 15972 0
          (relRow 8 5 121 29282 0
          (relRow 8 5 121 1331 0 .empty .empty)
          (relRow 8 5 1331 121 0 .empty .empty))
          (relRow 8 5 1452 0 392
          (relRow 8 5 1331 43923 0 .empty .empty)
          (.empty)))
          (relRow 8 5 14641 14762 0
          (relRow 8 5 14641 2662 0
          (relRow 8 5 14641 11 0 .empty .empty)
          (.empty))
          (relRow 8 5 14652 0 1104
          (relRow 8 5 14641 30613 0 .empty .empty)
          (.empty))))
        (relRow 8 5 29282 43923 840
          (relRow 8 5 17303 0 2160
          (relRow 8 5 15972 29282 840
          (relRow 8 5 15972 1331 560 .empty .empty)
          (.empty))
          (relRow 8 5 29282 15972 1680
          (relRow 8 5 29282 121 1176 .empty .empty)
          (.empty)))
          (relRow 8 5 43923 1331 4368
          (relRow 8 5 30613 14641 4368
          (relRow 8 5 29403 0 3408 .empty .empty)
          (.empty))
          (relRow 8 5 45254 0 8168
          (relRow 8 5 43923 29282 5376 .empty .empty)
          (.empty))))))
    (relRow 8 6 161172 161051 0
      (relRow 8 6 14641 121 0
        (relRow 8 6 11 161051 0
          (relRow 8 6 0 14762 0
          (relRow 8 6 0 1 0
          (relRow 8 5 73205 0 22080 .empty .empty)
          (relRow 8 6 0 2662 0 .empty .empty))
          (relRow 8 6 1 0 0
          (relRow 8 6 0 161062 0 .empty .empty)
          (.empty)))
          (relRow 8 6 1331 1331 0
          (relRow 8 6 121 322102 0
          (relRow 8 6 121 14641 0 .empty .empty)
          (.empty))
          (relRow 8 6 2662 0 0
          (relRow 8 6 1331 175692 0 .empty .empty)
          (.empty))))
        (relRow 8 6 29282 322102 0
          (relRow 8 6 14762 0 0
          (relRow 8 6 14641 162382 0
          (relRow 8 6 14641 29282 0 .empty .empty)
          (.empty))
          (relRow 8 6 29282 14641 0
          (relRow 8 6 15972 161051 0 .empty .empty)
          (.empty)))
          (relRow 8 6 161051 15972 0
          (relRow 8 6 161051 11 0
          (relRow 8 6 43923 0 0 .empty .empty)
          (.empty))
          (relRow 8 6 161062 0 0
          (relRow 8 6 161051 161172 0 .empty .empty)
          (.empty)))))
      (relRow 8 6 336743 322102 0
        (relRow 8 6 322102 121 0
          (relRow 8 6 175692 175692 0
          (relRow 8 6 162382 322102 0
          (relRow 8 6 162382 14641 0 .empty .empty)
          (relRow 8 6 175692 1331 0 .empty .empty))
          (relRow 8 6 190333 161051 0
          (relRow 8 6 177023 0 0 .empty .empty)
          (.empty)))
          (relRow 8 6 322223 0 0
          (relRow 8 6 322102 162382 0
          (relRow 8 6 322102 29282 0 .empty .empty)
          (.empty))
          (relRow 8 6 336743 14641 0
          (relRow 8 6 323433 161051 0 .empty .empty)
          (.empty))))
        (relRow 8 6 644204 14641 3360
          (relRow 8 6 483153 175692 0
          (relRow 8 6 483153 1331 0
          (relRow 8 6 351384 0 1120 .empty .empty)
          (.empty))
          (relRow 8 6 497794 161051 3360
          (relRow 8 6 484484 0 2352 .empty .empty)
          (.empty)))
          (relRow 8 6 805255 161051 42000
          (relRow 8 6 658845 0 17472
          (relRow 8 6 644204 322102 5040 .empty .empty)
          (.empty))
          (relRow 8 7 0 1 0
          (relRow 8 6 966306 0 117600 .empty .empty)
          (.empty))))))

private def chunk4 : Table :=
  relRow 8 8 19487182 0 0
    (relRow 8 7 3543243 0 0
      (relRow 8 7 483153 1771561 0
        (relRow 8 7 161051 121 0
          (relRow 8 7 14641 1331 0
          (relRow 8 7 121 161051 0
          (relRow 8 7 11 1771561 0 .empty .empty)
          (relRow 8 7 1331 14641 0 .empty .empty))
          (relRow 8 7 29282 1771561 0
          (relRow 8 7 15972 0 0 .empty .empty)
          (.empty)))
          (relRow 8 7 175692 161051 0
          (relRow 8 7 162382 1771561 0
          (relRow 8 7 161172 0 0 .empty .empty)
          (.empty))
          (relRow 8 7 336743 0 0
          (relRow 8 7 322102 14641 0 .empty .empty)
          (.empty))))
        (relRow 8 7 1932612 1331 0
          (relRow 8 7 1772892 161051 0
          (relRow 8 7 1771572 0 0
          (relRow 8 7 1771561 11 0 .empty .empty)
          (relRow 8 7 1771682 1771561 0 .empty .empty))
          (relRow 8 7 1800843 0 0
          (relRow 8 7 1786202 14641 0 .empty .empty)
          (.empty)))
          (relRow 8 7 2093663 161051 0
          (relRow 8 7 1947253 1771561 0
          (relRow 8 7 1933943 0 0 .empty .empty)
          (.empty))
          (relRow 8 7 3543122 121 0
          (relRow 8 7 2254714 0 0 .empty .empty)
          (.empty)))))
      (relRow 8 7 7247295 1771561 0
        (relRow 8 7 5316014 0 0
          (relRow 8 7 3718814 0 0
          (relRow 8 7 3557763 161051 0
          (relRow 8 7 3544453 1771561 0 .empty .empty)
          (relRow 8 7 3704173 14641 0 .empty .empty))
          (relRow 8 7 5314683 1331 0
          (relRow 8 7 3865224 1771561 0 .empty .empty)
          (.empty)))
          (relRow 8 7 5636785 0 0
          (relRow 8 7 5475734 161051 0
          (relRow 8 7 5329324 1771561 0 .empty .empty)
          (.empty))
          (relRow 8 7 7100885 0 0
          (relRow 8 7 7086244 14641 0 .empty .empty)
          (.empty))))
        (relRow 8 8 29282 0 0
          (relRow 8 7 10629366 1771561 20160
          (relRow 8 7 9018856 0 6720
          (relRow 8 7 8857805 161051 0 .empty .empty)
          (.empty))
          (relRow 8 8 1 0 0
          (relRow 8 7 12400927 0 141120 .empty .empty)
          (.empty)))
          (relRow 8 8 2093663 0 0
          (relRow 8 8 1771682 0 0
          (relRow 8 8 162382 0 0 .empty .empty)
          (.empty))
          (relRow 8 8 7086244 0 0
          (relRow 8 8 3557763 0 0 .empty .empty)
          (.empty))))))
    (relRow 9 4 242 0 20
      (relRow 8 8 118694587 0 0
        (relRow 8 8 44289025 0 0
          (relRow 8 8 38974463 0 0
          (relRow 8 8 21260063 0 0
          (relRow 8 8 19662863 0 0 .empty .empty)
          (relRow 8 8 23191344 0 0 .empty .empty))
          (relRow 8 8 40760544 0 0
          (relRow 8 8 39296444 0 0 .empty .empty)
          (.empty)))
          (relRow 8 8 77963325 0 0
          (relRow 8 8 60394125 0 0
          (relRow 8 8 58462844 0 0 .empty .empty)
          (.empty))
          (relRow 8 8 97596906 0 0
          (relRow 8 8 81491806 0 0 .empty .empty)
          (.empty))))
        (relRow 9 4 0 2783 1548
          (relRow 9 4 0 1 408
          (relRow 9 3 0 363 1
          (relRow 8 8 155897368 0 40320 .empty .empty)
          (.empty))
          (relRow 9 4 0 1342 1560
          (relRow 9 4 0 242 704 .empty .empty)
          (.empty)))
          (relRow 9 4 11 1331 162
          (relRow 9 4 1 0 20
          (relRow 9 4 0 5324 378 .empty .empty)
          (.empty))
          (relRow 9 4 121 2662 464
          (relRow 9 4 121 121 212 .empty .empty)
          (.empty)))))
      (relRow 9 5 0 14652 0
        (relRow 9 4 2662 2662 674
          (relRow 9 4 1342 0 21
          (relRow 9 4 1331 1452 1436
          (relRow 9 4 1331 11 354 .empty .empty)
          (relRow 9 4 1331 3993 666 .empty .empty))
          (relRow 9 4 2662 121 276
          (relRow 9 4 1452 1331 182 .empty .empty)
          (.empty)))
          (relRow 9 4 5324 0 24
          (relRow 9 4 3993 1331 222
          (relRow 9 4 2783 0 22 .empty .empty)
          (.empty))
          (relRow 9 5 0 1452 0
          (relRow 9 5 0 1 0 .empty .empty)
          (.empty))))
        (relRow 9 5 121 1331 1764
          (relRow 9 5 0 45254 0
          (relRow 9 5 0 29403 0
          (relRow 9 5 0 17303 0 .empty .empty)
          (.empty))
          (relRow 9 5 11 14641 4968
          (relRow 9 5 1 0 5477 .empty .empty)
          (.empty)))
          (relRow 9 5 1331 15972 2520
          (relRow 9 5 1331 121 1764
          (relRow 9 5 121 29282 2646 .empty .empty)
          (.empty))
          (relRow 9 5 1452 0 6844
          (relRow 9 5 1331 43923 1260 .empty .empty)
          (.empty))))))

private def chunk5 : Table :=
  relRow 9 6 161172 161051 0
    (relRow 9 6 0 177023 0
      (relRow 9 5 29282 43923 6552
        (relRow 9 5 14762 14641 10485
          (relRow 9 5 14641 30613 3780
          (relRow 9 5 14641 2662 1260
          (relRow 9 5 14641 11 4968 .empty .empty)
          (relRow 9 5 14641 14762 5292 .empty .empty))
          (relRow 9 5 14652 0 9446
          (relRow 9 5 14641 58564 945 .empty .empty)
          (.empty)))
          (relRow 9 5 17303 0 12384
          (relRow 9 5 15972 29282 7308
          (relRow 9 5 15972 1331 6528 .empty .empty)
          (.empty))
          (relRow 9 5 29282 15972 15696
          (relRow 9 5 29282 121 11970 .empty .empty)
          (.empty))))
        (relRow 9 5 73205 0 50092
          (relRow 9 5 43923 29282 22626
          (relRow 9 5 30613 14641 20640
          (relRow 9 5 29403 0 15580 .empty .empty)
          (relRow 9 5 43923 1331 21672 .empty .empty))
          (relRow 9 5 58564 14641 47880
          (relRow 9 5 45254 0 25864 .empty .empty)
          (.empty)))
          (relRow 9 6 0 14762 0
          (relRow 9 6 0 2662 0
          (relRow 9 6 0 1 0 .empty .empty)
          (.empty))
          (relRow 9 6 0 161062 0
          (relRow 9 6 0 43923 0 .empty .empty)
          (.empty)))))
      (relRow 9 6 14641 336743 0
        (relRow 9 6 1331 175692 0
          (relRow 9 6 121 14641 0
          (relRow 9 6 1 0 0
          (relRow 9 6 0 322223 0 .empty .empty)
          (relRow 9 6 11 161051 0 .empty .empty))
          (relRow 9 6 1331 1331 0
          (relRow 9 6 121 322102 0 .empty .empty)
          (.empty)))
          (relRow 9 6 14641 121 0
          (relRow 9 6 2662 0 0
          (relRow 9 6 1331 483153 0 .empty .empty)
          (.empty))
          (relRow 9 6 14641 162382 0
          (relRow 9 6 14641 29282 0 .empty .empty)
          (.empty))))
        (relRow 9 6 161051 11 0
          (relRow 9 6 29282 14641 0
          (relRow 9 6 15972 161051 0
          (relRow 9 6 14762 0 0 .empty .empty)
          (.empty))
          (relRow 9 6 43923 0 1680
          (relRow 9 6 29282 322102 0 .empty .empty)
          (.empty)))
          (relRow 9 6 161051 190333 0
          (relRow 9 6 161051 161172 0
          (relRow 9 6 161051 15972 0 .empty .empty)
          (.empty))
          (relRow 9 6 161062 0 0
          (relRow 9 6 161051 323433 0 .empty .empty)
          (.empty))))))
    (relRow 9 6 805255 161051 362880
      (relRow 9 6 323433 161051 10584
        (relRow 9 6 190333 161051 5040
          (relRow 9 6 175692 175692 0
          (relRow 9 6 162382 322102 0
          (relRow 9 6 162382 14641 0 .empty .empty)
          (relRow 9 6 175692 1331 0 .empty .empty))
          (relRow 9 6 177023 0 3528
          (relRow 9 6 175692 483153 0 .empty .empty)
          (.empty)))
          (relRow 9 6 322102 162382 0
          (relRow 9 6 322102 29282 0
          (relRow 9 6 322102 121 0 .empty .empty)
          (.empty))
          (relRow 9 6 322223 0 9936
          (relRow 9 6 322102 336743 0 .empty .empty)
          (.empty))))
        (relRow 9 6 483153 483153 7560
          (relRow 9 6 351384 0 29184
          (relRow 9 6 336743 322102 7560
          (relRow 9 6 336743 14641 5040 .empty .empty)
          (.empty))
          (relRow 9 6 483153 175692 15120
          (relRow 9 6 483153 1331 10584 .empty .empty)
          (.empty)))
          (relRow 9 6 644204 14641 62496
          (relRow 9 6 497794 161051 64008
          (relRow 9 6 484484 0 51048 .empty .empty)
          (.empty))
          (relRow 9 6 658845 0 185328
          (relRow 9 6 644204 322102 78624 .empty .empty)
          (.empty)))))
      (relRow 9 7 14641 322102 0
        (relRow 9 7 11 1771561 0
          (relRow 9 7 0 161172 0
          (relRow 9 7 0 1 0
          (relRow 9 6 966306 0 767520 .empty .empty)
          (relRow 9 7 0 15972 0 .empty .empty))
          (relRow 9 7 1 0 0
          (relRow 9 7 0 1771572 0 .empty .empty)
          (.empty)))
          (relRow 9 7 1331 14641 0
          (relRow 9 7 121 3543122 0
          (relRow 9 7 121 161051 0 .empty .empty)
          (.empty))
          (relRow 9 7 14641 1331 0
          (relRow 9 7 1331 1932612 0 .empty .empty)
          (.empty))))
        (relRow 9 7 161051 1772892 0
          (relRow 9 7 29282 1771561 0
          (relRow 9 7 15972 0 0
          (relRow 9 7 14641 1786202 0 .empty .empty)
          (.empty))
          (relRow 9 7 161051 175692 0
          (relRow 9 7 161051 121 0 .empty .empty)
          (.empty)))
          (relRow 9 7 175692 161051 0
          (relRow 9 7 162382 1771561 0
          (relRow 9 7 161172 0 0 .empty .empty)
          (.empty))
          (relRow 9 7 322102 14641 0
          (relRow 9 7 175692 3543122 0 .empty .empty)
          (.empty))))))

private def chunk6 : Table :=
  relRow 9 8 1 0 0
    (relRow 9 7 3544453 1771561 0
      (relRow 9 7 1800843 0 0
        (relRow 9 7 1771572 0 0
          (relRow 9 7 1771561 29282 0
          (relRow 9 7 483153 1771561 0
          (relRow 9 7 336743 0 0 .empty .empty)
          (relRow 9 7 1771561 11 0 .empty .empty))
          (relRow 9 7 1771561 1771682 0
          (relRow 9 7 1771561 162382 0 .empty .empty)
          (.empty)))
          (relRow 9 7 1772892 3543122 0
          (relRow 9 7 1772892 161051 0
          (relRow 9 7 1771682 1771561 0 .empty .empty)
          (.empty))
          (relRow 9 7 1786202 1932612 0
          (relRow 9 7 1786202 14641 0 .empty .empty)
          (.empty))))
        (relRow 9 7 2093663 3543122 0
          (relRow 9 7 1933943 0 0
          (relRow 9 7 1932612 322102 0
          (relRow 9 7 1932612 1331 0 .empty .empty)
          (relRow 9 7 1932612 1786202 0 .empty .empty))
          (relRow 9 7 2093663 161051 0
          (relRow 9 7 1947253 1771561 0 .empty .empty)
          (.empty)))
          (relRow 9 7 3543122 175692 0
          (relRow 9 7 3543122 121 0
          (relRow 9 7 2254714 0 0 .empty .empty)
          (.empty))
          (relRow 9 7 3543243 0 0
          (relRow 9 7 3543122 1772892 0 .empty .empty)
          (.empty)))))
      (relRow 9 7 5475734 3543122 0
        (relRow 9 7 5314683 1331 0
          (relRow 9 7 3704173 1932612 0
          (relRow 9 7 3557763 3543122 0
          (relRow 9 7 3557763 161051 0 .empty .empty)
          (relRow 9 7 3704173 14641 0 .empty .empty))
          (relRow 9 7 3865224 1771561 0
          (relRow 9 7 3718814 0 0 .empty .empty)
          (.empty)))
          (relRow 9 7 5316014 0 0
          (relRow 9 7 5314683 1786202 0
          (relRow 9 7 5314683 322102 0 .empty .empty)
          (.empty))
          (relRow 9 7 5475734 161051 0
          (relRow 9 7 5329324 1771561 0 .empty .empty)
          (.empty))))
        (relRow 9 7 8857805 161051 30240
          (relRow 9 7 7086244 1932612 0
          (relRow 9 7 7086244 14641 0
          (relRow 9 7 5636785 0 10080 .empty .empty)
          (.empty))
          (relRow 9 7 7247295 1771561 30240
          (relRow 9 7 7100885 0 21168 .empty .empty)
          (.empty)))
          (relRow 9 7 10629366 1771561 544320
          (relRow 9 7 9018856 0 221760
          (relRow 9 7 8857805 3543122 45360 .empty .empty)
          (.empty))
          (relRow 9 8 0 1 0
          (relRow 9 7 12400927 0 2116800 .empty .empty)
          (.empty))))))
    (relRow 9 8 19501812 161051 0
      (relRow 9 8 1786202 1771561 0
        (relRow 9 8 162382 0 0
          (relRow 9 8 14641 14641 0
          (relRow 9 8 121 1771561 0
          (relRow 9 8 11 19487171 0 .empty .empty)
          (relRow 9 8 1331 161051 0 .empty .empty))
          (relRow 9 8 161051 1331 0
          (relRow 9 8 29282 0 0 .empty .empty)
          (.empty)))
          (relRow 9 8 1771561 121 0
          (relRow 9 8 322102 1771561 0
          (relRow 9 8 175692 19487171 0 .empty .empty)
          (.empty))
          (relRow 9 8 1772892 19487171 0
          (relRow 9 8 1771682 0 0 .empty .empty)
          (.empty))))
        (relRow 9 8 5314683 1771561 0
          (relRow 9 8 3543122 14641 0
          (relRow 9 8 2093663 0 0
          (relRow 9 8 1932612 161051 0 .empty .empty)
          (.empty))
          (relRow 9 8 3704173 19487171 0
          (relRow 9 8 3557763 0 0 .empty .empty)
          (.empty)))
          (relRow 9 8 19487182 0 0
          (relRow 9 8 19487171 11 0
          (relRow 9 8 7086244 0 0 .empty .empty)
          (.empty))
          (relRow 9 8 19488502 1771561 0
          (relRow 9 8 19487292 19487171 0 .empty .empty)
          (.empty)))))
      (relRow 9 8 38975673 19487171 0
        (relRow 9 8 21419783 1771561 0
          (relRow 9 8 21258732 1331 0
          (relRow 9 8 19662863 0 0
          (relRow 9 8 19648222 14641 0 .empty .empty)
          (relRow 9 8 19809273 19487171 0 .empty .empty))
          (relRow 9 8 21273373 19487171 0
          (relRow 9 8 21260063 0 0 .empty .empty)
          (.empty)))
          (relRow 9 8 24801854 19487171 0
          (relRow 9 8 23191344 0 0
          (relRow 9 8 23030293 161051 0 .empty .empty)
          (.empty))
          (relRow 9 8 38974463 0 0
          (relRow 9 8 38974342 121 0 .empty .empty)
          (.empty))))
        (relRow 9 8 40906954 19487171 0
          (relRow 9 8 39296444 0 0
          (relRow 9 8 39135393 161051 0
          (relRow 9 8 38988983 1771561 0 .empty .empty)
          (.empty))
          (relRow 9 8 40760544 0 0
          (relRow 9 8 40745903 14641 0 .empty .empty)
          (.empty)))
          (relRow 9 8 58461513 1331 0
          (relRow 9 8 44289025 0 0
          (relRow 9 8 42517464 1771561 0 .empty .empty)
          (.empty))
          (relRow 9 8 58476154 19487171 0
          (relRow 9 8 58462844 0 0 .empty .empty)
          (.empty))))))

private def chunk7 : Table :=
  relRow 10 5 1452 0 13652
    (relRow 10 4 242 0 1
      (relRow 9 8 118694587 0 60480
        (relRow 9 8 79720245 1771561 0
          (relRow 9 8 77948684 14641 0
          (relRow 9 8 60394125 0 0
          (relRow 9 8 60233074 161051 0 .empty .empty)
          (relRow 9 8 62004635 19487171 0 .empty .empty))
          (relRow 9 8 78109735 19487171 0
          (relRow 9 8 77963325 0 0 .empty .empty)
          (.empty)))
          (relRow 9 8 97596906 0 0
          (relRow 9 8 97435855 161051 0
          (relRow 9 8 81491806 0 0 .empty .empty)
          (.empty))
          (relRow 9 8 116923026 1771561 0
          (relRow 9 8 99207416 19487171 0 .empty .empty)
          (.empty))))
        (relRow 10 4 0 2783 2364
          (relRow 10 4 0 1 80
          (relRow 9 8 155897368 0 1693440
          (relRow 9 8 136410197 19487171 181440 .empty .empty)
          (relRow 9 9 1929229929 0 362880 .empty .empty))
          (relRow 10 4 0 1342 840
          (relRow 10 4 0 242 424 .empty .empty)
          (.empty)))
          (relRow 10 4 11 1331 24
          (relRow 10 4 1 0 1
          (relRow 10 4 0 5324 666 .empty .empty)
          (.empty))
          (relRow 10 4 121 2662 185
          (relRow 10 4 121 121 40 .empty .empty)
          (.empty)))))
      (relRow 10 5 0 14652 24840
        (relRow 10 4 2662 2662 225
          (relRow 10 4 1342 0 1
          (relRow 10 4 1331 1452 640
          (relRow 10 4 1331 11 63 .empty .empty)
          (relRow 10 4 1331 3993 675 .empty .empty))
          (relRow 10 4 2662 121 44
          (relRow 10 4 1452 1331 25 .empty .empty)
          (.empty)))
          (relRow 10 4 5324 0 1
          (relRow 10 4 3993 1331 27
          (relRow 10 4 2783 0 1 .empty .empty)
          (.empty))
          (relRow 10 5 0 1452 8820
          (relRow 10 5 0 1 27385 .empty .empty)
          (.empty))))
        (relRow 10 5 11 14641 21830
          (relRow 10 5 0 45254 6300
          (relRow 10 5 0 29403 13230
          (relRow 10 5 0 17303 6300 .empty .empty)
          (.empty))
          (relRow 10 5 1 0 12602
          (relRow 10 5 0 73205 945 .empty .empty)
          (.empty)))
          (relRow 10 5 1331 121 22092
          (relRow 10 5 121 29282 15849
          (relRow 10 5 121 1331 18052 .empty .empty)
          (.empty))
          (relRow 10 5 1331 43923 8820
          (relRow 10 5 1331 15972 24360 .empty .empty)
          (.empty))))))
    (relRow 10 6 0 43923 0
      (relRow 10 5 29282 15972 68920
        (relRow 10 5 14652 0 17222
          (relRow 10 5 14641 14762 44985
          (relRow 10 5 14641 11 38192
          (relRow 10 5 2662 14641 26624 .empty .empty)
          (relRow 10 5 14641 2662 13760 .empty .empty))
          (relRow 10 5 14641 58564 6930
          (relRow 10 5 14641 30613 31860 .empty .empty)
          (.empty)))
          (relRow 10 5 15972 29282 28466
          (relRow 10 5 15972 1331 30780
          (relRow 10 5 14762 14641 32996 .empty .empty)
          (.empty))
          (relRow 10 5 29282 121 49008
          (relRow 10 5 17303 0 19362 .empty .empty)
          (.empty))))
        (relRow 10 5 45254 0 31802
          (relRow 10 5 30613 14641 50628
          (relRow 10 5 29403 0 23232
          (relRow 10 5 29282 43923 25470 .empty .empty)
          (.empty))
          (relRow 10 5 43923 29282 61260
          (relRow 10 5 43923 1331 61228 .empty .empty)
          (.empty)))
          (relRow 10 6 0 1 0
          (relRow 10 5 73205 0 50202
          (relRow 10 5 58564 14641 90932 .empty .empty)
          (.empty))
          (relRow 10 6 0 14762 0
          (relRow 10 6 0 2662 0 .empty .empty)
          (.empty)))))
      (relRow 10 6 2662 0 12348
        (relRow 10 6 11 161051 0
          (relRow 10 6 0 351384 0
          (relRow 10 6 0 177023 0
          (relRow 10 6 0 161062 0 .empty .empty)
          (relRow 10 6 0 322223 0 .empty .empty))
          (relRow 10 6 1 0 0
          (relRow 10 6 0 484484 0 .empty .empty)
          (.empty)))
          (relRow 10 6 1331 1331 0
          (relRow 10 6 121 322102 0
          (relRow 10 6 121 14641 0 .empty .empty)
          (.empty))
          (relRow 10 6 1331 483153 0
          (relRow 10 6 1331 175692 0 .empty .empty)
          (.empty))))
        (relRow 10 6 14762 0 16560
          (relRow 10 6 14641 162382 0
          (relRow 10 6 14641 29282 0
          (relRow 10 6 14641 121 0 .empty .empty)
          (.empty))
          (relRow 10 6 14641 644204 0
          (relRow 10 6 14641 336743 0 .empty .empty)
          (.empty)))
          (relRow 10 6 29282 322102 12600
          (relRow 10 6 29282 14641 8400
          (relRow 10 6 15972 161051 17640 .empty .empty)
          (.empty))
          (relRow 10 6 161051 11 0
          (relRow 10 6 43923 0 56880 .empty .empty)
          (.empty))))))

private def chunk8 : Table :=
  relRow 10 7 14641 1786202 0
    (relRow 10 6 483153 483153 109620
      (relRow 10 6 190333 161051 118200
        (relRow 10 6 162382 14641 17640
          (relRow 10 6 161051 497794 0
          (relRow 10 6 161051 190333 0
          (relRow 10 6 161051 161172 0 .empty .empty)
          (relRow 10 6 161051 323433 0 .empty .empty))
          (relRow 10 6 161172 161051 49680
          (relRow 10 6 161062 0 54770 .empty .empty)
          (.empty)))
          (relRow 10 6 175692 175692 25200
          (relRow 10 6 175692 1331 17640
          (relRow 10 6 162382 322102 26460 .empty .empty)
          (.empty))
          (relRow 10 6 177023 0 104752
          (relRow 10 6 175692 483153 12600 .empty .empty)
          (.empty))))
        (relRow 10 6 323433 161051 197910
          (relRow 10 6 322102 336743 37800
          (relRow 10 6 322102 29282 12600
          (relRow 10 6 322102 121 49680 .empty .empty)
          (relRow 10 6 322102 162382 52920 .empty .empty))
          (relRow 10 6 322223 0 196300
          (relRow 10 6 322102 644204 9450 .empty .empty)
          (.empty)))
          (relRow 10 6 351384 0 350496
          (relRow 10 6 336743 322102 128520
          (relRow 10 6 336743 14641 107280 .empty .empty)
          (.empty))
          (relRow 10 6 483153 175692 260280
          (relRow 10 6 483153 1331 204930 .empty .empty)
          (.empty)))))
      (relRow 10 7 0 1800843 0
        (relRow 10 6 966306 0 3741720
          (relRow 10 6 644204 322102 624240
          (relRow 10 6 497794 161051 602640
          (relRow 10 6 484484 0 519780 .empty .empty)
          (relRow 10 6 644204 14641 586800 .empty .empty))
          (relRow 10 6 805255 161051 2143800
          (relRow 10 6 658845 0 1272400 .empty .empty)
          (.empty)))
          (relRow 10 7 0 161172 0
          (relRow 10 7 0 15972 0
          (relRow 10 7 0 1 0 .empty .empty)
          (.empty))
          (relRow 10 7 0 1771572 0
          (relRow 10 7 0 336743 0 .empty .empty)
          (.empty))))
        (relRow 10 7 121 3543122 0
          (relRow 10 7 1 0 0
          (relRow 10 7 0 3543243 0
          (relRow 10 7 0 1933943 0 .empty .empty)
          (.empty))
          (relRow 10 7 121 161051 0
          (relRow 10 7 11 1771561 0 .empty .empty)
          (.empty)))
          (relRow 10 7 1331 5314683 0
          (relRow 10 7 1331 1932612 0
          (relRow 10 7 1331 14641 0 .empty .empty)
          (.empty))
          (relRow 10 7 14641 322102 0
          (relRow 10 7 14641 1331 0 .empty .empty)
          (.empty))))))
    (relRow 10 7 1771572 0 0
      (relRow 10 7 322102 14641 0
        (relRow 10 7 161051 2093663 0
          (relRow 10 7 161051 121 0
          (relRow 10 7 15972 0 0
          (relRow 10 7 14641 3704173 0 .empty .empty)
          (relRow 10 7 29282 1771561 0 .empty .empty))
          (relRow 10 7 161051 1772892 0
          (relRow 10 7 161051 175692 0 .empty .empty)
          (.empty)))
          (relRow 10 7 162382 1771561 0
          (relRow 10 7 161172 0 0
          (relRow 10 7 161051 3557763 0 .empty .empty)
          (.empty))
          (relRow 10 7 175692 3543122 0
          (relRow 10 7 175692 161051 0 .empty .empty)
          (.empty))))
        (relRow 10 7 1771561 29282 0
          (relRow 10 7 336743 0 0
          (relRow 10 7 322102 5314683 0
          (relRow 10 7 322102 1932612 0 .empty .empty)
          (.empty))
          (relRow 10 7 1771561 11 0
          (relRow 10 7 483153 1771561 0 .empty .empty)
          (.empty)))
          (relRow 10 7 1771561 1771682 0
          (relRow 10 7 1771561 483153 0
          (relRow 10 7 1771561 162382 0 .empty .empty)
          (.empty))
          (relRow 10 7 1771561 3544453 0
          (relRow 10 7 1771561 1947253 0 .empty .empty)
          (.empty)))))
      (relRow 10 7 1947253 1771561 0
        (relRow 10 7 1800843 0 0
          (relRow 10 7 1786202 14641 0
          (relRow 10 7 1772892 161051 0
          (relRow 10 7 1771682 1771561 0 .empty .empty)
          (relRow 10 7 1772892 3543122 0 .empty .empty))
          (relRow 10 7 1786202 5314683 0
          (relRow 10 7 1786202 1932612 0 .empty .empty)
          (.empty)))
          (relRow 10 7 1932612 1786202 0
          (relRow 10 7 1932612 322102 0
          (relRow 10 7 1932612 1331 0 .empty .empty)
          (.empty))
          (relRow 10 7 1933943 0 0
          (relRow 10 7 1932612 3704173 0 .empty .empty)
          (.empty))))
        (relRow 10 7 3543122 1772892 0
          (relRow 10 7 2254714 0 16800
          (relRow 10 7 2093663 3543122 0
          (relRow 10 7 2093663 161051 0 .empty .empty)
          (.empty))
          (relRow 10 7 3543122 175692 0
          (relRow 10 7 3543122 121 0 .empty .empty)
          (.empty)))
          (relRow 10 7 3543243 0 0
          (relRow 10 7 3543122 3557763 0
          (relRow 10 7 3543122 2093663 0 .empty .empty)
          (.empty))
          (relRow 10 7 3557763 161051 0
          (relRow 10 7 3544453 1771561 0 .empty .empty)
          (.empty))))))

private def chunk9 : Table :=
  relRow 10 8 1771682 0 0
    (relRow 10 8 0 29282 0
      (relRow 10 7 5475734 3543122 75600
        (relRow 10 7 5314683 322102 0
          (relRow 10 7 3718814 0 35280
          (relRow 10 7 3704173 1932612 0
          (relRow 10 7 3704173 14641 0 .empty .empty)
          (relRow 10 7 3704173 5314683 0 .empty .empty))
          (relRow 10 7 5314683 1331 0
          (relRow 10 7 3865224 1771561 50400 .empty .empty)
          (.empty)))
          (relRow 10 7 5316014 0 99360
          (relRow 10 7 5314683 3704173 0
          (relRow 10 7 5314683 1786202 0 .empty .empty)
          (.empty))
          (relRow 10 7 5475734 161051 50400
          (relRow 10 7 5329324 1771561 105840 .empty .empty)
          (.empty))))
        (relRow 10 7 8857805 161051 907200
          (relRow 10 7 7086244 5314683 75600
          (relRow 10 7 7086244 14641 105840
          (relRow 10 7 5636785 0 406080 .empty .empty)
          (relRow 10 7 7086244 1932612 151200 .empty .empty))
          (relRow 10 7 7247295 1771561 937440
          (relRow 10 7 7100885 0 749520 .empty .empty)
          (.empty)))
          (relRow 10 7 10629366 1771561 7711200
          (relRow 10 7 9018856 0 3819600
          (relRow 10 7 8857805 3543122 1164240 .empty .empty)
          (.empty))
          (relRow 10 8 0 1 0
          (relRow 10 7 12400927 0 22554000 .empty .empty)
          (.empty)))))
      (relRow 10 8 29282 0 0
        (relRow 10 8 121 38974342 0
          (relRow 10 8 1 0 0
          (relRow 10 8 0 1771682 0
          (relRow 10 8 0 162382 0 .empty .empty)
          (relRow 10 8 0 19487182 0 .empty .empty))
          (relRow 10 8 121 1771561 0
          (relRow 10 8 11 19487171 0 .empty .empty)
          (.empty)))
          (relRow 10 8 14641 14641 0
          (relRow 10 8 1331 21258732 0
          (relRow 10 8 1331 161051 0 .empty .empty)
          (.empty))
          (relRow 10 8 14641 19648222 0
          (relRow 10 8 14641 3543122 0 .empty .empty)
          (.empty))))
        (relRow 10 8 322102 1771561 0
          (relRow 10 8 161051 19501812 0
          (relRow 10 8 161051 1932612 0
          (relRow 10 8 161051 1331 0 .empty .empty)
          (.empty))
          (relRow 10 8 175692 19487171 0
          (relRow 10 8 162382 0 0 .empty .empty)
          (.empty)))
          (relRow 10 8 1771561 322102 0
          (relRow 10 8 1771561 121 0
          (relRow 10 8 322102 38974342 0 .empty .empty)
          (.empty))
          (relRow 10 8 1771561 19488502 0
          (relRow 10 8 1771561 1786202 0 .empty .empty)
          (.empty))))))
    (relRow 10 8 19648222 14641 0
      (relRow 10 8 5314683 38974342 0
        (relRow 10 8 3543122 14641 0
          (relRow 10 8 1932612 161051 0
          (relRow 10 8 1786202 1771561 0
          (relRow 10 8 1772892 19487171 0 .empty .empty)
          (relRow 10 8 1786202 38974342 0 .empty .empty))
          (relRow 10 8 2093663 0 0
          (relRow 10 8 1932612 21258732 0 .empty .empty)
          (.empty)))
          (relRow 10 8 3557763 0 0
          (relRow 10 8 3543122 19648222 0
          (relRow 10 8 3543122 3543122 0 .empty .empty)
          (.empty))
          (relRow 10 8 5314683 1771561 0
          (relRow 10 8 3704173 19487171 0 .empty .empty)
          (.empty))))
        (relRow 10 8 19487182 0 0
          (relRow 10 8 19487171 175692 0
          (relRow 10 8 19487171 11 0
          (relRow 10 8 7086244 0 0 .empty .empty)
          (.empty))
          (relRow 10 8 19487171 19487292 0
          (relRow 10 8 19487171 1772892 0 .empty .empty)
          (.empty)))
          (relRow 10 8 19488502 38974342 0
          (relRow 10 8 19488502 1771561 0
          (relRow 10 8 19487292 19487171 0 .empty .empty)
          (.empty))
          (relRow 10 8 19501812 21258732 0
          (relRow 10 8 19501812 161051 0 .empty .empty)
          (.empty)))))
      (relRow 10 8 23030293 21258732 0
        (relRow 10 8 21258732 19501812 0
          (relRow 10 8 19809273 19487171 0
          (relRow 10 8 19648222 19648222 0
          (relRow 10 8 19648222 3543122 0 .empty .empty)
          (relRow 10 8 19662863 0 0 .empty .empty))
          (relRow 10 8 21258732 1932612 0
          (relRow 10 8 21258732 1331 0 .empty .empty)
          (.empty)))
          (relRow 10 8 21419783 1771561 0
          (relRow 10 8 21273373 19487171 0
          (relRow 10 8 21260063 0 0 .empty .empty)
          (.empty))
          (relRow 10 8 23030293 161051 0
          (relRow 10 8 21419783 38974342 0 .empty .empty)
          (.empty))))
        (relRow 10 8 38974342 19488502 0
          (relRow 10 8 38974342 121 0
          (relRow 10 8 24801854 19487171 0
          (relRow 10 8 23191344 0 0 .empty .empty)
          (.empty))
          (relRow 10 8 38974342 1786202 0
          (relRow 10 8 38974342 322102 0 .empty .empty)
          (.empty)))
          (relRow 10 8 38988983 1771561 0
          (relRow 10 8 38975673 19487171 0
          (relRow 10 8 38974463 0 0 .empty .empty)
          (.empty))
          (relRow 10 8 39135393 161051 0
          (relRow 10 8 38988983 38974342 0 .empty .empty)
          (.empty))))))

private def chunk10 : Table :=
  relRow 11 4 1452 1331 1
    (relRow 10 8 79720245 1771561 0
      (relRow 10 8 58462844 0 0
        (relRow 10 8 42517464 1771561 0
          (relRow 10 8 40745903 19648222 0
          (relRow 10 8 40745903 14641 0
          (relRow 10 8 39296444 0 0 .empty .empty)
          (relRow 10 8 40745903 3543122 0 .empty .empty))
          (relRow 10 8 40906954 19487171 0
          (relRow 10 8 40760544 0 0 .empty .empty)
          (.empty)))
          (relRow 10 8 58461513 1331 0
          (relRow 10 8 44289025 0 0
          (relRow 10 8 42517464 38974342 0 .empty .empty)
          (.empty))
          (relRow 10 8 58461513 19501812 0
          (relRow 10 8 58461513 1932612 0 .empty .empty)
          (.empty))))
        (relRow 10 8 62004635 19487171 0
          (relRow 10 8 60233074 161051 0
          (relRow 10 8 58622564 1771561 0
          (relRow 10 8 58476154 19487171 0 .empty .empty)
          (relRow 10 8 58622564 38974342 0 .empty .empty))
          (relRow 10 8 60394125 0 0
          (relRow 10 8 60233074 21258732 0 .empty .empty)
          (.empty)))
          (relRow 10 8 77948684 19648222 0
          (relRow 10 8 77948684 3543122 0
          (relRow 10 8 77948684 14641 0 .empty .empty)
          (.empty))
          (relRow 10 8 78109735 19487171 0
          (relRow 10 8 77963325 0 0 .empty .empty)
          (.empty)))))
      (relRow 10 9 1929229929 0 21772800
        (relRow 10 8 116923026 1771561 302400
          (relRow 10 8 97435855 21258732 0
          (relRow 10 8 81491806 0 100800
          (relRow 10 8 79720245 38974342 0 .empty .empty)
          (relRow 10 8 97435855 161051 0 .empty .empty))
          (relRow 10 8 99207416 19487171 302400
          (relRow 10 8 97596906 0 211680 .empty .empty)
          (.empty)))
          (relRow 10 8 136410197 19487171 7408800
          (relRow 10 8 118694587 0 2963520
          (relRow 10 8 116923026 38974342 453600 .empty .empty)
          (.empty))
          (relRow 10 9 1714871048 214358881 1814400
          (relRow 10 8 155897368 0 38102400 .empty .empty)
          (.empty))))
        (relRow 11 4 11 1331 1
          (relRow 11 4 0 1342 135
          (relRow 11 4 0 242 80
          (relRow 11 4 0 1 4 .empty .empty)
          (.empty))
          (relRow 11 4 0 5324 675
          (relRow 11 4 0 2783 1010 .empty .empty)
          (.empty)))
          (relRow 11 4 1331 11 3
          (relRow 11 4 121 2662 25
          (relRow 11 4 121 121 2 .empty .empty)
          (.empty))
          (relRow 11 4 1331 3993 225
          (relRow 11 4 1331 1452 94 .empty .empty)
          (.empty))))))
    (relRow 11 5 14652 0 12075
      (relRow 11 5 121 1331 31364
        (relRow 11 5 0 17303 62480
          (relRow 11 5 0 1 63010
          (relRow 11 4 2662 2662 27
          (relRow 11 4 2662 121 2 .empty .empty)
          (relRow 11 4 3993 1331 1 .empty .empty))
          (relRow 11 5 0 14652 125512
          (relRow 11 5 0 1452 98340 .empty .empty)
          (.empty)))
          (relRow 11 5 0 73205 6930
          (relRow 11 5 0 45254 49500
          (relRow 11 5 0 29403 92532 .empty .empty)
          (.empty))
          (relRow 11 5 11 14641 31862
          (relRow 11 5 1 0 9930 .empty .empty)
          (.empty))))
        (relRow 11 5 2662 14641 34742
          (relRow 11 5 1331 15972 88756
          (relRow 11 5 1331 121 41796
          (relRow 11 5 121 29282 41720 .empty .empty)
          (.empty))
          (relRow 11 5 1452 0 10219
          (relRow 11 5 1331 43923 31130 .empty .empty)
          (.empty)))
          (relRow 11 5 14641 14762 148836
          (relRow 11 5 14641 2662 61984
          (relRow 11 5 14641 11 68968 .empty .empty)
          (.empty))
          (relRow 11 5 14641 58564 26136
          (relRow 11 5 14641 30613 128216 .empty .empty)
          (.empty)))))
      (relRow 11 5 58564 14641 80870
        (relRow 11 5 29282 43923 65274
          (relRow 11 5 17303 0 12655
          (relRow 11 5 15972 1331 43464
          (relRow 11 5 14762 14641 41201 .empty .empty)
          (relRow 11 5 15972 29282 61562 .empty .empty))
          (relRow 11 5 29282 15972 168492
          (relRow 11 5 29282 121 70662 .empty .empty)
          (.empty)))
          (relRow 11 5 43923 1331 69716
          (relRow 11 5 30613 14641 53922
          (relRow 11 5 29403 0 14557 .empty .empty)
          (.empty))
          (relRow 11 5 45254 0 17671
          (relRow 11 5 43923 29282 106406 .empty .empty)
          (.empty))))
        (relRow 11 6 0 161062 0
          (relRow 11 6 0 2662 0
          (relRow 11 6 0 1 0
          (relRow 11 5 73205 0 24055 .empty .empty)
          (.empty))
          (relRow 11 6 0 43923 0
          (relRow 11 6 0 14762 0 .empty .empty)
          (.empty)))
          (relRow 11 6 0 351384 0
          (relRow 11 6 0 322223 0
          (relRow 11 6 0 177023 0 .empty .empty)
          (.empty))
          (relRow 11 6 0 658845 0
          (relRow 11 6 0 484484 0 .empty .empty)
          (.empty))))))

private def chunk11 : Table :=
  relRow 11 6 658845 0 5623988
    (relRow 11 6 161172 161051 754710
      (relRow 11 6 14762 0 513286
        (relRow 11 6 2662 0 471546
          (relRow 11 6 1331 1331 67914
          (relRow 11 6 121 14641 91080
          (relRow 11 6 11 161051 301235 .empty .empty)
          (relRow 11 6 121 322102 136620 .empty .empty))
          (relRow 11 6 1331 483153 48510
          (relRow 11 6 1331 175692 97020 .empty .empty)
          (.empty)))
          (relRow 11 6 14641 162382 97020
          (relRow 11 6 14641 29282 23100
          (relRow 11 6 14641 121 91080 .empty .empty)
          (.empty))
          (relRow 11 6 14641 644204 17325
          (relRow 11 6 14641 336743 69300 .empty .empty)
          (.empty))))
        (relRow 11 6 161051 161172 273240
          (relRow 11 6 43923 0 818960
          (relRow 11 6 29282 14641 220440
          (relRow 11 6 15972 161051 458095 .empty .empty)
          (relRow 11 6 29282 322102 258060 .empty .empty))
          (relRow 11 6 161051 15972 97020
          (relRow 11 6 161051 11 301235 .empty .empty)
          (.empty)))
          (relRow 11 6 161051 497794 69300
          (relRow 11 6 161051 323433 145530
          (relRow 11 6 161051 190333 69300 .empty .empty)
          (.empty))
          (relRow 11 6 161062 0 793655
          (relRow 11 6 161051 805255 10395 .empty .empty)
          (.empty)))))
      (relRow 11 6 322223 0 1561074
        (relRow 11 6 190333 161051 1177924
          (relRow 11 6 175692 175692 475860
          (relRow 11 6 162382 322102 405999
          (relRow 11 6 162382 14641 372416 .empty .empty)
          (relRow 11 6 175692 1331 412203 .empty .empty))
          (relRow 11 6 177023 0 1093496
          (relRow 11 6 175692 483153 187110 .empty .empty)
          (.empty)))
          (relRow 11 6 322102 162382 915090
          (relRow 11 6 322102 29282 248380
          (relRow 11 6 322102 121 886424 .empty .empty)
          (.empty))
          (relRow 11 6 322102 644204 128205
          (relRow 11 6 322102 336743 599940 .empty .empty)
          (.empty))))
        (relRow 11 6 483153 175692 2234100
          (relRow 11 6 336743 322102 1059982
          (relRow 11 6 336743 14641 1087592
          (relRow 11 6 323433 161051 1658415 .empty .empty)
          (.empty))
          (relRow 11 6 483153 1331 1872189
          (relRow 11 6 351384 0 2279140 .empty .empty)
          (.empty)))
          (relRow 11 6 497794 161051 3552340
          (relRow 11 6 484484 0 2943234
          (relRow 11 6 483153 483153 805860 .empty .empty)
          (.empty))
          (relRow 11 6 644204 322102 3355440
          (relRow 11 6 644204 14641 3608792 .empty .empty)
          (.empty))))))
    (relRow 11 7 14641 7086244 0
      (relRow 11 7 0 5316014 0
        (relRow 11 7 0 1771572 0
          (relRow 11 7 0 15972 0
          (relRow 11 6 966306 0 12842640
          (relRow 11 6 805255 161051 9261120 .empty .empty)
          (relRow 11 7 0 1 0 .empty .empty))
          (relRow 11 7 0 336743 0
          (relRow 11 7 0 161172 0 .empty .empty)
          (.empty)))
          (relRow 11 7 0 2254714 0
          (relRow 11 7 0 1933943 0
          (relRow 11 7 0 1800843 0 .empty .empty)
          (.empty))
          (relRow 11 7 0 3718814 0
          (relRow 11 7 0 3543243 0 .empty .empty)
          (.empty))))
        (relRow 11 7 1331 1932612 0
          (relRow 11 7 121 161051 0
          (relRow 11 7 11 1771561 0
          (relRow 11 7 1 0 0 .empty .empty)
          (.empty))
          (relRow 11 7 1331 14641 0
          (relRow 11 7 121 3543122 0 .empty .empty)
          (.empty)))
          (relRow 11 7 14641 322102 0
          (relRow 11 7 14641 1331 0
          (relRow 11 7 1331 5314683 0 .empty .empty)
          (.empty))
          (relRow 11 7 14641 3704173 0
          (relRow 11 7 14641 1786202 0 .empty .empty)
          (.empty)))))
      (relRow 11 7 322102 14641 0
        (relRow 11 7 161051 3557763 0
          (relRow 11 7 161051 175692 0
          (relRow 11 7 29282 1771561 0
          (relRow 11 7 15972 0 0 .empty .empty)
          (relRow 11 7 161051 121 0 .empty .empty))
          (relRow 11 7 161051 2093663 0
          (relRow 11 7 161051 1772892 0 .empty .empty)
          (.empty)))
          (relRow 11 7 162382 1771561 0
          (relRow 11 7 161172 0 0
          (relRow 11 7 161051 5475734 0 .empty .empty)
          (.empty))
          (relRow 11 7 175692 3543122 0
          (relRow 11 7 175692 161051 0 .empty .empty)
          (.empty))))
        (relRow 11 7 1771561 29282 0
          (relRow 11 7 336743 0 64680
          (relRow 11 7 322102 5314683 0
          (relRow 11 7 322102 1932612 0 .empty .empty)
          (.empty))
          (relRow 11 7 1771561 11 0
          (relRow 11 7 483153 1771561 92400 .empty .empty)
          (.empty)))
          (relRow 11 7 1771561 1771682 0
          (relRow 11 7 1771561 483153 0
          (relRow 11 7 1771561 162382 0 .empty .empty)
          (.empty))
          (relRow 11 7 1771561 3544453 0
          (relRow 11 7 1771561 1947253 0 .empty .empty)
          (.empty))))))

private def chunk12 : Table :=
  relRow 11 7 8857805 3543122 15444000
    (relRow 11 7 3543243 0 602470
      (relRow 11 7 1932612 3704173 0
        (relRow 11 7 1786202 1932612 0
          (relRow 11 7 1772892 161051 0
          (relRow 11 7 1771572 0 0
          (relRow 11 7 1771561 5329324 0 .empty .empty)
          (relRow 11 7 1771682 1771561 0 .empty .empty))
          (relRow 11 7 1786202 14641 0
          (relRow 11 7 1772892 3543122 0 .empty .empty)
          (.empty)))
          (relRow 11 7 1932612 1331 0
          (relRow 11 7 1800843 0 135828
          (relRow 11 7 1786202 5314683 0 .empty .empty)
          (.empty))
          (relRow 11 7 1932612 1786202 0
          (relRow 11 7 1932612 322102 0 .empty .empty)
          (.empty))))
        (relRow 11 7 3543122 121 0
          (relRow 11 7 2093663 161051 92400
          (relRow 11 7 1933943 0 182160
          (relRow 11 7 1932612 7086244 0 .empty .empty)
          (relRow 11 7 1947253 1771561 194040 .empty .empty))
          (relRow 11 7 2254714 0 847440
          (relRow 11 7 2093663 3543122 138600 .empty .empty)
          (.empty)))
          (relRow 11 7 3543122 2093663 0
          (relRow 11 7 3543122 1772892 0
          (relRow 11 7 3543122 175692 0 .empty .empty)
          (.empty))
          (relRow 11 7 3543122 5475734 0
          (relRow 11 7 3543122 3557763 0 .empty .empty)
          (.empty)))))
      (relRow 11 7 5314683 7086244 103950
        (relRow 11 7 3718814 0 1616384
          (relRow 11 7 3704173 14641 194040
          (relRow 11 7 3557763 161051 194040
          (relRow 11 7 3544453 1771561 546480 .empty .empty)
          (relRow 11 7 3557763 3543122 291060 .empty .empty))
          (relRow 11 7 3704173 5314683 138600
          (relRow 11 7 3704173 1932612 277200 .empty .empty)
          (.empty)))
          (relRow 11 7 5314683 322102 138600
          (relRow 11 7 5314683 1331 546480
          (relRow 11 7 3865224 1771561 1882320 .empty .empty)
          (.empty))
          (relRow 11 7 5314683 3704173 415800
          (relRow 11 7 5314683 1786202 582120 .empty .empty)
          (.empty))))
        (relRow 11 7 7086244 14641 3385800
          (relRow 11 7 5475734 161051 1734480
          (relRow 11 7 5329324 1771561 3394710
          (relRow 11 7 5316014 0 3461700 .empty .empty)
          (.empty))
          (relRow 11 7 5636785 0 8118528
          (relRow 11 7 5475734 3543122 2162160 .empty .empty)
          (.empty)))
          (relRow 11 7 7100885 0 13248840
          (relRow 11 7 7086244 5314683 1829520
          (relRow 11 7 7086244 1932612 4276800 .empty .empty)
          (.empty))
          (relRow 11 7 8857805 161051 14058000
          (relRow 11 7 7247295 1771561 14857920 .empty .empty)
          (.empty))))))
    (relRow 11 8 29282 0 0
      (relRow 11 8 0 38974463 0
        (relRow 11 8 0 1771682 0
          (relRow 11 8 0 1 0
          (relRow 11 7 10629366 1771561 76348800
          (relRow 11 7 9018856 0 44910800 .empty .empty)
          (relRow 11 7 12400927 0 188061720 .empty .empty))
          (relRow 11 8 0 162382 0
          (relRow 11 8 0 29282 0 .empty .empty)
          (.empty)))
          (relRow 11 8 0 19487182 0
          (relRow 11 8 0 3557763 0
          (relRow 11 8 0 2093663 0 .empty .empty)
          (.empty))
          (relRow 11 8 0 21260063 0
          (relRow 11 8 0 19662863 0 .empty .empty)
          (.empty))))
        (relRow 11 8 1331 21258732 0
          (relRow 11 8 121 1771561 0
          (relRow 11 8 11 19487171 0
          (relRow 11 8 1 0 0 .empty .empty)
          (.empty))
          (relRow 11 8 1331 161051 0
          (relRow 11 8 121 38974342 0 .empty .empty)
          (.empty)))
          (relRow 11 8 14641 3543122 0
          (relRow 11 8 14641 14641 0
          (relRow 11 8 1331 58461513 0 .empty .empty)
          (.empty))
          (relRow 11 8 14641 40745903 0
          (relRow 11 8 14641 19648222 0 .empty .empty)
          (.empty)))))
      (relRow 11 8 1771561 5314683 0
        (relRow 11 8 175692 19487171 0
          (relRow 11 8 161051 23030293 0
          (relRow 11 8 161051 1932612 0
          (relRow 11 8 161051 1331 0 .empty .empty)
          (relRow 11 8 161051 19501812 0 .empty .empty))
          (relRow 11 8 162382 0 0
          (relRow 11 8 161051 39135393 0 .empty .empty)
          (.empty)))
          (relRow 11 8 1771561 121 0
          (relRow 11 8 322102 38974342 0
          (relRow 11 8 322102 1771561 0 .empty .empty)
          (.empty))
          (relRow 11 8 1771561 1786202 0
          (relRow 11 8 1771561 322102 0 .empty .empty)
          (.empty))))
        (relRow 11 8 1786202 1771561 0
          (relRow 11 8 1771561 38988983 0
          (relRow 11 8 1771561 21419783 0
          (relRow 11 8 1771561 19488502 0 .empty .empty)
          (.empty))
          (relRow 11 8 1772892 19487171 0
          (relRow 11 8 1771682 0 0 .empty .empty)
          (.empty)))
          (relRow 11 8 1932612 21258732 0
          (relRow 11 8 1932612 161051 0
          (relRow 11 8 1786202 38974342 0 .empty .empty)
          (.empty))
          (relRow 11 8 2093663 0 0
          (relRow 11 8 1932612 58461513 0 .empty .empty)
          (.empty))))))

private def chunk13 : Table :=
  relRow 11 8 38974463 0 0
    (relRow 11 8 19648222 19648222 0
      (relRow 11 8 19487171 19487292 0
        (relRow 11 8 5314683 38974342 0
          (relRow 11 8 3557763 0 0
          (relRow 11 8 3543122 19648222 0
          (relRow 11 8 3543122 3543122 0 .empty .empty)
          (relRow 11 8 3543122 40745903 0 .empty .empty))
          (relRow 11 8 5314683 1771561 0
          (relRow 11 8 3704173 19487171 0 .empty .empty)
          (.empty)))
          (relRow 11 8 19487171 175692 0
          (relRow 11 8 19487171 11 0
          (relRow 11 8 7086244 0 0 .empty .empty)
          (.empty))
          (relRow 11 8 19487171 3704173 0
          (relRow 11 8 19487171 1772892 0 .empty .empty)
          (.empty))))
        (relRow 11 8 19488502 38974342 0
          (relRow 11 8 19487182 0 0
          (relRow 11 8 19487171 21273373 0
          (relRow 11 8 19487171 19809273 0 .empty .empty)
          (relRow 11 8 19487171 38975673 0 .empty .empty))
          (relRow 11 8 19488502 1771561 0
          (relRow 11 8 19487292 19487171 0 .empty .empty)
          (.empty)))
          (relRow 11 8 19501812 58461513 0
          (relRow 11 8 19501812 21258732 0
          (relRow 11 8 19501812 161051 0 .empty .empty)
          (.empty))
          (relRow 11 8 19648222 3543122 0
          (relRow 11 8 19648222 14641 0 .empty .empty)
          (.empty)))))
      (relRow 11 8 23030293 161051 0
        (relRow 11 8 21258732 23030293 0
          (relRow 11 8 21258732 1331 0
          (relRow 11 8 19662863 0 0
          (relRow 11 8 19648222 40745903 0 .empty .empty)
          (relRow 11 8 19809273 19487171 0 .empty .empty))
          (relRow 11 8 21258732 19501812 0
          (relRow 11 8 21258732 1932612 0 .empty .empty)
          (.empty)))
          (relRow 11 8 21273373 19487171 0
          (relRow 11 8 21260063 0 0
          (relRow 11 8 21258732 39135393 0 .empty .empty)
          (.empty))
          (relRow 11 8 21419783 38974342 0
          (relRow 11 8 21419783 1771561 0 .empty .empty)
          (.empty))))
        (relRow 11 8 38974342 322102 0
          (relRow 11 8 23191344 0 0
          (relRow 11 8 23030293 58461513 0
          (relRow 11 8 23030293 21258732 0 .empty .empty)
          (.empty))
          (relRow 11 8 38974342 121 0
          (relRow 11 8 24801854 19487171 0 .empty .empty)
          (.empty)))
          (relRow 11 8 38974342 19488502 0
          (relRow 11 8 38974342 5314683 0
          (relRow 11 8 38974342 1786202 0 .empty .empty)
          (.empty))
          (relRow 11 8 38974342 38988983 0
          (relRow 11 8 38974342 21419783 0 .empty .empty)
          (.empty))))))
    (relRow 11 8 58622564 38974342 0
      (relRow 11 8 40906954 19487171 0
        (relRow 11 8 39296444 0 0
          (relRow 11 8 39135393 161051 0
          (relRow 11 8 38988983 1771561 0
          (relRow 11 8 38975673 19487171 0 .empty .empty)
          (relRow 11 8 38988983 38974342 0 .empty .empty))
          (relRow 11 8 39135393 58461513 0
          (relRow 11 8 39135393 21258732 0 .empty .empty)
          (.empty)))
          (relRow 11 8 40745903 19648222 0
          (relRow 11 8 40745903 3543122 0
          (relRow 11 8 40745903 14641 0 .empty .empty)
          (.empty))
          (relRow 11 8 40760544 0 0
          (relRow 11 8 40745903 40745903 0 .empty .empty)
          (.empty))))
        (relRow 11 8 58461513 19501812 0
          (relRow 11 8 44289025 0 184800
          (relRow 11 8 42517464 38974342 0
          (relRow 11 8 42517464 1771561 0 .empty .empty)
          (.empty))
          (relRow 11 8 58461513 1932612 0
          (relRow 11 8 58461513 1331 0 .empty .empty)
          (.empty)))
          (relRow 11 8 58462844 0 0
          (relRow 11 8 58461513 39135393 0
          (relRow 11 8 58461513 23030293 0 .empty .empty)
          (.empty))
          (relRow 11 8 58622564 1771561 0
          (relRow 11 8 58476154 19487171 0 .empty .empty)
          (.empty)))))
      (relRow 11 8 79720245 38974342 831600
        (relRow 11 8 77948684 3543122 0
          (relRow 11 8 60394125 0 388080
          (relRow 11 8 60233074 21258732 0
          (relRow 11 8 60233074 161051 0 .empty .empty)
          (relRow 11 8 60233074 58461513 0 .empty .empty))
          (relRow 11 8 77948684 14641 0
          (relRow 11 8 62004635 19487171 554400 .empty .empty)
          (.empty)))
          (relRow 11 8 77963325 0 1092960
          (relRow 11 8 77948684 40745903 0
          (relRow 11 8 77948684 19648222 0 .empty .empty)
          (.empty))
          (relRow 11 8 79720245 1771561 554400
          (relRow 11 8 78109735 19487171 1164240 .empty .empty)
          (.empty))))
        (relRow 11 8 99207416 19487171 14137200
          (relRow 11 8 97435855 21258732 1663200
          (relRow 11 8 97435855 161051 1164240
          (relRow 11 8 81491806 0 5908320 .empty .empty)
          (.empty))
          (relRow 11 8 97596906 0 11262240
          (relRow 11 8 97435855 58461513 831600 .empty .empty)
          (.empty)))
          (relRow 11 8 118694587 0 76523040
          (relRow 11 8 116923026 38974342 17796240
          (relRow 11 8 116923026 1771561 13638240 .empty .empty)
          (.empty))
          (relRow 11 8 155897368 0 611835840
          (relRow 11 8 136410197 19487171 159500880 .empty .empty)
          (.empty))))))

private def chunk14 : Table :=
  relRow 12 6 0 161062 1807410
    (relRow 12 5 2662 14641 19900
      (relRow 12 5 0 14652 196416
        (relRow 12 4 121 2662 1
          (relRow 12 4 0 1342 6
          (relRow 11 9 1929229929 0 698544000
          (relRow 11 9 1714871048 214358881 106444800 .empty .empty)
          (relRow 12 4 0 242 4 .empty .empty))
          (relRow 12 4 0 5324 225
          (relRow 12 4 0 2783 144 .empty .empty)
          (.empty)))
          (relRow 12 4 2662 2662 1
          (relRow 12 4 1331 3993 27
          (relRow 12 4 1331 1452 4 .empty .empty)
          (.empty))
          (relRow 12 5 0 1452 177684
          (relRow 12 5 0 1 49650 .empty .empty)
          (.empty))))
        (relRow 12 5 121 1331 21768
          (relRow 12 5 0 73205 26136
          (relRow 12 5 0 29403 273996
          (relRow 12 5 0 17303 239496 .empty .empty)
          (relRow 12 5 0 45254 190476 .empty .empty))
          (relRow 12 5 11 14641 19220
          (relRow 12 5 1 0 3436 .empty .empty)
          (.empty)))
          (relRow 12 5 1331 15972 114968
          (relRow 12 5 1331 121 30792
          (relRow 12 5 121 29282 47271 .empty .empty)
          (.empty))
          (relRow 12 5 1452 0 3466
          (relRow 12 5 1331 43923 64262 .empty .empty)
          (.empty)))))
      (relRow 12 5 29282 43923 109556
        (relRow 12 5 14762 14641 22566
          (relRow 12 5 14641 30613 292626
          (relRow 12 5 14641 2662 87008
          (relRow 12 5 14641 11 48304 .empty .empty)
          (relRow 12 5 14641 14762 194400 .empty .empty))
          (relRow 12 5 14652 0 3858
          (relRow 12 5 14641 58564 65949 .empty .empty)
          (.empty)))
          (relRow 12 5 17303 0 3918
          (relRow 12 5 15972 29282 60692
          (relRow 12 5 15972 1331 26736 .empty .empty)
          (.empty))
          (relRow 12 5 29282 15972 179768
          (relRow 12 5 29282 121 43812 .empty .empty)
          (.empty))))
        (relRow 12 5 58564 14641 34980
          (relRow 12 5 43923 1331 36960
          (relRow 12 5 30613 14641 26648
          (relRow 12 5 29403 0 4312 .empty .empty)
          (.empty))
          (relRow 12 5 45254 0 4828
          (relRow 12 5 43923 29282 89046 .empty .empty)
          (.empty)))
          (relRow 12 6 0 2662 203742
          (relRow 12 6 0 1 2205840
          (relRow 12 5 73205 0 5866 .empty .empty)
          (.empty))
          (relRow 12 6 0 43923 46200
          (relRow 12 6 0 14762 546480 .empty .empty)
          (.empty))))))
    (relRow 12 6 161051 11 4031285
      (relRow 12 6 1331 483153 574299
        (relRow 12 6 1 0 2040584
          (relRow 12 6 0 484484 291060
          (relRow 12 6 0 322223 819720
          (relRow 12 6 0 177023 582120 .empty .empty)
          (relRow 12 6 0 351384 207900 .empty .empty))
          (relRow 12 6 0 966306 10395
          (relRow 12 6 0 658845 103950 .empty .empty)
          (.empty)))
          (relRow 12 6 121 322102 1398606
          (relRow 12 6 121 14641 1621012
          (relRow 12 6 11 161051 2432465 .empty .empty)
          (.empty))
          (relRow 12 6 1331 175692 1687026
          (relRow 12 6 1331 1331 1703850 .empty .empty)
          (.empty))))
        (relRow 12 6 14641 644204 221760
          (relRow 12 6 14641 29282 503360
          (relRow 12 6 14641 121 2178656
          (relRow 12 6 2662 0 2249480 .empty .empty)
          (.empty))
          (relRow 12 6 14641 336743 1140480
          (relRow 12 6 14641 162382 1971552 .empty .empty)
          (.empty)))
          (relRow 12 6 29282 14641 2409872
          (relRow 12 6 15972 161051 3086648
          (relRow 12 6 14762 0 2406476 .empty .empty)
          (.empty))
          (relRow 12 6 43923 0 3146900
          (relRow 12 6 29282 322102 2008600 .empty .empty)
          (.empty)))))
      (relRow 12 6 175692 483153 1363956
        (relRow 12 6 161062 0 3303398
          (relRow 12 6 161051 323433 2225619
          (relRow 12 6 161051 161172 4030776
          (relRow 12 6 161051 15972 2039994 .empty .empty)
          (relRow 12 6 161051 190333 1262580 .empty .empty))
          (relRow 12 6 161051 805255 135135
          (relRow 12 6 161051 497794 1023660 .empty .empty)
          (.empty)))
          (relRow 12 6 162382 322102 2757279
          (relRow 12 6 162382 14641 3188948
          (relRow 12 6 161172 161051 4295662 .empty .empty)
          (.empty))
          (relRow 12 6 175692 175692 4187048
          (relRow 12 6 175692 1331 3760332 .empty .empty)
          (.empty))))
        (relRow 12 6 322102 336743 4758996
          (relRow 12 6 322102 121 6507744
          (relRow 12 6 190333 161051 5804660
          (relRow 12 6 177023 0 3931856 .empty .empty)
          (.empty))
          (relRow 12 6 322102 162382 7330170
          (relRow 12 6 322102 29282 2361632 .empty .empty)
          (.empty)))
          (relRow 12 6 323433 161051 7408524
          (relRow 12 6 322223 0 5216608
          (relRow 12 6 322102 644204 892782 .empty .empty)
          (.empty))
          (relRow 12 6 336743 322102 5435068
          (relRow 12 6 336743 14641 6249200 .empty .empty)
          (.empty))))))

private def chunk15 : Table :=
  relRow 12 7 322102 5314683 277200
    (relRow 12 7 121 161051 0
      (relRow 12 7 0 161172 0
        (relRow 12 6 644204 322102 13158564
          (relRow 12 6 484484 0 8159528
          (relRow 12 6 483153 175692 12386664
          (relRow 12 6 483153 1331 9777408 .empty .empty)
          (relRow 12 6 483153 483153 4033194 .empty .empty))
          (relRow 12 6 644204 14641 14636840
          (relRow 12 6 497794 161051 13067816 .empty .empty)
          (.empty)))
          (relRow 12 6 966306 0 25045688
          (relRow 12 6 805255 161051 27661560
          (relRow 12 6 658845 0 13124012 .empty .empty)
          (.empty))
          (relRow 12 7 0 15972 0
          (relRow 12 7 0 1 0 .empty .empty)
          (.empty))))
        (relRow 12 7 0 3718814 0
          (relRow 12 7 0 1933943 0
          (relRow 12 7 0 1771572 0
          (relRow 12 7 0 336743 0 .empty .empty)
          (relRow 12 7 0 1800843 0 .empty .empty))
          (relRow 12 7 0 3543243 0
          (relRow 12 7 0 2254714 0 .empty .empty)
          (.empty)))
          (relRow 12 7 0 7100885 0
          (relRow 12 7 0 5636785 0
          (relRow 12 7 0 5316014 0 .empty .empty)
          (.empty))
          (relRow 12 7 11 1771561 0
          (relRow 12 7 1 0 0 .empty .empty)
          (.empty)))))
      (relRow 12 7 161051 175692 0
        (relRow 12 7 14641 1786202 0
          (relRow 12 7 1331 5314683 0
          (relRow 12 7 1331 14641 0
          (relRow 12 7 121 3543122 0 .empty .empty)
          (relRow 12 7 1331 1932612 0 .empty .empty))
          (relRow 12 7 14641 322102 0
          (relRow 12 7 14641 1331 0 .empty .empty)
          (.empty)))
          (relRow 12 7 15972 0 765072
          (relRow 12 7 14641 7086244 0
          (relRow 12 7 14641 3704173 0 .empty .empty)
          (.empty))
          (relRow 12 7 161051 121 0
          (relRow 12 7 29282 1771561 814968 .empty .empty)
          (.empty))))
        (relRow 12 7 161172 0 1204940
          (relRow 12 7 161051 3557763 0
          (relRow 12 7 161051 2093663 0
          (relRow 12 7 161051 1772892 0 .empty .empty)
          (.empty))
          (relRow 12 7 161051 8857805 0
          (relRow 12 7 161051 5475734 0 .empty .empty)
          (.empty)))
          (relRow 12 7 175692 3543122 582120
          (relRow 12 7 175692 161051 388080
          (relRow 12 7 162382 1771561 1092960 .empty .empty)
          (.empty))
          (relRow 12 7 322102 1932612 554400
          (relRow 12 7 322102 14641 388080 .empty .empty)
          (.empty))))))
    (relRow 12 7 1932612 7086244 207900
      (relRow 12 7 1771572 0 4411680
        (relRow 12 7 1771561 1771682 0
          (relRow 12 7 1771561 29282 0
          (relRow 12 7 483153 1771561 4308480
          (relRow 12 7 336743 0 3868832 .empty .empty)
          (relRow 12 7 1771561 11 0 .empty .empty))
          (relRow 12 7 1771561 483153 0
          (relRow 12 7 1771561 162382 0 .empty .empty)
          (.empty)))
          (relRow 12 7 1771561 3865224 0
          (relRow 12 7 1771561 3544453 0
          (relRow 12 7 1771561 1947253 0 .empty .empty)
          (.empty))
          (relRow 12 7 1771561 7247295 0
          (relRow 12 7 1771561 5329324 0 .empty .empty)
          (.empty))))
        (relRow 12 7 1786202 5314683 582120
          (relRow 12 7 1772892 3543122 1639440
          (relRow 12 7 1772892 161051 1092960
          (relRow 12 7 1771682 1771561 3614820 .empty .empty)
          (.empty))
          (relRow 12 7 1786202 1932612 1164240
          (relRow 12 7 1786202 14641 814968 .empty .empty)
          (.empty)))
          (relRow 12 7 1932612 322102 277200
          (relRow 12 7 1932612 1331 1092960
          (relRow 12 7 1800843 0 7709832 .empty .empty)
          (.empty))
          (relRow 12 7 1932612 3704173 831600
          (relRow 12 7 1932612 1786202 1164240 .empty .empty)
          (.empty)))))
      (relRow 12 7 3543243 0 18589196
        (relRow 12 7 3543122 175692 1164240
          (relRow 12 7 2093663 3543122 4704480
          (relRow 12 7 1947253 1771561 8087772
          (relRow 12 7 1933943 0 8909960 .empty .empty)
          (relRow 12 7 2093663 161051 3828000 .empty .empty))
          (relRow 12 7 3543122 121 3614820
          (relRow 12 7 2254714 0 20331024 .empty .empty)
          (.empty)))
          (relRow 12 7 3543122 3557763 1746360
          (relRow 12 7 3543122 2093663 831600
          (relRow 12 7 3543122 1772892 3278880 .empty .empty)
          (.empty))
          (relRow 12 7 3543122 8857805 124740
          (relRow 12 7 3543122 5475734 831600 .empty .empty)
          (.empty))))
        (relRow 12 7 3704173 5314683 3603600
          (relRow 12 7 3557763 3543122 8234028
          (relRow 12 7 3557763 161051 6943200
          (relRow 12 7 3544453 1771561 16324440 .empty .empty)
          (.empty))
          (relRow 12 7 3704173 1932612 8759520
          (relRow 12 7 3704173 14641 7364808 .empty .empty)
          (.empty)))
          (relRow 12 7 5314683 1331 17325792
          (relRow 12 7 3865224 1771561 33637824
          (relRow 12 7 3718814 0 32641856 .empty .empty)
          (.empty))
          (relRow 12 7 5314683 1786202 17188380
          (relRow 12 7 5314683 322102 4422000 .empty .empty)
          (.empty))))))

private def chunk16 : Table :=
  relRow 12 8 162382 0 0
    (relRow 12 8 0 21260063 0
      (relRow 12 7 8857805 3543122 141774600
        (relRow 12 7 7086244 14641 54084096
          (relRow 12 7 5475734 161051 30016272
          (relRow 12 7 5316014 0 56126592
          (relRow 12 7 5314683 7086244 2370060 .empty .empty)
          (relRow 12 7 5329324 1771561 52992324 .empty .empty))
          (relRow 12 7 5636785 0 102506312
          (relRow 12 7 5475734 3543122 31158336 .empty .empty)
          (.empty)))
          (relRow 12 7 7100885 0 148760160
          (relRow 12 7 7086244 5314683 22714560
          (relRow 12 7 7086244 1932612 61849920 .empty .empty)
          (.empty))
          (relRow 12 7 8857805 161051 149328960
          (relRow 12 7 7247295 1771561 157575264 .empty .empty)
          (.empty))))
        (relRow 12 8 0 1771682 0
          (relRow 12 8 0 1 0
          (relRow 12 7 10629366 1771561 583141680
          (relRow 12 7 9018856 0 386154320 .empty .empty)
          (relRow 12 7 12400927 0 1244782056 .empty .empty))
          (relRow 12 8 0 162382 0
          (relRow 12 8 0 29282 0 .empty .empty)
          (.empty)))
          (relRow 12 8 0 7086244 0
          (relRow 12 8 0 3557763 0
          (relRow 12 8 0 2093663 0 .empty .empty)
          (.empty))
          (relRow 12 8 0 19662863 0
          (relRow 12 8 0 19487182 0 .empty .empty)
          (.empty)))))
      (relRow 12 8 14641 14641 0
        (relRow 12 8 11 19487171 0
          (relRow 12 8 0 40760544 0
          (relRow 12 8 0 38974463 0
          (relRow 12 8 0 23191344 0 .empty .empty)
          (relRow 12 8 0 39296444 0 .empty .empty))
          (relRow 12 8 1 0 0
          (relRow 12 8 0 58462844 0 .empty .empty)
          (.empty)))
          (relRow 12 8 1331 161051 0
          (relRow 12 8 121 38974342 0
          (relRow 12 8 121 1771561 0 .empty .empty)
          (.empty))
          (relRow 12 8 1331 58461513 0
          (relRow 12 8 1331 21258732 0 .empty .empty)
          (.empty))))
        (relRow 12 8 161051 1331 0
          (relRow 12 8 14641 40745903 0
          (relRow 12 8 14641 19648222 0
          (relRow 12 8 14641 3543122 0 .empty .empty)
          (.empty))
          (relRow 12 8 29282 0 0
          (relRow 12 8 14641 77948684 0 .empty .empty)
          (.empty)))
          (relRow 12 8 161051 23030293 0
          (relRow 12 8 161051 19501812 0
          (relRow 12 8 161051 1932612 0 .empty .empty)
          (.empty))
          (relRow 12 8 161051 60233074 0
          (relRow 12 8 161051 39135393 0 .empty .empty)
          (.empty))))))
    (relRow 12 8 3543122 77948684 0
      (relRow 12 8 1771682 0 0
        (relRow 12 8 1771561 5314683 0
          (relRow 12 8 1771561 121 0
          (relRow 12 8 322102 1771561 0
          (relRow 12 8 175692 19487171 0 .empty .empty)
          (relRow 12 8 322102 38974342 0 .empty .empty))
          (relRow 12 8 1771561 1786202 0
          (relRow 12 8 1771561 322102 0 .empty .empty)
          (.empty)))
          (relRow 12 8 1771561 38988983 0
          (relRow 12 8 1771561 21419783 0
          (relRow 12 8 1771561 19488502 0 .empty .empty)
          (.empty))
          (relRow 12 8 1771561 58622564 0
          (relRow 12 8 1771561 42517464 0 .empty .empty)
          (.empty))))
        (relRow 12 8 1932612 58461513 0
          (relRow 12 8 1786202 38974342 0
          (relRow 12 8 1786202 1771561 0
          (relRow 12 8 1772892 19487171 0 .empty .empty)
          (.empty))
          (relRow 12 8 1932612 21258732 0
          (relRow 12 8 1932612 161051 0 .empty .empty)
          (.empty)))
          (relRow 12 8 3543122 3543122 0
          (relRow 12 8 3543122 14641 0
          (relRow 12 8 2093663 0 0 .empty .empty)
          (.empty))
          (relRow 12 8 3543122 40745903 0
          (relRow 12 8 3543122 19648222 0 .empty .empty)
          (.empty)))))
      (relRow 12 8 19487171 24801854 0
        (relRow 12 8 19487171 175692 0
          (relRow 12 8 5314683 38974342 0
          (relRow 12 8 3704173 19487171 0
          (relRow 12 8 3557763 0 0 .empty .empty)
          (relRow 12 8 5314683 1771561 0 .empty .empty))
          (relRow 12 8 19487171 11 0
          (relRow 12 8 7086244 0 369600 .empty .empty)
          (.empty)))
          (relRow 12 8 19487171 19487292 0
          (relRow 12 8 19487171 3704173 0
          (relRow 12 8 19487171 1772892 0 .empty .empty)
          (.empty))
          (relRow 12 8 19487171 21273373 0
          (relRow 12 8 19487171 19809273 0 .empty .empty)
          (.empty))))
        (relRow 12 8 19488502 1771561 0
          (relRow 12 8 19487171 58476154 0
          (relRow 12 8 19487171 40906954 0
          (relRow 12 8 19487171 38975673 0 .empty .empty)
          (.empty))
          (relRow 12 8 19487292 19487171 0
          (relRow 12 8 19487182 0 0 .empty .empty)
          (.empty)))
          (relRow 12 8 19501812 21258732 0
          (relRow 12 8 19501812 161051 0
          (relRow 12 8 19488502 38974342 0 .empty .empty)
          (.empty))
          (relRow 12 8 19648222 14641 0
          (relRow 12 8 19501812 58461513 0 .empty .empty)
          (.empty))))))

private def chunk17 : Table :=
  relRow 12 8 58461513 23030293 0
    (relRow 12 8 38974342 21419783 0
      (relRow 12 8 21273373 19487171 0
        (relRow 12 8 21258732 1932612 0
          (relRow 12 8 19662863 0 0
          (relRow 12 8 19648222 40745903 0
          (relRow 12 8 19648222 19648222 0 .empty .empty)
          (relRow 12 8 19648222 77948684 0 .empty .empty))
          (relRow 12 8 21258732 1331 0
          (relRow 12 8 19809273 19487171 0 .empty .empty)
          (.empty)))
          (relRow 12 8 21258732 39135393 0
          (relRow 12 8 21258732 23030293 0
          (relRow 12 8 21258732 19501812 0 .empty .empty)
          (.empty))
          (relRow 12 8 21260063 0 0
          (relRow 12 8 21258732 60233074 0 .empty .empty)
          (.empty))))
        (relRow 12 8 24801854 19487171 1108800
          (relRow 12 8 23030293 21258732 0
          (relRow 12 8 21419783 38974342 0
          (relRow 12 8 21419783 1771561 0 .empty .empty)
          (relRow 12 8 23030293 161051 0 .empty .empty))
          (relRow 12 8 23191344 0 776160
          (relRow 12 8 23030293 58461513 0 .empty .empty)
          (.empty)))
          (relRow 12 8 38974342 1786202 0
          (relRow 12 8 38974342 322102 0
          (relRow 12 8 38974342 121 0 .empty .empty)
          (.empty))
          (relRow 12 8 38974342 19488502 0
          (relRow 12 8 38974342 5314683 0 .empty .empty)
          (.empty)))))
      (relRow 12 8 40745903 3543122 0
        (relRow 12 8 38988983 38974342 0
          (relRow 12 8 38974463 0 0
          (relRow 12 8 38974342 42517464 0
          (relRow 12 8 38974342 38988983 0 .empty .empty)
          (relRow 12 8 38974342 58622564 0 .empty .empty))
          (relRow 12 8 38988983 1771561 0
          (relRow 12 8 38975673 19487171 0 .empty .empty)
          (.empty)))
          (relRow 12 8 39135393 58461513 0
          (relRow 12 8 39135393 21258732 0
          (relRow 12 8 39135393 161051 0 .empty .empty)
          (.empty))
          (relRow 12 8 40745903 14641 0
          (relRow 12 8 39296444 0 1629936 .empty .empty)
          (.empty))))
        (relRow 12 8 42517464 1771561 1108800
          (relRow 12 8 40745903 77948684 0
          (relRow 12 8 40745903 40745903 0
          (relRow 12 8 40745903 19648222 0 .empty .empty)
          (.empty))
          (relRow 12 8 40906954 19487171 2328480
          (relRow 12 8 40760544 0 2185920 .empty .empty)
          (.empty)))
          (relRow 12 8 58461513 1331 0
          (relRow 12 8 44289025 0 13200000
          (relRow 12 8 42517464 38974342 1663200 .empty .empty)
          (.empty))
          (relRow 12 8 58461513 19501812 0
          (relRow 12 8 58461513 1932612 0 .empty .empty)
          (.empty))))))
    (relRow 12 8 97596906 0 307467600
      (relRow 12 8 77948684 3543122 1663200
        (relRow 12 8 60233074 161051 2328480
          (relRow 12 8 58476154 19487171 6557760
          (relRow 12 8 58461513 60233074 0
          (relRow 12 8 58461513 39135393 0 .empty .empty)
          (relRow 12 8 58462844 0 7229640 .empty .empty))
          (relRow 12 8 58622564 38974342 3492720
          (relRow 12 8 58622564 1771561 2328480 .empty .empty)
          (.empty)))
          (relRow 12 8 60394125 0 25742112
          (relRow 12 8 60233074 58461513 1663200
          (relRow 12 8 60233074 21258732 3326400 .empty .empty)
          (.empty))
          (relRow 12 8 77948684 14641 6557760
          (relRow 12 8 62004635 19487171 30682080 .empty .empty)
          (.empty))))
        (relRow 12 8 79720245 1771561 28575360
          (relRow 12 8 77948684 77948684 1247400
          (relRow 12 8 77948684 40745903 4989600
          (relRow 12 8 77948684 19648222 6985440 .empty .empty)
          (.empty))
          (relRow 12 8 78109735 19487171 57677400
          (relRow 12 8 77963325 0 59355120 .empty .empty)
          (.empty)))
          (relRow 12 8 97435855 161051 56536920
          (relRow 12 8 81491806 0 177357312
          (relRow 12 8 79720245 38974342 36590400 .empty .empty)
          (.empty))
          (relRow 12 8 97435855 58461513 31101840
          (relRow 12 8 97435855 21258732 71612640 .empty .empty)
          (.empty)))))
      (relRow 13 4 0 5324 27
        (relRow 12 9 1286153286 643076643 9979200
          (relRow 12 8 118694587 0 1378344000
          (relRow 12 8 116923026 1771561 320950080
          (relRow 12 8 99207416 19487171 343110240 .empty .empty)
          (relRow 12 8 116923026 38974342 363599280 .empty .empty))
          (relRow 12 8 155897368 0 7823101440
          (relRow 12 8 136410197 19487171 2420288640 .empty .empty)
          (.empty)))
          (relRow 12 9 1714871048 214358881 3297127680
          (relRow 12 9 1519999338 0 1536131520
          (relRow 12 9 1500512167 428717762 283409280 .empty .empty)
          (.empty))
          (relRow 13 4 0 2783 6
          (relRow 12 9 1929229929 0 15998653440 .empty .empty)
          (.empty))))
        (relRow 13 5 0 29403 336213
          (relRow 13 5 0 1452 126888
          (relRow 13 5 0 1 17180
          (relRow 13 4 1331 3993 1 .empty .empty)
          (.empty))
          (relRow 13 5 0 17303 316944
          (relRow 13 5 0 14652 125184 .empty .empty)
          (.empty)))
          (relRow 13 5 1 0 547
          (relRow 13 5 0 73205 65949
          (relRow 13 5 0 45254 421150 .empty .empty)
          (.empty))
          (relRow 13 5 121 1331 7092
          (relRow 13 5 11 14641 5352 .empty .empty)
          (.empty))))))

private def chunk18 : Table :=
  relRow 13 6 15972 161051 9110280
    (relRow 13 6 0 1 12243504
      (relRow 13 5 15972 1331 8000
        (relRow 13 5 14641 2662 53476
          (relRow 13 5 1452 0 548
          (relRow 13 5 1331 15972 66824
          (relRow 13 5 1331 121 10404 .empty .empty)
          (relRow 13 5 1331 43923 61592 .empty .empty))
          (relRow 13 5 14641 11 15432
          (relRow 13 5 2662 14641 5416 .empty .empty)
          (.empty)))
          (relRow 13 5 14641 58564 109781
          (relRow 13 5 14641 30613 301296
          (relRow 13 5 14641 14762 111516 .empty .empty)
          (.empty))
          (relRow 13 5 14762 14641 5895
          (relRow 13 5 14652 0 582 .empty .empty)
          (.empty))))
        (relRow 13 5 30613 14641 6504
          (relRow 13 5 29282 15972 90552
          (relRow 13 5 17303 0 584
          (relRow 13 5 15972 29282 28368 .empty .empty)
          (relRow 13 5 29282 121 12942 .empty .empty))
          (relRow 13 5 29403 0 618
          (relRow 13 5 29282 43923 90000 .empty .empty)
          (.empty)))
          (relRow 13 5 45254 0 656
          (relRow 13 5 43923 29282 36864
          (relRow 13 5 43923 1331 9828 .empty .empty)
          (.empty))
          (relRow 13 5 73205 0 732
          (relRow 13 5 58564 14641 7728 .empty .empty)
          (.empty)))))
      (relRow 13 6 121 14641 6494464
        (relRow 13 6 0 351384 3543540
          (relRow 13 6 0 161062 16193610
          (relRow 13 6 0 14762 10841360
          (relRow 13 6 0 2662 5111550 .empty .empty)
          (relRow 13 6 0 43923 1006720 .empty .empty))
          (relRow 13 6 0 322223 9625200
          (relRow 13 6 0 177023 11044176 .empty .empty)
          (.empty)))
          (relRow 13 6 0 966306 135135
          (relRow 13 6 0 658845 1467180
          (relRow 13 6 0 484484 3948516 .empty .empty)
          (.empty))
          (relRow 13 6 11 161051 7964558
          (relRow 13 6 1 0 4287078 .empty .empty)
          (.empty))))
        (relRow 13 6 14641 121 9822320
          (relRow 13 6 1331 175692 10891656
          (relRow 13 6 1331 1331 7377804
          (relRow 13 6 121 322102 6521866 .empty .empty)
          (.empty))
          (relRow 13 6 2662 0 4468692
          (relRow 13 6 1331 483153 3399591 .empty .empty)
          (.empty)))
          (relRow 13 6 14641 336743 8775676
          (relRow 13 6 14641 162382 13568268
          (relRow 13 6 14641 29282 5059240 .empty .empty)
          (.empty))
          (relRow 13 6 14762 0 4692872
          (relRow 13 6 14641 644204 1494636 .empty .empty)
          (.empty))))))
    (relRow 13 6 322223 0 8465840
      (relRow 13 6 162382 14641 10207650
        (relRow 13 6 161051 190333 10975224
          (relRow 13 6 161051 11 16566640
          (relRow 13 6 29282 322102 8416436
          (relRow 13 6 29282 14641 8205248 .empty .empty)
          (relRow 13 6 43923 0 5506500 .empty .empty))
          (relRow 13 6 161051 161172 23886808
          (relRow 13 6 161051 15972 17265192 .empty .empty)
          (.empty)))
          (relRow 13 6 161051 805255 918918
          (relRow 13 6 161051 497794 7677384
          (relRow 13 6 161051 323433 15876003 .empty .empty)
          (.empty))
          (relRow 13 6 161172 161051 11914488
          (relRow 13 6 161062 0 6066163 .empty .empty)
          (.empty))))
        (relRow 13 6 190333 161051 14377284
          (relRow 13 6 175692 175692 20088152
          (relRow 13 6 175692 1331 12650124
          (relRow 13 6 162382 322102 10662945 .empty .empty)
          (.empty))
          (relRow 13 6 177023 0 6680304
          (relRow 13 6 175692 483153 6405438 .empty .empty)
          (.empty)))
          (relRow 13 6 322102 162382 32939772
          (relRow 13 6 322102 29282 12911912
          (relRow 13 6 322102 121 21159456 .empty .empty)
          (.empty))
          (relRow 13 6 322102 644204 4295772
          (relRow 13 6 322102 336743 24413480 .empty .empty)
          (.empty)))))
      (relRow 13 6 805255 161051 48632208
        (relRow 13 6 483153 483153 14920932
          (relRow 13 6 351384 0 9749740
          (relRow 13 6 336743 14641 16492060
          (relRow 13 6 323433 161051 17683566 .empty .empty)
          (relRow 13 6 336743 322102 17898750 .empty .empty))
          (relRow 13 6 483153 175692 44596944
          (relRow 13 6 483153 1331 25822584 .empty .empty)
          (.empty)))
          (relRow 13 6 644204 14641 31718616
          (relRow 13 6 497794 161051 26947194
          (relRow 13 6 484484 0 11750016 .empty .empty)
          (.empty))
          (relRow 13 6 658845 0 16702116
          (relRow 13 6 644204 322102 36139740 .empty .empty)
          (.empty))))
        (relRow 13 7 0 1771572 0
          (relRow 13 7 0 15972 0
          (relRow 13 7 0 1 0
          (relRow 13 6 966306 0 27768108 .empty .empty)
          (.empty))
          (relRow 13 7 0 336743 0
          (relRow 13 7 0 161172 0 .empty .empty)
          (.empty)))
          (relRow 13 7 0 2254714 0
          (relRow 13 7 0 1933943 0
          (relRow 13 7 0 1800843 0 .empty .empty)
          (.empty))
          (relRow 13 7 0 3718814 0
          (relRow 13 7 0 3543243 0 .empty .empty)
          (.empty))))))

private def chunk19 : Table :=
  relRow 13 7 1786202 5314683 14119677
    (relRow 13 7 162382 1771561 47335028
      (relRow 13 7 14641 1786202 5297292
        (relRow 13 7 121 3543122 11748165
          (relRow 13 7 1 0 37541883
          (relRow 13 7 0 7100885 0
          (relRow 13 7 0 5636785 0 .empty .empty)
          (relRow 13 7 0 9018856 0 .empty .empty))
          (relRow 13 7 121 161051 7832110
          (relRow 13 7 11 1771561 28675920 .empty .empty)
          (.empty)))
          (relRow 13 7 1331 5314683 3552120
          (relRow 13 7 1331 1932612 7104240
          (relRow 13 7 1331 14641 4972968 .empty .empty)
          (.empty))
          (relRow 13 7 14641 322102 1261260
          (relRow 13 7 14641 1331 4972968 .empty .empty)
          (.empty))))
        (relRow 13 7 161051 1772892 7104240
          (relRow 13 7 29282 1771561 42167970
          (relRow 13 7 14641 7086244 945945
          (relRow 13 7 14641 3704173 3783780 .empty .empty)
          (relRow 13 7 15972 0 51242414 .empty .empty))
          (relRow 13 7 161051 175692 2522520
          (relRow 13 7 161051 121 7832110 .empty .empty)
          (.empty)))
          (relRow 13 7 161051 5475734 1801800
          (relRow 13 7 161051 3557763 3783780
          (relRow 13 7 161051 2093663 1801800 .empty .empty)
          (.empty))
          (relRow 13 7 161172 0 59119788
          (relRow 13 7 161051 8857805 270270 .empty .empty)
          (.empty)))))
      (relRow 13 7 1771561 1947253 7567560
        (relRow 13 7 483153 1771561 90737712
          (relRow 13 7 322102 1932612 20832240
          (relRow 13 7 175692 3543122 21555534
          (relRow 13 7 175692 161051 18000840 .empty .empty)
          (relRow 13 7 322102 14641 18227352 .empty .empty))
          (relRow 13 7 336743 0 97894304
          (relRow 13 7 322102 5314683 8391240 .empty .empty)
          (.empty)))
          (relRow 13 7 1771561 162382 7104240
          (relRow 13 7 1771561 29282 2648646
          (relRow 13 7 1771561 11 28675920 .empty .empty)
          (.empty))
          (relRow 13 7 1771561 1771682 23496330
          (relRow 13 7 1771561 483153 600600 .empty .empty)
          (.empty))))
        (relRow 13 7 1771572 0 102011592
          (relRow 13 7 1771561 5329324 3783780
          (relRow 13 7 1771561 3865224 2702700
          (relRow 13 7 1771561 3544453 10656360 .empty .empty)
          (.empty))
          (relRow 13 7 1771561 10629366 135135
          (relRow 13 7 1771561 7247295 1351350 .empty .empty)
          (.empty)))
          (relRow 13 7 1772892 3543122 40026558
          (relRow 13 7 1772892 161051 37057124
          (relRow 13 7 1771682 1771561 86630674 .empty .empty)
          (.empty))
          (relRow 13 7 1786202 1932612 36752430
          (relRow 13 7 1786202 14641 33816705 .empty .empty)
          (.empty))))))
    (relRow 13 7 3704173 5314683 47054436
      (relRow 13 7 3543122 175692 40221324
        (relRow 13 7 1933943 0 151478264
          (relRow 13 7 1932612 1786202 40088334
          (relRow 13 7 1932612 1331 43761952
          (relRow 13 7 1800843 0 138610640 .empty .empty)
          (relRow 13 7 1932612 322102 9907040 .empty .empty))
          (relRow 13 7 1932612 7086244 4864860
          (relRow 13 7 1932612 3704173 23835240 .empty .empty)
          (.empty)))
          (relRow 13 7 2093663 3543122 73356712
          (relRow 13 7 2093663 161051 75370048
          (relRow 13 7 1947253 1771561 135778604 .empty .empty)
          (.empty))
          (relRow 13 7 3543122 121 102815960
          (relRow 13 7 2254714 0 261510384 .empty .empty)
          (.empty))))
        (relRow 13 7 3543243 0 239318182
          (relRow 13 7 3543122 3557763 47214882
          (relRow 13 7 3543122 2093663 24882000
          (relRow 13 7 3543122 1772892 92324544 .empty .empty)
          (.empty))
          (relRow 13 7 3543122 8857805 2702700
          (relRow 13 7 3543122 5475734 20694960 .empty .empty)
          (.empty)))
          (relRow 13 7 3557763 3543122 111578142
          (relRow 13 7 3557763 161051 117364312
          (relRow 13 7 3544453 1771561 219066536 .empty .empty)
          (.empty))
          (relRow 13 7 3704173 1932612 137532928
          (relRow 13 7 3704173 14641 130036920 .empty .empty)
          (.empty)))))
      (relRow 13 7 7086244 14641 557271312
        (relRow 13 7 5314683 7086244 27783756
          (relRow 13 7 5314683 322102 71390280
          (relRow 13 7 3865224 1771561 364015600
          (relRow 13 7 3718814 0 355085060 .empty .empty)
          (relRow 13 7 5314683 1331 258034608 .empty .empty))
          (relRow 13 7 5314683 3704173 149111820
          (relRow 13 7 5314683 1786202 250442712 .empty .empty)
          (.empty)))
          (relRow 13 7 5475734 161051 336482640
          (relRow 13 7 5329324 1771561 511590690
          (relRow 13 7 5316014 0 519781808 .empty .empty)
          (.empty))
          (relRow 13 7 5636785 0 828759836
          (relRow 13 7 5475734 3543122 297135072 .empty .empty)
          (.empty))))
        (relRow 13 7 8857805 3543122 997661340
          (relRow 13 7 7100885 0 1092208196
          (relRow 13 7 7086244 5314683 194841504
          (relRow 13 7 7086244 1932612 607444656 .empty .empty)
          (.empty))
          (relRow 13 7 8857805 161051 1177806760
          (relRow 13 7 7247295 1771561 1195911704 .empty .empty)
          (.empty)))
          (relRow 13 7 12400927 0 6176197532
          (relRow 13 7 10629366 1771561 3484263744
          (relRow 13 7 9018856 0 2349559208 .empty .empty)
          (.empty))
          (relRow 13 8 0 29282 0
          (relRow 13 8 0 1 0 .empty .empty)
          (.empty))))))

private def chunk20 : Table :=
  relRow 13 8 1772892 19487171 0
    (relRow 13 8 14641 40745903 0
      (relRow 13 8 0 58462844 0
        (relRow 13 8 0 21260063 0
          (relRow 13 8 0 7086244 0
          (relRow 13 8 0 2093663 0
          (relRow 13 8 0 1771682 0 .empty .empty)
          (relRow 13 8 0 3557763 0 .empty .empty))
          (relRow 13 8 0 19662863 0
          (relRow 13 8 0 19487182 0 .empty .empty)
          (.empty)))
          (relRow 13 8 0 39296444 0
          (relRow 13 8 0 38974463 0
          (relRow 13 8 0 23191344 0 .empty .empty)
          (.empty))
          (relRow 13 8 0 44289025 0
          (relRow 13 8 0 40760544 0 .empty .empty)
          (.empty))))
        (relRow 13 8 1331 161051 0
          (relRow 13 8 11 19487171 0
          (relRow 13 8 0 77963325 0
          (relRow 13 8 0 60394125 0 .empty .empty)
          (relRow 13 8 1 0 0 .empty .empty))
          (relRow 13 8 121 38974342 0
          (relRow 13 8 121 1771561 0 .empty .empty)
          (.empty)))
          (relRow 13 8 14641 14641 0
          (relRow 13 8 1331 58461513 0
          (relRow 13 8 1331 21258732 0 .empty .empty)
          (.empty))
          (relRow 13 8 14641 19648222 0
          (relRow 13 8 14641 3543122 0 .empty .empty)
          (.empty)))))
      (relRow 13 8 322102 38974342 0
        (relRow 13 8 161051 39135393 0
          (relRow 13 8 161051 1932612 0
          (relRow 13 8 29282 0 0
          (relRow 13 8 14641 77948684 0 .empty .empty)
          (relRow 13 8 161051 1331 0 .empty .empty))
          (relRow 13 8 161051 23030293 0
          (relRow 13 8 161051 19501812 0 .empty .empty)
          (.empty)))
          (relRow 13 8 162382 0 0
          (relRow 13 8 161051 97435855 0
          (relRow 13 8 161051 60233074 0 .empty .empty)
          (.empty))
          (relRow 13 8 322102 1771561 0
          (relRow 13 8 175692 19487171 0 .empty .empty)
          (.empty))))
        (relRow 13 8 1771561 21419783 0
          (relRow 13 8 1771561 1786202 0
          (relRow 13 8 1771561 322102 0
          (relRow 13 8 1771561 121 0 .empty .empty)
          (.empty))
          (relRow 13 8 1771561 19488502 0
          (relRow 13 8 1771561 5314683 0 .empty .empty)
          (.empty)))
          (relRow 13 8 1771561 58622564 0
          (relRow 13 8 1771561 42517464 0
          (relRow 13 8 1771561 38988983 0 .empty .empty)
          (.empty))
          (relRow 13 8 1771682 0 0
          (relRow 13 8 1771561 79720245 0 .empty .empty)
          (.empty))))))
    (relRow 13 8 19487171 38975673 0
      (relRow 13 8 3704173 19487171 5045040
        (relRow 13 8 3543122 14641 0
          (relRow 13 8 1932612 21258732 0
          (relRow 13 8 1786202 38974342 0
          (relRow 13 8 1786202 1771561 0 .empty .empty)
          (relRow 13 8 1932612 161051 0 .empty .empty))
          (relRow 13 8 2093663 0 3531528
          (relRow 13 8 1932612 58461513 0 .empty .empty)
          (.empty)))
          (relRow 13 8 3543122 40745903 0
          (relRow 13 8 3543122 19648222 0
          (relRow 13 8 3543122 3543122 0 .empty .empty)
          (.empty))
          (relRow 13 8 3557763 0 4736160
          (relRow 13 8 3543122 77948684 0 .empty .empty)
          (.empty))))
        (relRow 13 8 19487171 1772892 0
          (relRow 13 8 7086244 0 32535360
          (relRow 13 8 5314683 38974342 3603600
          (relRow 13 8 5314683 1771561 2402400 .empty .empty)
          (.empty))
          (relRow 13 8 19487171 175692 0
          (relRow 13 8 19487171 11 0 .empty .empty)
          (.empty)))
          (relRow 13 8 19487171 19809273 0
          (relRow 13 8 19487171 19487292 0
          (relRow 13 8 19487171 3704173 0 .empty .empty)
          (.empty))
          (relRow 13 8 19487171 24801854 0
          (relRow 13 8 19487171 21273373 0 .empty .empty)
          (.empty)))))
      (relRow 13 8 19648222 3543122 0
        (relRow 13 8 19488502 1771561 0
          (relRow 13 8 19487171 78109735 0
          (relRow 13 8 19487171 58476154 0
          (relRow 13 8 19487171 40906954 0 .empty .empty)
          (relRow 13 8 19487171 62004635 0 .empty .empty))
          (relRow 13 8 19487292 19487171 0
          (relRow 13 8 19487182 0 0 .empty .empty)
          (.empty)))
          (relRow 13 8 19501812 21258732 0
          (relRow 13 8 19501812 161051 0
          (relRow 13 8 19488502 38974342 0 .empty .empty)
          (.empty))
          (relRow 13 8 19648222 14641 0
          (relRow 13 8 19501812 58461513 0 .empty .empty)
          (.empty))))
        (relRow 13 8 21258732 1331 0
          (relRow 13 8 19648222 77948684 0
          (relRow 13 8 19648222 40745903 0
          (relRow 13 8 19648222 19648222 0 .empty .empty)
          (.empty))
          (relRow 13 8 19809273 19487171 10594584
          (relRow 13 8 19662863 0 9945936 .empty .empty)
          (.empty)))
          (relRow 13 8 21258732 23030293 0
          (relRow 13 8 21258732 19501812 0
          (relRow 13 8 21258732 1932612 0 .empty .empty)
          (.empty))
          (relRow 13 8 21258732 60233074 0
          (relRow 13 8 21258732 39135393 0 .empty .empty)
          (.empty))))))

private def chunk21 : Table :=
  relRow 13 8 60233074 58461513 68108040
    (relRow 13 8 39135393 58461513 7567560
      (relRow 13 8 38974342 5314683 0
        (relRow 13 8 23030293 58461513 3603600
          (relRow 13 8 21419783 38974342 7567560
          (relRow 13 8 21273373 19487171 14208480
          (relRow 13 8 21260063 0 15664220 .empty .empty)
          (relRow 13 8 21419783 1771561 5045040 .empty .empty))
          (relRow 13 8 23030293 21258732 7207200
          (relRow 13 8 23030293 161051 5045040 .empty .empty)
          (.empty)))
          (relRow 13 8 38974342 121 0
          (relRow 13 8 24801854 19487171 74508720
          (relRow 13 8 23191344 0 64716080 .empty .empty)
          (.empty))
          (relRow 13 8 38974342 1786202 0
          (relRow 13 8 38974342 322102 0 .empty .empty)
          (.empty))))
        (relRow 13 8 38974463 0 57351840
          (relRow 13 8 38974342 42517464 0
          (relRow 13 8 38974342 21419783 0
          (relRow 13 8 38974342 19488502 0 .empty .empty)
          (relRow 13 8 38974342 38988983 0 .empty .empty))
          (relRow 13 8 38974342 79720245 0
          (relRow 13 8 38974342 58622564 0 .empty .empty)
          (.empty)))
          (relRow 13 8 38988983 38974342 21312720
          (relRow 13 8 38988983 1771561 14208480
          (relRow 13 8 38975673 19487171 46992660 .empty .empty)
          (.empty))
          (relRow 13 8 39135393 21258732 15135120
          (relRow 13 8 39135393 161051 10594584 .empty .empty)
          (.empty)))))
      (relRow 13 8 58461513 1932612 15135120
        (relRow 13 8 40760544 0 156322504
          (relRow 13 8 40745903 19648222 15135120
          (relRow 13 8 40745903 14641 14208480
          (relRow 13 8 39296444 0 130425984 .empty .empty)
          (relRow 13 8 40745903 3543122 3603600 .empty .empty))
          (relRow 13 8 40745903 77948684 2702700
          (relRow 13 8 40745903 40745903 10810800 .empty .empty)
          (.empty)))
          (relRow 13 8 42517464 38974342 85662720
          (relRow 13 8 42517464 1771561 67541760
          (relRow 13 8 40906954 19487171 143864292 .empty .empty)
          (.empty))
          (relRow 13 8 58461513 1331 46992660
          (relRow 13 8 44289025 0 470944032 .empty .empty)
          (.empty))))
        (relRow 13 8 58462844 0 375173136
          (relRow 13 8 58461513 39135393 22702680
          (relRow 13 8 58461513 23030293 10810800
          (relRow 13 8 58461513 19501812 42625440 .empty .empty)
          (.empty))
          (relRow 13 8 58461513 97435855 1621620
          (relRow 13 8 58461513 60233074 10810800 .empty .empty)
          (.empty)))
          (relRow 13 8 58622564 38974342 158316444
          (relRow 13 8 58622564 1771561 127471344
          (relRow 13 8 58476154 19487171 320909160 .empty .empty)
          (.empty))
          (relRow 13 8 60233074 21258732 160720560
          (relRow 13 8 60233074 161051 132226380 .empty .empty)
          (.empty))))))
    (relRow 13 9 1286153286 643076643 544864320
      (relRow 13 8 97435855 161051 1405455480
        (relRow 13 8 77948684 77948684 44324280
          (relRow 13 8 77948684 3543122 79828320
          (relRow 13 8 62004635 19487171 851698848
          (relRow 13 8 60394125 0 820903824 .empty .empty)
          (relRow 13 8 77948684 14641 326396928 .empty .empty))
          (relRow 13 8 77948684 40745903 203860800
          (relRow 13 8 77948684 19648222 319278960 .empty .empty)
          (.empty)))
          (relRow 13 8 79720245 1771561 757703232
          (relRow 13 8 78109735 19487171 1442164152
          (relRow 13 8 77963325 0 1589494608 .empty .empty)
          (.empty))
          (relRow 13 8 81491806 0 3565622528
          (relRow 13 8 79720245 38974342 826329504 .empty .empty)
          (.empty))))
        (relRow 13 8 116923026 38974342 5190625440
          (relRow 13 8 97596906 0 5620513080
          (relRow 13 8 97435855 58461513 601080480
          (relRow 13 8 97435855 21258732 1595124960 .empty .empty)
          (.empty))
          (relRow 13 8 116923026 1771561 5269424160
          (relRow 13 8 99207416 19487171 5730479040 .empty .empty)
          (.empty)))
          (relRow 13 8 155897368 0 83042546496
          (relRow 13 8 136410197 19487171 28937388480
          (relRow 13 8 118694587 0 19060872480 .empty .empty)
          (.empty))
          (relRow 13 9 1110768747 0 3831347520
          (relRow 13 9 1071794405 857435524 16216200 .empty .empty)
          (.empty)))))
      (relRow 14 5 0 29403 184128
        (relRow 13 9 1929229929 0 293534841600
          (relRow 13 9 1500512167 428717762 8412964560
          (relRow 13 9 1305640457 214358881 7760301120
          (relRow 13 9 1287924847 0 6918088320 .empty .empty)
          (relRow 13 9 1500512167 19487171 7230263040 .empty .empty))
          (relRow 13 9 1714871048 214358881 72181549440
          (relRow 13 9 1519999338 0 39629029440 .empty .empty)
          (.empty)))
          (relRow 14 5 0 1452 42084
          (relRow 14 5 0 1 2735
          (relRow 14 4 0 5324 1 .empty .empty)
          (.empty))
          (relRow 14 5 0 17303 187124
          (relRow 14 5 0 14652 36840 .empty .empty)
          (.empty))))
        (relRow 14 5 121 29282 6069
          (relRow 14 5 1 0 39
          (relRow 14 5 0 73205 109781
          (relRow 14 5 0 45254 424480 .empty .empty)
          (.empty))
          (relRow 14 5 121 1331 1102
          (relRow 14 5 11 14641 714 .empty .empty)
          (.empty)))
          (relRow 14 5 1331 43923 28476
          (relRow 14 5 1331 15972 18844
          (relRow 14 5 1331 121 1644 .empty .empty)
          (.empty))
          (relRow 14 5 2662 14641 716
          (relRow 14 5 1452 0 39 .empty .empty)
          (.empty))))))

private def chunk22 : Table :=
  relRow 14 6 161051 161172 68942592
    (relRow 14 6 0 322223 49974272
      (relRow 14 5 29403 0 41
        (relRow 14 5 15972 1331 1174
          (relRow 14 5 14641 58564 90027
          (relRow 14 5 14641 14762 30627
          (relRow 14 5 14641 2662 16000 .empty .empty)
          (relRow 14 5 14641 30613 147294 .empty .empty))
          (relRow 14 5 14762 14641 753
          (relRow 14 5 14652 0 40 .empty .empty)
          (.empty)))
          (relRow 14 5 29282 121 1854
          (relRow 14 5 17303 0 40
          (relRow 14 5 15972 29282 6681 .empty .empty)
          (.empty))
          (relRow 14 5 29282 43923 36974
          (relRow 14 5 29282 15972 22848 .empty .empty)
          (.empty))))
        (relRow 14 6 0 1 25722468
          (relRow 14 5 45254 0 42
          (relRow 14 5 43923 1331 1318
          (relRow 14 5 30613 14641 794 .empty .empty)
          (relRow 14 5 43923 29282 7911 .empty .empty))
          (relRow 14 5 73205 0 44
          (relRow 14 5 58564 14641 876 .empty .empty)
          (.empty)))
          (relRow 14 6 0 43923 10118480
          (relRow 14 6 0 14762 45622496
          (relRow 14 6 0 2662 22133412 .empty .empty)
          (.empty))
          (relRow 14 6 0 177023 77076696
          (relRow 14 6 0 161062 56389430 .empty .empty)
          (.empty)))))
      (relRow 14 6 14641 121 18896672
        (relRow 14 6 121 14641 11455334
          (relRow 14 6 0 966306 918918
          (relRow 14 6 0 484484 26074776
          (relRow 14 6 0 351384 28526576 .empty .empty)
          (relRow 14 6 0 658845 10666656 .empty .empty))
          (relRow 14 6 11 161051 12708598
          (relRow 14 6 1 0 4532628 .empty .empty)
          (.empty)))
          (relRow 14 6 1331 175692 30959436
          (relRow 14 6 1331 1331 13996065
          (relRow 14 6 121 322102 16109517 .empty .empty)
          (.empty))
          (relRow 14 6 2662 0 4609404
          (relRow 14 6 1331 483153 12164735 .empty .empty)
          (.empty))))
        (relRow 14 6 15972 161051 13689571
          (relRow 14 6 14641 336743 38184474
          (relRow 14 6 14641 162382 40653390
          (relRow 14 6 14641 29282 16727440 .empty .empty)
          (.empty))
          (relRow 14 6 14762 0 4764432
          (relRow 14 6 14641 644204 6735183 .empty .empty)
          (.empty)))
          (relRow 14 6 43923 0 5228232
          (relRow 14 6 29282 322102 18941865
          (relRow 14 6 29282 14641 13216238 .empty .empty)
          (.empty))
          (relRow 14 6 161051 15972 56050086
          (relRow 14 6 161051 11 30347995 .empty .empty)
          (.empty))))))
    (relRow 14 6 483153 175692 90223662
      (relRow 14 6 190333 161051 19126767
        (relRow 14 6 162382 14641 15952490
          (relRow 14 6 161051 805255 4361721
          (relRow 14 6 161051 323433 65264820
          (relRow 14 6 161051 190333 53405160 .empty .empty)
          (relRow 14 6 161051 497794 37645506 .empty .empty))
          (relRow 14 6 161172 161051 17092483
          (relRow 14 6 161062 0 5855728 .empty .empty)
          (.empty)))
          (relRow 14 6 175692 175692 48447270
          (relRow 14 6 175692 1331 20752821
          (relRow 14 6 162382 322102 23164077 .empty .empty)
          (.empty))
          (relRow 14 6 177023 0 6170832
          (relRow 14 6 175692 483153 19901256 .empty .empty)
          (.empty))))
        (relRow 14 6 322223 0 7494180
          (relRow 14 6 322102 162382 79768740
          (relRow 14 6 322102 29282 33408016
          (relRow 14 6 322102 121 34019408 .empty .empty)
          (.empty))
          (relRow 14 6 322102 644204 15470239
          (relRow 14 6 322102 336743 82260486 .empty .empty)
          (.empty)))
          (relRow 14 6 336743 322102 34176291
          (relRow 14 6 336743 14641 22772846
          (relRow 14 6 323433 161051 22861465 .empty .empty)
          (.empty))
          (relRow 14 6 483153 1331 36213411
          (relRow 14 6 351384 0 8137632 .empty .empty)
          (.empty)))))
      (relRow 14 7 0 1771572 200731440
        (relRow 14 6 805255 161051 49591783
          (relRow 14 6 644204 14641 38117246
          (relRow 14 6 484484 0 9544524
          (relRow 14 6 483153 483153 39228902 .empty .empty)
          (relRow 14 6 497794 161051 31216303 .empty .empty))
          (relRow 14 6 658845 0 12361800
          (relRow 14 6 644204 322102 59639805 .empty .empty)
          (.empty)))
          (relRow 14 7 0 15972 34810776
          (relRow 14 7 0 1 262793181
          (relRow 14 6 966306 0 18367608 .empty .empty)
          (.empty))
          (relRow 14 7 0 336743 8828820
          (relRow 14 7 0 161172 54824770 .empty .empty)
          (.empty))))
        (relRow 14 7 0 5316014 24864840
          (relRow 14 7 0 2254714 4204200
          (relRow 14 7 0 1933943 49729680
          (relRow 14 7 0 1800843 18540522 .empty .empty)
          (.empty))
          (relRow 14 7 0 3718814 26486460
          (relRow 14 7 0 3543243 82237155 .empty .empty)
          (.empty)))
          (relRow 14 7 0 9018856 1891890
          (relRow 14 7 0 7100885 6621615
          (relRow 14 7 0 5636785 6306300 .empty .empty)
          (.empty))
          (relRow 14 7 1 0 429072723
          (relRow 14 7 0 12400927 135135 .empty .empty)
          (.empty))))))

private def chunk23 : Table :=
  relRow 14 7 1932612 3704173 339031420
    (relRow 14 7 322102 5314683 111599488
      (relRow 14 7 161051 121 311792550
        (relRow 14 7 14641 322102 45585540
          (relRow 14 7 1331 1932612 199076748
          (relRow 14 7 121 3543122 194475463
          (relRow 14 7 121 161051 222459524 .empty .empty)
          (relRow 14 7 1331 14641 210433410 .empty .empty))
          (relRow 14 7 14641 1331 236277576
          (relRow 14 7 1331 5314683 66312246 .empty .empty)
          (.empty)))
          (relRow 14 7 14641 7086244 19081062
          (relRow 14 7 14641 3704173 102840738
          (relRow 14 7 14641 1786202 194254515 .empty .empty)
          (.empty))
          (relRow 14 7 29282 1771561 503242730
          (relRow 14 7 15972 0 495899832 .empty .empty)
          (.empty))))
        (relRow 14 7 161172 0 556314313
          (relRow 14 7 161051 3557763 116600484
          (relRow 14 7 161051 1772892 252352464
          (relRow 14 7 161051 175692 101501400 .empty .empty)
          (relRow 14 7 161051 2093663 58658600 .empty .empty))
          (relRow 14 7 161051 8857805 5675670
          (relRow 14 7 161051 5475734 46486440 .empty .empty)
          (.empty)))
          (relRow 14 7 175692 3543122 280341334
          (relRow 14 7 175692 161051 339912848
          (relRow 14 7 162382 1771561 546975968 .empty .empty)
          (.empty))
          (relRow 14 7 322102 1932612 359297744
          (relRow 14 7 322102 14641 377525616 .empty .empty)
          (.empty)))))
      (relRow 14 7 1771561 10629366 2837835
        (relRow 14 7 1771561 1771682 552162940
          (relRow 14 7 1771561 29282 106561665
          (relRow 14 7 483153 1771561 858035076
          (relRow 14 7 336743 0 757990594 .empty .empty)
          (relRow 14 7 1771561 11 624313056 .empty .empty))
          (relRow 14 7 1771561 483153 20820800
          (relRow 14 7 1771561 162382 246593760 .empty .empty)
          (.empty)))
          (relRow 14 7 1771561 3865224 76096020
          (relRow 14 7 1771561 3544453 262055976
          (relRow 14 7 1771561 1947253 241699458 .empty .empty)
          (.empty))
          (relRow 14 7 1771561 7247295 31891860
          (relRow 14 7 1771561 5329324 93522429 .empty .empty)
          (.empty))))
        (relRow 14 7 1786202 1932612 534095792
          (relRow 14 7 1772892 161051 517044796
          (relRow 14 7 1771682 1771561 833313700
          (relRow 14 7 1771572 0 823133976 .empty .empty)
          (.empty))
          (relRow 14 7 1786202 14641 530322279
          (relRow 14 7 1772892 3543122 436314684 .empty .empty)
          (.empty)))
          (relRow 14 7 1932612 1331 670930104
          (relRow 14 7 1800843 0 980104710
          (relRow 14 7 1786202 5314683 165807369 .empty .empty)
          (.empty))
          (relRow 14 7 1932612 1786202 616626906
          (relRow 14 7 1932612 322102 176358420 .empty .empty)
          (.empty))))))
    (relRow 14 7 5314683 1786202 2320052616
      (relRow 14 7 3543122 8857805 30432402
        (relRow 14 7 3543122 121 1245917800
          (relRow 14 7 2093663 161051 837021396
          (relRow 14 7 1933943 0 1058774198
          (relRow 14 7 1932612 7086244 58105047 .empty .empty)
          (relRow 14 7 1947253 1771561 1144712945 .empty .empty))
          (relRow 14 7 2254714 0 1553393484
          (relRow 14 7 2093663 3543122 674629282 .empty .empty)
          (.empty)))
          (relRow 14 7 3543122 2093663 375493664
          (relRow 14 7 3543122 1772892 1201324768
          (relRow 14 7 3543122 175692 657741336 .empty .empty)
          (.empty))
          (relRow 14 7 3543122 5475734 264444180
          (relRow 14 7 3543122 3557763 628774692 .empty .empty)
          (.empty))))
        (relRow 14 7 3704173 1932612 1372284120
          (relRow 14 7 3557763 161051 1128505864
          (relRow 14 7 3544453 1771561 1641704840
          (relRow 14 7 3543243 0 1516945477 .empty .empty)
          (.empty))
          (relRow 14 7 3704173 14641 1294582410
          (relRow 14 7 3557763 3543122 931324720 .empty .empty)
          (.empty)))
          (relRow 14 7 3865224 1771561 2432135176
          (relRow 14 7 3718814 0 1985699982
          (relRow 14 7 3704173 5314683 408481164 .empty .empty)
          (.empty))
          (relRow 14 7 5314683 322102 754210548
          (relRow 14 7 5314683 1331 2245573944 .empty .empty)
          (.empty)))))
      (relRow 14 7 8857805 161051 6685381444
        (relRow 14 7 5636785 0 3846806740
          (relRow 14 7 5329324 1771561 3172901345
          (relRow 14 7 5314683 7086244 226473975
          (relRow 14 7 5314683 3704173 1367028936 .empty .empty)
          (relRow 14 7 5316014 0 2725312158 .empty .empty))
          (relRow 14 7 5475734 3543122 2018832904
          (relRow 14 7 5475734 161051 2483394788 .empty .empty)
          (.empty)))
          (relRow 14 7 7086244 5314683 1284905076
          (relRow 14 7 7086244 1932612 4376061464
          (relRow 14 7 7086244 14641 3835885272 .empty .empty)
          (.empty))
          (relRow 14 7 7247295 1771561 6323653748
          (relRow 14 7 7100885 0 4868172558 .empty .empty)
          (.empty))))
        (relRow 14 8 0 29282 0
          (relRow 14 7 10629366 1771561 15449007680
          (relRow 14 7 9018856 0 9026310408
          (relRow 14 7 8857805 3543122 5480858578 .empty .empty)
          (.empty))
          (relRow 14 8 0 1 0
          (relRow 14 7 12400927 0 20266507032 .empty .empty)
          (.empty)))
          (relRow 14 8 0 2093663 0
          (relRow 14 8 0 1771682 0
          (relRow 14 8 0 162382 0 .empty .empty)
          (.empty))
          (relRow 14 8 0 7086244 0
          (relRow 14 8 0 3557763 0 .empty .empty)
          (.empty))))))

private def chunk24 : Table :=
  relRow 14 8 1786202 38974342 49729680
    (relRow 14 8 161051 1331 0
      (relRow 14 8 1 0 0
        (relRow 14 8 0 44289025 0
          (relRow 14 8 0 38974463 0
          (relRow 14 8 0 21260063 0
          (relRow 14 8 0 19662863 0 .empty .empty)
          (relRow 14 8 0 23191344 0 .empty .empty))
          (relRow 14 8 0 40760544 0
          (relRow 14 8 0 39296444 0 .empty .empty)
          (.empty)))
          (relRow 14 8 0 77963325 0
          (relRow 14 8 0 60394125 0
          (relRow 14 8 0 58462844 0 .empty .empty)
          (.empty))
          (relRow 14 8 0 97596906 0
          (relRow 14 8 0 81491806 0 .empty .empty)
          (.empty))))
        (relRow 14 8 14641 14641 0
          (relRow 14 8 1331 161051 0
          (relRow 14 8 121 1771561 0
          (relRow 14 8 11 19487171 0 .empty .empty)
          (relRow 14 8 121 38974342 0 .empty .empty))
          (relRow 14 8 1331 58461513 0
          (relRow 14 8 1331 21258732 0 .empty .empty)
          (.empty)))
          (relRow 14 8 14641 40745903 0
          (relRow 14 8 14641 19648222 0
          (relRow 14 8 14641 3543122 0 .empty .empty)
          (.empty))
          (relRow 14 8 29282 0 65359008
          (relRow 14 8 14641 77948684 0 .empty .empty)
          (.empty)))))
      (relRow 14 8 1771561 1786202 0
        (relRow 14 8 162382 0 76754678
          (relRow 14 8 161051 39135393 0
          (relRow 14 8 161051 19501812 0
          (relRow 14 8 161051 1932612 0 .empty .empty)
          (relRow 14 8 161051 23030293 0 .empty .empty))
          (relRow 14 8 161051 97435855 0
          (relRow 14 8 161051 60233074 0 .empty .empty)
          (.empty)))
          (relRow 14 8 322102 38974342 37081044
          (relRow 14 8 322102 1771561 24720696
          (relRow 14 8 175692 19487171 69621552 .empty .empty)
          (.empty))
          (relRow 14 8 1771561 322102 0
          (relRow 14 8 1771561 121 0 .empty .empty)
          (.empty))))
        (relRow 14 8 1771561 58622564 0
          (relRow 14 8 1771561 21419783 0
          (relRow 14 8 1771561 19488502 0
          (relRow 14 8 1771561 5314683 0 .empty .empty)
          (.empty))
          (relRow 14 8 1771561 42517464 0
          (relRow 14 8 1771561 38988983 0 .empty .empty)
          (.empty)))
          (relRow 14 8 1771682 0 133820960
          (relRow 14 8 1771561 116923026 0
          (relRow 14 8 1771561 79720245 0 .empty .empty)
          (.empty))
          (relRow 14 8 1786202 1771561 33153120
          (relRow 14 8 1772892 19487171 109649540 .empty .empty)
          (.empty))))))
    (relRow 14 8 19487171 58476154 0
      (relRow 14 8 5314683 38974342 224624400
        (relRow 14 8 3543122 19648222 35315280
          (relRow 14 8 2093663 0 361112024
          (relRow 14 8 1932612 21258732 35315280
          (relRow 14 8 1932612 161051 24720696 .empty .empty)
          (relRow 14 8 1932612 58461513 17657640 .empty .empty))
          (relRow 14 8 3543122 3543122 8408400
          (relRow 14 8 3543122 14641 33153120 .empty .empty)
          (.empty)))
          (relRow 14 8 3557763 0 442377416
          (relRow 14 8 3543122 77948684 6306300
          (relRow 14 8 3543122 40745903 25225200 .empty .empty)
          (.empty))
          (relRow 14 8 5314683 1771561 177297120
          (relRow 14 8 3704173 19487171 393565172 .empty .empty)
          (.empty))))
        (relRow 14 8 19487171 19487292 0
          (relRow 14 8 19487171 175692 0
          (relRow 14 8 19487171 11 0
          (relRow 14 8 7086244 0 1411957664 .empty .empty)
          (.empty))
          (relRow 14 8 19487171 3704173 0
          (relRow 14 8 19487171 1772892 0 .empty .empty)
          (.empty)))
          (relRow 14 8 19487171 24801854 0
          (relRow 14 8 19487171 21273373 0
          (relRow 14 8 19487171 19809273 0 .empty .empty)
          (.empty))
          (relRow 14 8 19487171 40906954 0
          (relRow 14 8 19487171 38975673 0 .empty .empty)
          (.empty)))))
      (relRow 14 8 19648222 19648222 74162088
        (relRow 14 8 19488502 38974342 164474310
          (relRow 14 8 19487182 0 525586362
          (relRow 14 8 19487171 78109735 0
          (relRow 14 8 19487171 62004635 0 .empty .empty)
          (relRow 14 8 19487171 99207416 0 .empty .empty))
          (relRow 14 8 19488502 1771561 109649540
          (relRow 14 8 19487292 19487171 401462880 .empty .empty)
          (.empty)))
          (relRow 14 8 19501812 58461513 49729680
          (relRow 14 8 19501812 21258732 99459360
          (relRow 14 8 19501812 161051 69621552 .empty .empty)
          (.empty))
          (relRow 14 8 19648222 3543122 17657640
          (relRow 14 8 19648222 14641 69621552 .empty .empty)
          (.empty))))
        (relRow 14 8 21258732 1932612 35315280
          (relRow 14 8 19662863 0 924524148
          (relRow 14 8 19648222 77948684 13243230
          (relRow 14 8 19648222 40745903 52972920 .empty .empty)
          (.empty))
          (relRow 14 8 21258732 1331 109649540
          (relRow 14 8 19809273 19487171 789378408 .empty .empty)
          (.empty)))
          (relRow 14 8 21258732 39135393 52972920
          (relRow 14 8 21258732 23030293 25225200
          (relRow 14 8 21258732 19501812 99459360 .empty .empty)
          (.empty))
          (relRow 14 8 21258732 97435855 3783780
          (relRow 14 8 21258732 60233074 25225200 .empty .empty)
          (.empty))))))

private def chunk25 : Table :=
  relRow 14 8 60233074 58461513 1423157736
    (relRow 14 8 39135393 58461513 308486178
      (relRow 14 8 38974342 19488502 328948620
        (relRow 14 8 23191344 0 2525104648
          (relRow 14 8 23030293 161051 345020676
          (relRow 14 8 21419783 1771561 343543200
          (relRow 14 8 21273373 19487171 929565000 .empty .empty)
          (relRow 14 8 21419783 38974342 428480052 .empty .empty))
          (relRow 14 8 23030293 58461513 170450280
          (relRow 14 8 23030293 21258732 407687280 .empty .empty)
          (.empty)))
          (relRow 14 8 38974342 322102 37081044
          (relRow 14 8 38974342 121 401462880
          (relRow 14 8 24801854 19487171 2434434912 .empty .empty)
          (.empty))
          (relRow 14 8 38974342 5314683 8408400
          (relRow 14 8 38974342 1786202 99459360 .empty .empty)
          (.empty))))
        (relRow 14 8 38974463 0 2618759248
          (relRow 14 8 38974342 58622564 52972920
          (relRow 14 8 38974342 38988983 149189040
          (relRow 14 8 38974342 21419783 105945840 .empty .empty)
          (relRow 14 8 38974342 42517464 37837800 .empty .empty))
          (relRow 14 8 38974342 116923026 1891890
          (relRow 14 8 38974342 79720245 18918900 .empty .empty)
          (.empty)))
          (relRow 14 8 38988983 38974342 915927012
          (relRow 14 8 38988983 1771561 775728408
          (relRow 14 8 38975673 19487171 2092599782 .empty .empty)
          (.empty))
          (relRow 14 8 39135393 21258732 757344588
          (relRow 14 8 39135393 161051 661487736 .empty .empty)
          (.empty)))))
      (relRow 14 8 58461513 1932612 790233444
        (relRow 14 8 40760544 0 4808708064
          (relRow 14 8 40745903 19648222 798966168
          (relRow 14 8 40745903 14641 861972384
          (relRow 14 8 39296444 0 4253046120 .empty .empty)
          (relRow 14 8 40745903 3543122 194194000 .empty .empty))
          (relRow 14 8 40745903 77948684 102162060
          (relRow 14 8 40745903 40745903 485044560 .empty .empty)
          (.empty)))
          (relRow 14 8 42517464 38974342 2167389224
          (relRow 14 8 42517464 1771561 2057397888
          (relRow 14 8 40906954 19487171 4102784868 .empty .empty)
          (.empty))
          (relRow 14 8 58461513 1331 2254802550
          (relRow 14 8 44289025 0 10527645736 .empty .empty)
          (.empty))))
        (relRow 14 8 58462844 0 9094341032
          (relRow 14 8 58461513 39135393 969926958
          (relRow 14 8 58461513 23030293 492131640
          (relRow 14 8 58461513 19501812 1950945360 .empty .empty)
          (.empty))
          (relRow 14 8 58461513 97435855 54864810
          (relRow 14 8 58461513 60233074 418377960 .empty .empty)
          (.empty)))
          (relRow 14 8 58622564 38974342 3577869750
          (relRow 14 8 58622564 1771561 3481787400
          (relRow 14 8 58476154 19487171 7586330388 .empty .empty)
          (.empty))
          (relRow 14 8 60233074 21258732 3961575072
          (relRow 14 8 60233074 161051 3719763684 .empty .empty)
          (.empty))))))
    (relRow 14 9 878694256 0 19621143360
      (relRow 14 8 97435855 161051 23602952100
        (relRow 14 8 77948684 77948684 812215404
          (relRow 14 8 77948684 3543122 1975484784
          (relRow 14 8 62004635 19487171 15476545448
          (relRow 14 8 60394125 0 16160675000 .empty .empty)
          (relRow 14 8 77948684 14641 8043523488 .empty .empty))
          (relRow 14 8 77948684 40745903 4292416128
          (relRow 14 8 77948684 19648222 7406243208 .empty .empty)
          (.empty)))
          (relRow 14 8 79720245 1771561 13646217312
          (relRow 14 8 78109735 19487171 23739668316
          (relRow 14 8 77963325 0 26956459296 .empty .empty)
          (.empty))
          (relRow 14 8 81491806 0 51583447480
          (relRow 14 8 79720245 38974342 12722514168 .empty .empty)
          (.empty))))
        (relRow 14 8 116923026 38974342 58016769720
          (relRow 14 8 97596906 0 74286014808
          (relRow 14 8 97435855 58461513 8084676600
          (relRow 14 8 97435855 21258732 24614619120 .empty .empty)
          (.empty))
          (relRow 14 8 116923026 1771561 67029952080
          (relRow 14 8 99207416 19487171 72447899160 .empty .empty)
          (.empty)))
          (relRow 14 8 155897368 0 727966003632
          (relRow 14 8 136410197 19487171 284269337352
          (relRow 14 8 118694587 0 206357127056 .empty .empty)
          (.empty))
          (relRow 14 9 857435524 1071794405 22702680
          (relRow 14 9 701538156 0 10743314400 .empty .empty)
          (.empty)))))
      (relRow 14 9 1500512167 19487171 171433822560
        (relRow 14 9 1110768747 0 111631090480
          (relRow 14 9 1073565966 214358881 36800683920
          (relRow 14 9 1071794405 857435524 847566720
          (relRow 14 9 896409866 214358881 20714261568 .empty .empty)
          (relRow 14 9 1071955456 0 41144179440 .empty .empty))
          (relRow 14 9 1091281576 428717762 20977036080
          (relRow 14 9 1091281576 19487171 18516257760 .empty .empty)
          (.empty)))
          (relRow 14 9 1286153286 643076643 15435660240
          (relRow 14 9 1286153286 233846052 39950951040
          (relRow 14 9 1286153286 1771561 35035640640 .empty .empty)
          (.empty))
          (relRow 14 9 1305640457 214358881 188868519840
          (relRow 14 9 1287924847 0 186579862560 .empty .empty)
          (.empty))))
        (relRow 15 5 0 1452 6594
          (relRow 14 9 1714871048 214358881 1255569194880
          (relRow 14 9 1519999338 0 801708682320
          (relRow 14 9 1500512167 428717762 175183968960 .empty .empty)
          (.empty))
          (relRow 15 5 0 1 195
          (relRow 14 9 1929229929 0 4554750354336 .empty .empty)
          (.empty)))
          (relRow 15 5 0 29403 48834
          (relRow 15 5 0 17303 53688
          (relRow 15 5 0 14652 5184 .empty .empty)
          (.empty))
          (relRow 15 5 0 73205 90027
          (relRow 15 5 0 45254 204246 .empty .empty)
          (.empty))))))

private def chunk26 : Table :=
  relRow 15 6 14641 336743 87604440
    (relRow 15 5 45254 0 1
      (relRow 15 5 14641 58564 36975
        (relRow 15 5 1452 0 1
          (relRow 15 5 1331 121 117
          (relRow 15 5 121 1331 78
          (relRow 15 5 11 14641 44 .empty .empty)
          (relRow 15 5 121 29282 759 .empty .empty))
          (relRow 15 5 1331 43923 6685
          (relRow 15 5 1331 15972 2606 .empty .empty)
          (.empty)))
          (relRow 15 5 14641 2662 2348
          (relRow 15 5 14641 11 160
          (relRow 15 5 2662 14641 44 .empty .empty)
          (.empty))
          (relRow 15 5 14641 30613 36210
          (relRow 15 5 14641 14762 4113 .empty .empty)
          (.empty))))
        (relRow 15 5 29282 15972 2906
          (relRow 15 5 15972 29282 800
          (relRow 15 5 14762 14641 45
          (relRow 15 5 14652 0 1 .empty .empty)
          (relRow 15 5 15972 1331 80 .empty .empty))
          (relRow 15 5 29282 121 123
          (relRow 15 5 17303 0 1 .empty .empty)
          (.empty)))
          (relRow 15 5 30613 14641 46
          (relRow 15 5 29403 0 1
          (relRow 15 5 29282 43923 7915 .empty .empty)
          (.empty))
          (relRow 15 5 43923 29282 882
          (relRow 15 5 43923 1331 84 .empty .empty)
          (.empty)))))
      (relRow 15 6 0 966306 4361721
        (relRow 15 6 0 161062 93890985
          (relRow 15 6 0 2662 41988195
          (relRow 15 5 73205 0 1
          (relRow 15 5 58564 14641 48 .empty .empty)
          (relRow 15 6 0 1 27195768 .empty .empty))
          (relRow 15 6 0 43923 33454880
          (relRow 15 6 0 14762 83614680 .empty .empty)
          (.empty)))
          (relRow 15 6 0 351384 129774108
          (relRow 15 6 0 322223 133380660
          (relRow 15 6 0 177023 230235174 .empty .empty)
          (.empty))
          (relRow 15 6 0 658845 51115872
          (relRow 15 6 0 484484 101759025 .empty .empty)
          (.empty))))
        (relRow 15 6 1331 175692 45353568
          (relRow 15 6 121 14641 10828092
          (relRow 15 6 11 161051 10952137
          (relRow 15 6 1 0 2673160 .empty .empty)
          (.empty))
          (relRow 15 6 1331 1331 14096508
          (relRow 15 6 121 322102 21289557 .empty .empty)
          (.empty)))
          (relRow 15 6 14641 121 19094568
          (relRow 15 6 2662 0 2689706
          (relRow 15 6 1331 483153 25110847 .empty .empty)
          (.empty))
          (relRow 15 6 14641 162382 62189790
          (relRow 15 6 14641 29282 26619600 .empty .empty)
          (.empty))))))
    (relRow 15 6 322102 162382 105227316
      (relRow 15 6 161051 805255 15580020
        (relRow 15 6 161051 11 29281375
          (relRow 15 6 29282 14641 11793380
          (relRow 15 6 14762 0 2744970
          (relRow 15 6 14641 644204 20450161 .empty .empty)
          (relRow 15 6 15972 161051 11402495 .empty .empty))
          (relRow 15 6 43923 0 2888596
          (relRow 15 6 29282 322102 23494697 .empty .empty)
          (.empty)))
          (relRow 15 6 161051 190333 130489680
          (relRow 15 6 161051 161172 102426180
          (relRow 15 6 161051 15972 89405196 .empty .empty)
          (.empty))
          (relRow 15 6 161051 497794 122487478
          (relRow 15 6 161051 323433 149445099 .empty .empty)
          (.empty))))
        (relRow 15 6 175692 175692 63361748
          (relRow 15 6 162382 14641 13853288
          (relRow 15 6 161172 161051 13632468
          (relRow 15 6 161062 0 3223007 .empty .empty)
          (.empty))
          (relRow 15 6 175692 1331 18813063
          (relRow 15 6 162382 322102 27899358 .empty .empty)
          (.empty)))
          (relRow 15 6 190333 161051 14548878
          (relRow 15 6 177023 0 3312158
          (relRow 15 6 175692 483153 36511645 .empty .empty)
          (.empty))
          (relRow 15 6 322102 29282 45764816
          (relRow 15 6 322102 121 30018216 .empty .empty)
          (.empty)))))
      (relRow 15 6 644204 14641 27010364
        (relRow 15 6 351384 0 4041700
          (relRow 15 6 323433 161051 16893525
          (relRow 15 6 322102 644204 39957861
          (relRow 15 6 322102 336743 160144272 .empty .empty)
          (relRow 15 6 322223 0 3861802 .empty .empty))
          (relRow 15 6 336743 322102 37292589
          (relRow 15 6 336743 14641 18041120 .empty .empty)
          (.empty)))
          (relRow 15 6 483153 483153 62777821
          (relRow 15 6 483153 175692 103524096
          (relRow 15 6 483153 1331 28999311 .empty .empty)
          (.empty))
          (relRow 15 6 497794 161051 21232964
          (relRow 15 6 484484 0 4608482 .empty .empty)
          (.empty))))
        (relRow 15 7 0 15972 1550566368
          (relRow 15 6 805255 161051 30398622
          (relRow 15 6 658845 0 5556992
          (relRow 15 6 644204 322102 57825033 .empty .empty)
          (.empty))
          (relRow 15 7 0 1 3003509061
          (relRow 15 6 966306 0 7519832 .empty .empty)
          (.empty)))
          (relRow 15 7 0 1771572 3040390128
          (relRow 15 7 0 336743 339759420
          (relRow 15 7 0 161172 1735882720 .empty .empty)
          (.empty))
          (relRow 15 7 0 1933943 1547605680
          (relRow 15 7 0 1800843 689325210 .empty .empty)
          (.empty))))))

private def chunk27 : Table :=
  relRow 15 7 1772892 161051 3208334926
    (relRow 15 7 161051 3557763 1535875236
      (relRow 15 7 1331 1932612 2113106052
        (relRow 15 7 0 12400927 2837835
          (relRow 15 7 0 5636785 169068900
          (relRow 15 7 0 3718814 783422640
          (relRow 15 7 0 3543243 1524540255 .empty .empty)
          (relRow 15 7 0 5316014 527304960 .empty .empty))
          (relRow 15 7 0 9018856 43243200
          (relRow 15 7 0 7100885 150765615 .empty .empty)
          (.empty)))
          (relRow 15 7 121 161051 1772543418
          (relRow 15 7 11 1771561 2521067826
          (relRow 15 7 1 0 1958350600 .empty .empty)
          (.empty))
          (relRow 15 7 1331 14641 1800728136
          (relRow 15 7 121 3543122 1523773718 .empty .empty)
          (.empty))))
        (relRow 15 7 15972 0 2113442587
          (relRow 15 7 14641 1786202 2272428189
          (relRow 15 7 14641 1331 2124818592
          (relRow 15 7 1331 5314683 618250620 .empty .empty)
          (relRow 15 7 14641 322102 769063152 .empty .empty))
          (relRow 15 7 14641 7086244 200924451
          (relRow 15 7 14641 3704173 1272884700 .empty .empty)
          (.empty)))
          (relRow 15 7 161051 175692 1851866472
          (relRow 15 7 161051 121 2837960995
          (relRow 15 7 29282 1771561 2874864714 .empty .empty)
          (.empty))
          (relRow 15 7 161051 2093663 952007060
          (relRow 15 7 161051 1772892 2958782520 .empty .empty)
          (.empty)))))
      (relRow 15 7 1771561 29282 1613100249
        (relRow 15 7 322102 14641 2668307202
          (relRow 15 7 162382 1771561 3090565880
          (relRow 15 7 161051 8857805 63618555
          (relRow 15 7 161051 5475734 604897020 .empty .empty)
          (relRow 15 7 161172 0 2318619947 .empty .empty))
          (relRow 15 7 175692 3543122 1988447214
          (relRow 15 7 175692 161051 2311949650 .empty .empty)
          (.empty)))
          (relRow 15 7 336743 0 2842297383
          (relRow 15 7 322102 5314683 910446682
          (relRow 15 7 322102 1932612 3207938764 .empty .empty)
          (.empty))
          (relRow 15 7 1771561 11 4964526324
          (relRow 15 7 483153 1771561 4269894918 .empty .empty)
          (.empty))))
        (relRow 15 7 1771561 3865224 1082083080
          (relRow 15 7 1771561 1771682 5468875730
          (relRow 15 7 1771561 483153 362835320
          (relRow 15 7 1771561 162382 3455661888 .empty .empty)
          (.empty))
          (relRow 15 7 1771561 3544453 2996557776
          (relRow 15 7 1771561 1947253 3570359220 .empty .empty)
          (.empty)))
          (relRow 15 7 1771561 10629366 31351320
          (relRow 15 7 1771561 7247295 391320930
          (relRow 15 7 1771561 5329324 1152271575 .empty .empty)
          (.empty))
          (relRow 15 7 1771682 1771561 4356249494
          (relRow 15 7 1771572 0 3215761920 .empty .empty)
          (.empty))))))
    (relRow 15 7 3557763 161051 5748904530
      (relRow 15 7 2093663 161051 4506417410
        (relRow 15 7 1932612 322102 1833412848
          (relRow 15 7 1786202 5314683 1244333613
          (relRow 15 7 1786202 14641 3444703827
          (relRow 15 7 1772892 3543122 2813559081 .empty .empty)
          (relRow 15 7 1786202 1932612 4277557668 .empty .empty))
          (relRow 15 7 1932612 1331 4464155320
          (relRow 15 7 1800843 0 3558120414 .empty .empty)
          (.empty)))
          (relRow 15 7 1932612 7086244 472142034
          (relRow 15 7 1932612 3704173 3050769916
          (relRow 15 7 1932612 1786202 5132281995 .empty .empty)
          (.empty))
          (relRow 15 7 1947253 1771561 5428963309
          (relRow 15 7 1933943 0 3798721400 .empty .empty)
          (.empty))))
        (relRow 15 7 3543122 2093663 3662642260
          (relRow 15 7 3543122 121 7701812805
          (relRow 15 7 2254714 0 4989805872
          (relRow 15 7 2093663 3543122 3959789393 .empty .empty)
          (.empty))
          (relRow 15 7 3543122 1772892 9050227032
          (relRow 15 7 3543122 175692 6163859280 .empty .empty)
          (.empty)))
          (relRow 15 7 3543122 8857805 240710925
          (relRow 15 7 3543122 5475734 2301948900
          (relRow 15 7 3543122 3557763 5322780744 .empty .empty)
          (.empty))
          (relRow 15 7 3544453 1771561 7377202266
          (relRow 15 7 3543243 0 5177535165 .empty .empty)
          (.empty)))))
      (relRow 15 7 5329324 1771561 12446894439
        (relRow 15 7 5314683 1331 11351353896
          (relRow 15 7 3704173 5314683 2567209484
          (relRow 15 7 3704173 14641 6786786342
          (relRow 15 7 3557763 3543122 5134095540 .empty .empty)
          (relRow 15 7 3704173 1932612 8840673236 .empty .empty))
          (relRow 15 7 3865224 1771561 9874806104
          (relRow 15 7 3718814 0 6213608977 .empty .empty)
          (.empty)))
          (relRow 15 7 5314683 3704173 9177424524
          (relRow 15 7 5314683 1786202 14217862167
          (relRow 15 7 5314683 322102 5316466560 .empty .empty)
          (.empty))
          (relRow 15 7 5316014 0 8225104690
          (relRow 15 7 5314683 7086244 1431858690 .empty .empty)
          (.empty))))
        (relRow 15 7 7086244 5314683 6666628746
          (relRow 15 7 5636785 0 10549703610
          (relRow 15 7 5475734 3543122 9698102031
          (relRow 15 7 5475734 161051 10668433378 .empty .empty)
          (.empty))
          (relRow 15 7 7086244 1932612 22489047372
          (relRow 15 7 7086244 14641 16250472366 .empty .empty)
          (.empty)))
          (relRow 15 7 8857805 161051 24061365978
          (relRow 15 7 7247295 1771561 21795093718
          (relRow 15 7 7100885 0 13064743179 .empty .empty)
          (.empty))
          (relRow 15 7 9018856 0 21538967092
          (relRow 15 7 8857805 3543122 22514381373 .empty .empty)
          (.empty))))))

private def chunk28 : Table :=
  relRow 15 8 1771561 19488502 822371550
    (relRow 15 8 121 38974342 1505485800
      (relRow 15 8 0 38974463 0
        (relRow 15 8 0 3557763 0
          (relRow 15 8 0 162382 0
          (relRow 15 8 0 1 0
          (relRow 15 7 12400927 0 42614328270 .empty .empty)
          (relRow 15 8 0 29282 0 .empty .empty))
          (relRow 15 8 0 2093663 0
          (relRow 15 8 0 1771682 0 .empty .empty)
          (.empty)))
          (relRow 15 8 0 19662863 0
          (relRow 15 8 0 19487182 0
          (relRow 15 8 0 7086244 0 .empty .empty)
          (.empty))
          (relRow 15 8 0 23191344 0
          (relRow 15 8 0 21260063 0 .empty .empty)
          (.empty))))
        (relRow 15 8 0 81491806 0
          (relRow 15 8 0 58462844 0
          (relRow 15 8 0 40760544 0
          (relRow 15 8 0 39296444 0 .empty .empty)
          (relRow 15 8 0 44289025 0 .empty .empty))
          (relRow 15 8 0 77963325 0
          (relRow 15 8 0 60394125 0 .empty .empty)
          (.empty)))
          (relRow 15 8 1 0 5432772352
          (relRow 15 8 0 118694587 0
          (relRow 15 8 0 97596906 0 .empty .empty)
          (.empty))
          (relRow 15 8 121 1771561 1003657200
          (relRow 15 8 11 19487171 3941897715 .empty .empty)
          (.empty)))))
      (relRow 15 8 161051 23030293 132432300
        (relRow 15 8 14641 40745903 372972600
          (relRow 15 8 14641 14641 490192560
          (relRow 15 8 1331 21258732 822371550
          (relRow 15 8 1331 161051 575660085 .empty .empty)
          (relRow 15 8 1331 58461513 411185775 .empty .empty))
          (relRow 15 8 14641 19648222 522161640
          (relRow 15 8 14641 3543122 124324200 .empty .empty)
          (.empty)))
          (relRow 15 8 161051 1331 575660085
          (relRow 15 8 29282 0 7624304296
          (relRow 15 8 14641 77948684 93243150 .empty .empty)
          (.empty))
          (relRow 15 8 161051 19501812 522161640
          (relRow 15 8 161051 1932612 185405220 .empty .empty)
          (.empty))))
        (relRow 15 8 322102 1771561 2028605124
          (relRow 15 8 161051 97435855 19864845
          (relRow 15 8 161051 60233074 132432300
          (relRow 15 8 161051 39135393 278107830 .empty .empty)
          (.empty))
          (relRow 15 8 175692 19487171 6008376480
          (relRow 15 8 162382 0 8007145410 .empty .empty)
          (.empty)))
          (relRow 15 8 1771561 322102 92702610
          (relRow 15 8 1771561 121 1003657200
          (relRow 15 8 322102 38974342 2533737024 .empty .empty)
          (.empty))
          (relRow 15 8 1771561 5314683 21021000
          (relRow 15 8 1771561 1786202 248648400 .empty .empty)
          (.empty))))))
    (relRow 15 8 19487171 11 3941897715
      (relRow 15 8 1932612 58461513 901245345
        (relRow 15 8 1771682 0 9695917272
          (relRow 15 8 1771561 58622564 132432300
          (relRow 15 8 1771561 38988983 372972600
          (relRow 15 8 1771561 21419783 264864600 .empty .empty)
          (relRow 15 8 1771561 42517464 94594500 .empty .empty))
          (relRow 15 8 1771561 116923026 4729725
          (relRow 15 8 1771561 79720245 47297250 .empty .empty)
          (.empty)))
          (relRow 15 8 1786202 38974342 2918001450
          (relRow 15 8 1786202 1771561 2405471900
          (relRow 15 8 1772892 19487171 7210035105 .empty .empty)
          (.empty))
          (relRow 15 8 1932612 21258732 2203871670
          (relRow 15 8 1932612 161051 1942589922 .empty .empty)
          (.empty))))
        (relRow 15 8 3543122 77948684 270720450
          (relRow 15 8 3543122 3543122 529929400
          (relRow 15 8 3543122 14641 2502971120
          (relRow 15 8 2093663 0 15586771644 .empty .empty)
          (.empty))
          (relRow 15 8 3543122 40745903 1309908600
          (relRow 15 8 3543122 19648222 2235793560 .empty .empty)
          (.empty)))
          (relRow 15 8 5314683 1771561 6394698960
          (relRow 15 8 3704173 19487171 13688514334
          (relRow 15 8 3557763 0 17306192900 .empty .empty)
          (.empty))
          (relRow 15 8 7086244 0 36083405232
          (relRow 15 8 5314683 38974342 6599283600 .empty .empty)
          (.empty)))))
      (relRow 15 8 19487171 99207416 28378350
        (relRow 15 8 19487171 24801854 63063000
          (relRow 15 8 19487171 19487292 3010971600
          (relRow 15 8 19487171 1772892 822371550
          (relRow 15 8 19487171 175692 522161640 .empty .empty)
          (relRow 15 8 19487171 3704173 132432300 .empty .empty))
          (relRow 15 8 19487171 21273373 745945200
          (relRow 15 8 19487171 19809273 278107830 .empty .empty)
          (.empty)))
          (relRow 15 8 19487171 58476154 372972600
          (relRow 15 8 19487171 40906954 397296900
          (relRow 15 8 19487171 38975673 1233557325 .empty .empty)
          (.empty))
          (relRow 15 8 19487171 78109735 99324225
          (relRow 15 8 19487171 62004635 94594500 .empty .empty)
          (.empty))))
        (relRow 15 8 19501812 161051 4545693240
          (relRow 15 8 19487292 19487171 14467841280
          (relRow 15 8 19487182 0 18616903150
          (relRow 15 8 19487171 136410197 2027025 .empty .empty)
          (.empty))
          (relRow 15 8 19488502 38974342 6010677855
          (relRow 15 8 19488502 1771561 5563731110 .empty .empty)
          (.empty)))
          (relRow 15 8 19648222 14641 4918374192
          (relRow 15 8 19501812 58461513 1821409590
          (relRow 15 8 19501812 21258732 4788792060 .empty .empty)
          (.empty))
          (relRow 15 8 19648222 19648222 4231519110
          (relRow 15 8 19648222 3543122 991710720 .empty .empty)
          (.empty))))))

private def chunk29 : Table :=
  relRow 15 8 58461513 19501812 43739209080
    (relRow 15 8 38974342 38988983 6213359880
      (relRow 15 8 21419783 1771561 10873105208
        (relRow 15 8 21258732 23030293 1264563300
          (relRow 15 8 21258732 1331 6824985565
          (relRow 15 8 19662863 0 26009844844
          (relRow 15 8 19648222 77948684 477431955 .empty .empty)
          (relRow 15 8 19809273 19487171 21474820242 .empty .empty))
          (relRow 15 8 21258732 19501812 5530750680
          (relRow 15 8 21258732 1932612 2125673550 .empty .empty)
          (.empty)))
          (relRow 15 8 21258732 97435855 131486355
          (relRow 15 8 21258732 60233074 1044143100
          (relRow 15 8 21258732 39135393 2574276705 .empty .empty)
          (.empty))
          (relRow 15 8 21273373 19487171 23961176890
          (relRow 15 8 21260063 0 30052521060 .empty .empty)
          (.empty))))
        (relRow 15 8 38974342 121 17161913040
          (relRow 15 8 23030293 58461513 3882458580
          (relRow 15 8 23030293 161051 11386987326
          (relRow 15 8 21419783 38974342 10636488681 .empty .empty)
          (relRow 15 8 23030293 21258732 11344735480 .empty .empty))
          (relRow 15 8 24801854 19487171 47108153088
          (relRow 15 8 23191344 0 51898305424 .empty .empty)
          (.empty)))
          (relRow 15 8 38974342 5314683 434233800
          (relRow 15 8 38974342 1786202 5369775600
          (relRow 15 8 38974342 322102 2216127060 .empty .empty)
          (.empty))
          (relRow 15 8 38974342 21419783 5196571380
          (relRow 15 8 38974342 19488502 13986601650 .empty .empty)
          (.empty)))))
      (relRow 15 8 40745903 14641 23769613216
        (relRow 15 8 38988983 1771561 19921438500
          (relRow 15 8 38974342 116923026 61486425
          (relRow 15 8 38974342 58622564 2108916810
          (relRow 15 8 38974342 42517464 1633331700 .empty .empty)
          (relRow 15 8 38974342 79720245 695945250 .empty .empty))
          (relRow 15 8 38975673 19487171 42445162015
          (relRow 15 8 38974463 0 51920791548 .empty .empty)
          (.empty)))
          (relRow 15 8 39135393 21258732 18672828270
          (relRow 15 8 39135393 161051 18736273518
          (relRow 15 8 38988983 38974342 18778391970 .empty .empty)
          (.empty))
          (relRow 15 8 39296444 0 73881789384
          (relRow 15 8 39135393 58461513 6250650315 .empty .empty)
          (.empty))))
        (relRow 15 8 40906954 19487171 69468162836
          (relRow 15 8 40745903 40745903 11072732580
          (relRow 15 8 40745903 19648222 20523730290
          (relRow 15 8 40745903 3543122 5361724480 .empty .empty)
          (.empty))
          (relRow 15 8 40760544 0 81062315256
          (relRow 15 8 40745903 77948684 1976124150 .empty .empty)
          (.empty)))
          (relRow 15 8 44289025 0 149656421904
          (relRow 15 8 42517464 38974342 35209711008
          (relRow 15 8 42517464 1771561 40253166760 .empty .empty)
          (.empty))
          (relRow 15 8 58461513 1932612 20645013690
          (relRow 15 8 58461513 1331 51057834075 .empty .empty)
          (.empty))))))
    (relRow 15 8 97435855 21258732 291900301200
      (relRow 15 8 62004635 19487171 197305873732
        (relRow 15 8 58622564 1771561 60825949668
          (relRow 15 8 58461513 97435855 961215255
          (relRow 15 8 58461513 39135393 20960581005
          (relRow 15 8 58461513 23030293 11525836140 .empty .empty)
          (relRow 15 8 58461513 60233074 8358910560 .empty .empty))
          (relRow 15 8 58476154 19487171 111393553410
          (relRow 15 8 58462844 0 130094813028 .empty .empty)
          (.empty)))
          (relRow 15 8 60233074 21258732 65622147120
          (relRow 15 8 60233074 161051 66682350996
          (relRow 15 8 58622564 38974342 52733679885 .empty .empty)
          (.empty))
          (relRow 15 8 60394125 0 205785919296
          (relRow 15 8 60233074 58461513 20224568910 .empty .empty)
          (.empty))))
        (relRow 15 8 77963325 0 306979593364
          (relRow 15 8 77948684 19648222 114947004060
          (relRow 15 8 77948684 3543122 33424340040
          (relRow 15 8 77948684 14641 127265812080 .empty .empty)
          (.empty))
          (relRow 15 8 77948684 77948684 10372463010
          (relRow 15 8 77948684 40745903 62444753280 .empty .empty)
          (.empty)))
          (relRow 15 8 79720245 38974342 147140683860
          (relRow 15 8 79720245 1771561 180373478408
          (relRow 15 8 78109735 19487171 277879108302 .empty .empty)
          (.empty))
          (relRow 15 8 97435855 161051 291107423310
          (relRow 15 8 81491806 0 529084630120 .empty .empty)
          (.empty)))))
      (relRow 15 9 646619765 0 113374260240
        (relRow 15 8 136410197 19487171 2282061063240
          (relRow 15 8 116923026 1771561 676761138960
          (relRow 15 8 97596906 0 708283983960
          (relRow 15 8 97435855 58461513 85041383700 .empty .empty)
          (relRow 15 8 99207416 19487171 706587108020 .empty .empty))
          (relRow 15 8 118694587 0 1690011750960
          (relRow 15 8 116923026 38974342 530314450380 .empty .empty)
          (.empty)))
          (relRow 15 9 469463665 0 62387016096
          (relRow 15 9 292307565 0 33453707040
          (relRow 15 8 155897368 0 5023517283168 .empty .empty)
          (.empty))
          (relRow 15 9 643076643 1286153286 28378350
          (relRow 15 9 487179275 214358881 62296678080 .empty .empty)
          (.empty))))
        (relRow 15 9 857435524 1071794405 1135134000
          (relRow 15 9 682050985 19487171 53545390080
          (relRow 15 9 664335375 214358881 111577289460
          (relRow 15 9 662724865 0 131782003560 .empty .empty)
          (.empty))
          (relRow 15 9 701538156 0 355705989552
          (relRow 15 9 682050985 428717762 59374234920 .empty .empty)
          (.empty)))
          (relRow 15 9 859207085 19487171 95353767600
          (relRow 15 9 857596575 214358881 226512708240
          (relRow 15 9 857450165 0 281512095060 .empty .empty)
          (.empty))
          (relRow 15 9 876922695 1771561 99562619520
          (relRow 15 9 859207085 428717762 103621059360 .empty .empty)
          (.empty))))))

private def chunk30 : Table :=
  relRow 16 5 43923 29282 48
    (relRow 16 5 0 14652 336
      (relRow 15 9 1110768747 0 2460491079960
        (relRow 15 9 1071794405 448204933 118567088640
          (relRow 15 9 1071794405 161051 227784866400
          (relRow 15 9 878694256 0 590530968360
          (relRow 15 9 876922695 643076643 40353833520 .empty .empty)
          (relRow 15 9 896409866 214358881 560999078640 .empty .empty))
          (relRow 15 9 1071794405 216130442 205575552000
          (relRow 15 9 1071794405 38974342 52714137840 .empty .empty)
          (.empty)))
          (relRow 15 9 1073565966 214358881 918268909740
          (relRow 15 9 1071955456 0 1088406284160
          (relRow 15 9 1071794405 857435524 22902139260 .empty .empty)
          (.empty))
          (relRow 15 9 1091281576 428717762 478781284800
          (relRow 15 9 1091281576 19487171 487918485600 .empty .empty)
          (.empty))))
        (relRow 15 9 1500512167 428717762 2882045602800
          (relRow 15 9 1287924847 0 3804361592880
          (relRow 15 9 1286153286 233846052 900547502400
          (relRow 15 9 1286153286 1771561 870769088280 .empty .empty)
          (relRow 15 9 1286153286 643076643 305354649600 .empty .empty))
          (relRow 15 9 1500512167 19487171 3203576397840
          (relRow 15 9 1305640457 214358881 3569293509600 .empty .empty)
          (.empty)))
          (relRow 15 9 1929229929 0 60827928804720
          (relRow 15 9 1714871048 214358881 18330247484640
          (relRow 15 9 1519999338 0 13263701269560 .empty .empty)
          (.empty))
          (relRow 16 5 0 1452 468
          (relRow 16 5 0 1 5 .empty .empty)
          (.empty)))))
      (relRow 16 5 14641 2662 160
        (relRow 16 5 121 29282 45
          (relRow 16 5 0 73205 36975
          (relRow 16 5 0 29403 6390
          (relRow 16 5 0 17303 7560 .empty .empty)
          (relRow 16 5 0 45254 49580 .empty .empty))
          (relRow 16 5 121 1331 2
          (relRow 16 5 11 14641 1 .empty .empty)
          (.empty)))
          (relRow 16 5 1331 43923 800
          (relRow 16 5 1331 15972 168
          (relRow 16 5 1331 121 3 .empty .empty)
          (.empty))
          (relRow 16 5 14641 11 4
          (relRow 16 5 2662 14641 1 .empty .empty)
          (.empty))))
        (relRow 16 5 15972 29282 46
          (relRow 16 5 14641 58564 7915
          (relRow 16 5 14641 30613 4506
          (relRow 16 5 14641 14762 258 .empty .empty)
          (.empty))
          (relRow 16 5 15972 1331 2
          (relRow 16 5 14762 14641 1 .empty .empty)
          (.empty)))
          (relRow 16 5 29282 43923 882
          (relRow 16 5 29282 15972 176
          (relRow 16 5 29282 121 3 .empty .empty)
          (.empty))
          (relRow 16 5 43923 1331 2
          (relRow 16 5 30613 14641 1 .empty .empty)
          (.empty))))))
    (relRow 16 6 14641 644204 36961780
      (relRow 16 6 1 0 921048
        (relRow 16 6 0 177023 349845480
          (relRow 16 6 0 14762 81501504
          (relRow 16 6 0 1 16038960
          (relRow 16 5 58564 14641 1 .empty .empty)
          (relRow 16 6 0 2662 42289524 .empty .empty))
          (relRow 16 6 0 161062 84042060
          (relRow 16 6 0 43923 53239200 .empty .empty)
          (.empty)))
          (relRow 16 6 0 484484 224777640
          (relRow 16 6 0 351384 305698560
          (relRow 16 6 0 322223 187584408 .empty .empty)
          (.empty))
          (relRow 16 6 0 966306 15580020
          (relRow 16 6 0 658845 163387800 .empty .empty)
          (.empty))))
        (relRow 16 6 1331 483153 29208120
          (relRow 16 6 121 322102 15904716
          (relRow 16 6 121 14641 5928720
          (relRow 16 6 11 161051 5427110 .empty .empty)
          (.empty))
          (relRow 16 6 1331 175692 37485768
          (relRow 16 6 1331 1331 8131140 .empty .empty)
          (.empty)))
          (relRow 16 6 14641 29282 23640448
          (relRow 16 6 14641 121 10985064
          (relRow 16 6 2662 0 922878 .empty .empty)
          (.empty))
          (relRow 16 6 14641 336743 110963880
          (relRow 16 6 14641 162382 53118216 .empty .empty)
          (.empty)))))
      (relRow 16 6 161062 0 1052815
        (relRow 16 6 161051 15972 79192584
          (relRow 16 6 29282 322102 16861236
          (relRow 16 6 15972 161051 5543046
          (relRow 16 6 14762 0 933340 .empty .empty)
          (relRow 16 6 29282 14641 6221184 .empty .empty))
          (relRow 16 6 161051 11 16115230
          (relRow 16 6 43923 0 957924 .empty .empty)
          (.empty)))
          (relRow 16 6 161051 323433 188974224
          (relRow 16 6 161051 190333 172542000
          (relRow 16 6 161051 161172 84553272 .empty .empty)
          (.empty))
          (relRow 16 6 161051 805255 40047888
          (relRow 16 6 161051 497794 233371808 .empty .empty)
          (.empty))))
        (relRow 16 6 175692 483153 38755936
          (relRow 16 6 162382 322102 19460802
          (relRow 16 6 162382 14641 7108776
          (relRow 16 6 161172 161051 6371028 .empty .empty)
          (.empty))
          (relRow 16 6 175692 175692 48041392
          (relRow 16 6 175692 1331 10002726 .empty .empty)
          (.empty)))
          (relRow 16 6 322102 121 15452712
          (relRow 16 6 190333 161051 6604660
          (relRow 16 6 177023 0 1066983 .empty .empty)
          (.empty))
          (relRow 16 6 322102 162382 79785780
          (relRow 16 6 322102 29282 36140624 .empty .empty)
          (.empty))))))

private def chunk31 : Table :=
  relRow 16 7 161051 5475734 5076126768
    (relRow 16 7 0 3718814 10460763792
      (relRow 16 6 644204 322102 33993948
        (relRow 16 6 483153 1331 13900176
          (relRow 16 6 336743 14641 8619056
          (relRow 16 6 322223 0 1198722
          (relRow 16 6 322102 644204 63301906 .empty .empty)
          (relRow 16 6 323433 161051 7453908 .empty .empty))
          (relRow 16 6 351384 0 1227150
          (relRow 16 6 336743 322102 24139152 .empty .empty)
          (.empty)))
          (relRow 16 6 484484 0 1360737
          (relRow 16 6 483153 483153 59601240
          (relRow 16 6 483153 175692 70529760 .empty .empty)
          (.empty))
          (relRow 16 6 644204 14641 11752944
          (relRow 16 6 497794 161051 8796972 .empty .empty)
          (.empty))))
        (relRow 16 7 0 336743 6010922400
          (relRow 16 7 0 1 13708454200
          (relRow 16 6 805255 161051 11562780
          (relRow 16 6 658845 0 1553304 .empty .empty)
          (relRow 16 6 966306 0 1944810 .empty .empty))
          (relRow 16 7 0 161172 14538639080
          (relRow 16 7 0 15972 13577368320 .empty .empty)
          (.empty)))
          (relRow 16 7 0 1933943 17825651136
          (relRow 16 7 0 1800843 8430384816
          (relRow 16 7 0 1771572 20090933280 .empty .empty)
          (.empty))
          (relRow 16 7 0 3543243 13087744320
          (relRow 16 7 0 2254714 2266849440 .empty .empty)
          (.empty)))))
      (relRow 16 7 14641 1331 8754380368
        (relRow 16 7 11 1771561 8522794560
          (relRow 16 7 0 9018856 518558040
          (relRow 16 7 0 5636785 2291877120
          (relRow 16 7 0 5316014 5469560256 .empty .empty)
          (relRow 16 7 0 7100885 1755044928 .empty .empty))
          (relRow 16 7 1 0 4792980424
          (relRow 16 7 0 12400927 31351320 .empty .empty)
          (.empty)))
          (relRow 16 7 1331 14641 7154486304
          (relRow 16 7 121 3543122 7003516070
          (relRow 16 7 121 161051 6634075000 .empty .empty)
          (.empty))
          (relRow 16 7 1331 5314683 3614997552
          (relRow 16 7 1331 1932612 11322828560 .empty .empty)
          (.empty))))
        (relRow 16 7 29282 1771561 9197232408
          (relRow 16 7 14641 3704173 9080243760
          (relRow 16 7 14641 1786202 12835045392
          (relRow 16 7 14641 322102 4954402688 .empty .empty)
          (.empty))
          (relRow 16 7 15972 0 4994033672
          (relRow 16 7 14641 7086244 1411991172 .empty .empty)
          (.empty)))
          (relRow 16 7 161051 1772892 17093180160
          (relRow 16 7 161051 175692 12502698528
          (relRow 16 7 161051 121 11686990720 .empty .empty)
          (.empty))
          (relRow 16 7 161051 3557763 11402900712
          (relRow 16 7 161051 2093663 8508838592 .empty .empty)
          (.empty))))))
    (relRow 16 7 1772892 3543122 11384818764
      (relRow 16 7 1771561 162382 21845265024
        (relRow 16 7 322102 1932612 15329986880
          (relRow 16 7 175692 161051 7920866280
          (relRow 16 7 161172 0 5369017644
          (relRow 16 7 161051 8857805 498312360 .empty .empty)
          (relRow 16 7 162382 1771561 9767120928 .empty .empty))
          (relRow 16 7 322102 14641 9465430272
          (relRow 16 7 175692 3543122 8449472272 .empty .empty)
          (.empty)))
          (relRow 16 7 483153 1771561 12294170016
          (relRow 16 7 336743 0 6151144544
          (relRow 16 7 322102 5314683 4924829152 .empty .empty)
          (.empty))
          (relRow 16 7 1771561 29282 10376099676
          (relRow 16 7 1771561 11 19321767288 .empty .empty)
          (.empty))))
        (relRow 16 7 1771561 5329324 9157540608
          (relRow 16 7 1771561 1947253 29491331448
          (relRow 16 7 1771561 1771682 29576951260
          (relRow 16 7 1771561 483153 3700280576 .empty .empty)
          (.empty))
          (relRow 16 7 1771561 3865224 9893956200
          (relRow 16 7 1771561 3544453 20437844016 .empty .empty)
          (.empty)))
          (relRow 16 7 1771572 0 7119045348
          (relRow 16 7 1771561 10629366 245072646
          (relRow 16 7 1771561 7247295 3297348840 .empty .empty)
          (.empty))
          (relRow 16 7 1772892 161051 10517767784
          (relRow 16 7 1771682 1771561 13136678944 .empty .empty)
          (.empty)))))
      (relRow 16 7 2093663 3543122 14699517304
        (relRow 16 7 1932612 1786202 24200503680
          (relRow 16 7 1800843 0 7546488776
          (relRow 16 7 1786202 1932612 19474967744
          (relRow 16 7 1786202 14641 11830871784 .empty .empty)
          (relRow 16 7 1786202 5314683 6361420014 .empty .empty))
          (relRow 16 7 1932612 322102 9500447488
          (relRow 16 7 1932612 1331 15617016368 .empty .empty)
          (.empty)))
          (relRow 16 7 1933943 0 7960454780
          (relRow 16 7 1932612 7086244 2833217304
          (relRow 16 7 1932612 3704173 18041110560 .empty .empty)
          (.empty))
          (relRow 16 7 2093663 161051 13415791192
          (relRow 16 7 1947253 1771561 15250087712 .empty .empty)
          (.empty))))
        (relRow 16 7 3543122 3557763 30224316060
          (relRow 16 7 3543122 175692 31229331840
          (relRow 16 7 3543122 121 26040129560
          (relRow 16 7 2254714 0 9658430028 .empty .empty)
          (.empty))
          (relRow 16 7 3543122 2093663 23518340608
          (relRow 16 7 3543122 1772892 41331776640 .empty .empty)
          (.empty)))
          (relRow 16 7 3543243 0 10436222584
          (relRow 16 7 3543122 8857805 1489189056
          (relRow 16 7 3543122 5475734 14761281936 .empty .empty)
          (.empty))
          (relRow 16 7 3557763 161051 16665640312
          (relRow 16 7 3544453 1771561 20000389864 .empty .empty)
          (.empty))))))

private def chunk32 : Table :=
  relRow 16 8 121 38974342 38785804320
    (relRow 16 8 0 1 43462178816
      (relRow 16 7 5475734 161051 27405653832
        (relRow 16 7 5314683 322102 22196133632
          (relRow 16 7 3718814 0 11800872716
          (relRow 16 7 3704173 1932612 34752470688
          (relRow 16 7 3704173 14641 20316539688 .empty .empty)
          (relRow 16 7 3704173 5314683 11615746192 .empty .empty))
          (relRow 16 7 5314683 1331 33598361968
          (relRow 16 7 3865224 1771561 24663011512 .empty .empty)
          (.empty)))
          (relRow 16 7 5314683 7086244 7187860188
          (relRow 16 7 5314683 3704173 44293863216
          (relRow 16 7 5314683 1786202 55569255648 .empty .empty)
          (.empty))
          (relRow 16 7 5329324 1771561 30423022320
          (relRow 16 7 5316014 0 15152589656 .empty .empty)
          (.empty))))
        (relRow 16 7 7247295 1771561 47900619728
          (relRow 16 7 7086244 1932612 75478427552
          (relRow 16 7 5636785 0 18090945344
          (relRow 16 7 5475734 3543122 31066374400 .empty .empty)
          (relRow 16 7 7086244 14641 42068771184 .empty .empty))
          (relRow 16 7 7100885 0 22000378232
          (relRow 16 7 7086244 5314683 26129020416 .empty .empty)
          (.empty)))
          (relRow 16 7 9018856 0 32995730564
          (relRow 16 7 8857805 3543122 63354657840
          (relRow 16 7 8857805 161051 54240406360 .empty .empty)
          (.empty))
          (relRow 16 7 12400927 0 58711442504
          (relRow 16 7 10629366 1771561 90334447944 .empty .empty)
          (.empty)))))
      (relRow 16 8 0 40760544 2983780800
        (relRow 16 8 0 19487182 31535181720
          (relRow 16 8 0 2093663 741620880
          (relRow 16 8 0 162382 4605280680
          (relRow 16 8 0 29282 1960770240 .empty .empty)
          (relRow 16 8 0 1771682 8029257600 .empty .empty))
          (relRow 16 8 0 7086244 42042000
          (relRow 16 8 0 3557763 994593600 .empty .empty)
          (.empty)))
          (relRow 16 8 0 23191344 1059458400
          (relRow 16 8 0 21260063 6578972400
          (relRow 16 8 0 19662863 4177293120 .empty .empty)
          (.empty))
          (relRow 16 8 0 39296444 1112431320
          (relRow 16 8 0 38974463 12043886400 .empty .empty)
          (.empty))))
        (relRow 16 8 0 97596906 158918760
          (relRow 16 8 0 60394125 1059458400
          (relRow 16 8 0 58462844 3289486200
          (relRow 16 8 0 44289025 252252000 .empty .empty)
          (.empty))
          (relRow 16 8 0 81491806 189189000
          (relRow 16 8 0 77963325 745945200 .empty .empty)
          (.empty)))
          (relRow 16 8 1 0 114649870816
          (relRow 16 8 0 155897368 2027025
          (relRow 16 8 0 118694587 37837800 .empty .empty)
          (.empty))
          (relRow 16 8 121 1771561 43066226624
          (relRow 16 8 11 19487171 91813565023 .empty .empty)
          (.empty))))))
    (relRow 16 8 1771561 21419783 14775720960
      (relRow 16 8 161051 23030293 6735488760
        (relRow 16 8 14641 40745903 15436321680
          (relRow 16 8 14641 14641 38771432608
          (relRow 16 8 1331 21258732 34777458680
          (relRow 16 8 1331 161051 37436301537 .empty .empty)
          (relRow 16 8 1331 58461513 11569548900 .empty .empty))
          (relRow 16 8 14641 19648222 30443526960
          (relRow 16 8 14641 3543122 6828118960 .empty .empty)
          (.empty)))
          (relRow 16 8 161051 1331 45032032745
          (relRow 16 8 29282 0 135143165080
          (relRow 16 8 14641 77948684 2805462660 .empty .empty)
          (.empty))
          (relRow 16 8 161051 19501812 33629006352
          (relRow 16 8 161051 1932612 12113455536 .empty .empty)
          (.empty))))
        (relRow 16 8 322102 38974342 53295415494
          (relRow 16 8 162382 0 140858236764
          (relRow 16 8 161051 60233074 5298132840
          (relRow 16 8 161051 39135393 14304169152 .empty .empty)
          (relRow 16 8 161051 97435855 623512890 .empty .empty))
          (relRow 16 8 322102 1771561 63546209984
          (relRow 16 8 175692 19487171 117999991852 .empty .empty)
          (.empty)))
          (relRow 16 8 1771561 1786202 16175435520
          (relRow 16 8 1771561 322102 6517094976
          (relRow 16 8 1771561 121 61215893760 .empty .empty)
          (.empty))
          (relRow 16 8 1771561 19488502 45924241600
          (relRow 16 8 1771561 5314683 1197996800 .empty .empty)
          (.empty)))))
      (relRow 16 8 2093663 0 219853639776
        (relRow 16 8 1772892 19487171 135102615000
          (relRow 16 8 1771561 79720245 1801800000
          (relRow 16 8 1771561 42517464 4391587200
          (relRow 16 8 1771561 38988983 18784671360 .empty .empty)
          (relRow 16 8 1771561 58622564 5881075200 .empty .empty))
          (relRow 16 8 1771682 0 163996139072
          (relRow 16 8 1771561 116923026 151351200 .empty .empty)
          (.empty)))
          (relRow 16 8 1932612 161051 67687216608
          (relRow 16 8 1786202 38974342 59007085168
          (relRow 16 8 1786202 1771561 70368408608 .empty .empty)
          (.empty))
          (relRow 16 8 1932612 58461513 18845037120
          (relRow 16 8 1932612 21258732 61212279936 .empty .empty)
          (.empty))))
        (relRow 16 8 3557763 0 240059296384
          (relRow 16 8 3543122 19648222 66468735552
          (relRow 16 8 3543122 3543122 16710587200
          (relRow 16 8 3543122 14641 83416552064 .empty .empty)
          (.empty))
          (relRow 16 8 3543122 77948684 5502697200
          (relRow 16 8 3543122 40745903 32984211520 .empty .empty)
          (.empty)))
          (relRow 16 8 5314683 38974342 106239716400
          (relRow 16 8 5314683 1771561 135370592864
          (relRow 16 8 3704173 19487171 212520264160 .empty .empty)
          (.empty))
          (relRow 16 8 19487171 11 133321831111
          (relRow 16 8 7086244 0 411017727104 .empty .empty)
          (.empty))))))

private def chunk33 : Table :=
  relRow 16 8 38974342 42517464 36342674160
    (relRow 16 8 19662863 0 321718198440
      (relRow 16 8 19487171 136410197 64324260
        (relRow 16 8 19487171 38975673 45564531180
          (relRow 16 8 19487171 19809273 15600009600
          (relRow 16 8 19487171 3704173 7566238680
          (relRow 16 8 19487171 1772892 43204509400 .empty .empty)
          (relRow 16 8 19487171 19487292 107009350848 .empty .empty))
          (relRow 16 8 19487171 24801854 3101498400
          (relRow 16 8 19487171 21273373 37134050880 .empty .empty)
          (.empty)))
          (relRow 16 8 19487171 62004635 3890686800
          (relRow 16 8 19487171 58476154 14026303200
          (relRow 16 8 19487171 40906954 18289351080 .empty .empty)
          (.empty))
          (relRow 16 8 19487171 99207416 1002161160
          (relRow 16 8 19487171 78109735 3691978290 .empty .empty)
          (.empty))))
        (relRow 16 8 19501812 58461513 32169922200
          (relRow 16 8 19488502 38974342 100138027332
          (relRow 16 8 19487292 19487171 222723301600
          (relRow 16 8 19487182 0 260813164564 .empty .empty)
          (relRow 16 8 19488502 1771561 119159379920 .empty .empty))
          (relRow 16 8 19501812 21258732 105683581712
          (relRow 16 8 19501812 161051 111216719484 .empty .empty)
          (.empty)))
          (relRow 16 8 19648222 19648222 103903399878
          (relRow 16 8 19648222 3543122 27791543728
          (relRow 16 8 19648222 14641 124346294944 .empty .empty)
          (.empty))
          (relRow 16 8 19648222 77948684 8688539496
          (relRow 16 8 19648222 40745903 52706474952 .empty .empty)
          (.empty)))))
      (relRow 16 8 23030293 161051 210493460640
        (relRow 16 8 21258732 60233074 22116538080
          (relRow 16 8 21258732 19501812 133243345088
          (relRow 16 8 21258732 1331 163565747720
          (relRow 16 8 19809273 19487171 295039371016 .empty .empty)
          (relRow 16 8 21258732 1932612 62957976288 .empty .empty))
          (relRow 16 8 21258732 39135393 59897325264
          (relRow 16 8 21258732 23030293 32503403360 .empty .empty)
          (.empty)))
          (relRow 16 8 21273373 19487171 322436783904
          (relRow 16 8 21260063 0 364584544912
          (relRow 16 8 21258732 97435855 2373931560 .empty .empty)
          (.empty))
          (relRow 16 8 21419783 38974342 152917604008
          (relRow 16 8 21419783 1771561 192369995840 .empty .empty)
          (.empty))))
        (relRow 16 8 38974342 322102 60124346262
          (relRow 16 8 23191344 0 543328668752
          (relRow 16 8 23030293 58461513 56362532752
          (relRow 16 8 23030293 21258732 196852613344 .empty .empty)
          (.empty))
          (relRow 16 8 38974342 121 324494192064
          (relRow 16 8 24801854 19487171 548291283376 .empty .empty)
          (.empty)))
          (relRow 16 8 38974342 19488502 277270476120
          (relRow 16 8 38974342 5314683 11587257600
          (relRow 16 8 38974342 1786202 135683909888 .empty .empty)
          (.empty))
          (relRow 16 8 38974342 38988983 126427807392
          (relRow 16 8 38974342 21419783 126418522800 .empty .empty)
          (.empty))))))
    (relRow 16 8 58461513 23030293 183485094240
      (relRow 16 8 40745903 3543122 97323173696
        (relRow 16 8 38988983 38974342 239082788472
          (relRow 16 8 38974463 0 559168996608
          (relRow 16 8 38974342 79720245 13310016720
          (relRow 16 8 38974342 58622564 42620137560 .empty .empty)
          (relRow 16 8 38974342 116923026 1043782740 .empty .empty))
          (relRow 16 8 38988983 1771561 296987698880
          (relRow 16 8 38975673 19487171 503024491688 .empty .empty)
          (.empty)))
          (relRow 16 8 39135393 58461513 83024740140
          (relRow 16 8 39135393 21258732 289079285216
          (relRow 16 8 39135393 161051 297815751624 .empty .empty)
          (.empty))
          (relRow 16 8 40745903 14641 373276559744
          (relRow 16 8 39296444 0 716284572192 .empty .empty)
          (.empty))))
        (relRow 16 8 42517464 1771561 517022990912
          (relRow 16 8 40745903 77948684 26180376768
          (relRow 16 8 40745903 40745903 169027689248
          (relRow 16 8 40745903 19648222 328136486064 .empty .empty)
          (.empty))
          (relRow 16 8 40906954 19487171 742513164304
          (relRow 16 8 40760544 0 778744437344 .empty .empty)
          (.empty)))
          (relRow 16 8 58461513 1331 694982436440
          (relRow 16 8 44289025 0 1263186962016
          (relRow 16 8 42517464 38974342 397051369408 .empty .empty)
          (.empty))
          (relRow 16 8 58461513 19501812 622647179712
          (relRow 16 8 58461513 1932612 347187666816 .empty .empty)
          (.empty)))))
      (relRow 16 8 77948684 14641 1375530892864
        (relRow 16 8 58622564 38974342 551610498096
          (relRow 16 8 58462844 0 1151516434344
          (relRow 16 8 58461513 60233074 115604296560
          (relRow 16 8 58461513 39135393 301958269092 .empty .empty)
          (relRow 16 8 58461513 97435855 11805000480 .empty .empty))
          (relRow 16 8 58622564 1771561 707272539584
          (relRow 16 8 58476154 19487171 1089025469872 .empty .empty)
          (.empty)))
          (relRow 16 8 60233074 58461513 216316548960
          (relRow 16 8 60233074 21258732 786051416064
          (relRow 16 8 60233074 161051 792853570992 .empty .empty)
          (.empty))
          (relRow 16 8 62004635 19487171 1754199943264
          (relRow 16 8 60394125 0 1644438393840 .empty .empty)
          (.empty))))
        (relRow 16 8 78109735 19487171 2327242793704
          (relRow 16 8 77948684 40745903 695843005536
          (relRow 16 8 77948684 19648222 1295752402752
          (relRow 16 8 77948684 3543122 419042231776 .empty .empty)
          (.empty))
          (relRow 16 8 77963325 0 2315583170448
          (relRow 16 8 77948684 77948684 103985845920 .empty .empty)
          (.empty)))
          (relRow 16 8 81491806 0 3610035091520
          (relRow 16 8 79720245 38974342 1308829285936
          (relRow 16 8 79720245 1771561 1720424029472 .empty .empty)
          (.empty))
          (relRow 16 8 97435855 21258732 2720952027200
          (relRow 16 8 97435855 161051 2628060751272 .empty .empty)
          (.empty))))))

private def chunk34 : Table :=
  relRow 16 9 857435524 430489323 643803713280
    (relRow 16 9 469463665 0 2105064680096
      (relRow 16 9 272820394 19487171 173505022080
        (relRow 16 8 155897368 0 25237946259744
          (relRow 16 8 116923026 38974342 3954297576432
          (relRow 16 8 99207416 19487171 5170507884400
          (relRow 16 8 97596906 0 4648893655584 .empty .empty)
          (relRow 16 8 116923026 1771561 5227573466240 .empty .empty))
          (relRow 16 8 136410197 19487171 14337862447648
          (relRow 16 8 118694587 0 9761248142112 .empty .empty)
          (.empty)))
          (relRow 16 9 237389174 0 411896140960
          (relRow 16 9 77948684 214358881 208588273920
          (relRow 16 9 60233074 0 218025891840 .empty .empty)
          (.empty))
          (relRow 16 9 255104784 214358881 381967693344
          (relRow 16 9 253494274 0 476709017088 .empty .empty)
          (.empty))))
        (relRow 16 9 448365984 214358881 771809419520
          (relRow 16 9 430650374 0 834902103968
          (relRow 16 9 292307565 0 1282674338432
          (relRow 16 9 272820394 428717762 190140525120 .empty .empty)
          (relRow 16 9 428717762 1500512167 32432400 .empty .empty))
          (relRow 16 9 448219574 0 1007735969424
          (relRow 16 9 432260884 214358881 671848606272 .empty .empty)
          (.empty)))
          (relRow 16 9 467692104 1771561 319118230080
          (relRow 16 9 449976494 428717762 332479772352
          (relRow 16 9 449976494 19487171 312857806208 .empty .empty)
          (.empty))
          (relRow 16 9 467692104 643076643 119909549760
          (relRow 16 9 467692104 233846052 330225608960 .empty .empty)
          (.empty)))))
      (relRow 16 9 662563814 216130442 615284601120
        (relRow 16 9 644848204 1771561 564864973344
          (relRow 16 9 643091284 214358881 1569715269120
          (relRow 16 9 643076643 1286153286 1362160800
          (relRow 16 9 487179275 214358881 1882497721536 .empty .empty)
          (relRow 16 9 643077974 0 2056817748864 .empty .empty))
          (relRow 16 9 643237694 428717762 651796335840
          (relRow 16 9 643237694 19487171 636609634560 .empty .empty)
          (.empty)))
          (relRow 16 9 646619765 0 3359375258304
          (relRow 16 9 644848204 643076643 205369819200
          (relRow 16 9 644848204 233846052 577480019040 .empty .empty)
          (.empty))
          (relRow 16 9 662563814 38974342 154043211840
          (relRow 16 9 662563814 161051 720791361408 .empty .empty)
          (.empty))))
        (relRow 16 9 682050985 428717762 1481642171424
          (relRow 16 9 662724865 0 3771428141728
          (relRow 16 9 662563814 857435524 62126784720
          (relRow 16 9 662563814 448204933 335036956800 .empty .empty)
          (.empty))
          (relRow 16 9 682050985 19487171 1573852786624
          (relRow 16 9 664335375 214358881 3036094084944 .empty .empty)
          (.empty)))
          (relRow 16 9 857435524 21258732 602654129280
          (relRow 16 9 857435524 14641 1707224623200
          (relRow 16 9 701538156 0 8390749110336 .empty .empty)
          (.empty))
          (relRow 16 9 857435524 253333223 337015486080
          (relRow 16 9 857435524 214519932 1393796087040 .empty .empty)
          (.empty))))))
    (relRow 16 9 1287924847 0 60388674665568
      (relRow 16 9 1071794405 38974342 1304955724800
        (relRow 16 9 876922695 1771561 2729451695424
          (relRow 16 9 857596575 214358881 5403957391680
          (relRow 16 9 857435524 1071794405 29357808480
          (relRow 16 9 857435524 662563814 252061729920 .empty .empty)
          (relRow 16 9 857450165 0 6877104639232 .empty .empty))
          (relRow 16 9 859207085 428717762 2375895781440
          (relRow 16 9 859207085 19487171 2565981772032 .empty .empty)
          (.empty)))
          (relRow 16 9 878694256 0 12639017255488
          (relRow 16 9 876922695 643076643 861946088640
          (relRow 16 9 876922695 233846052 2667637370880 .empty .empty)
          (.empty))
          (relRow 16 9 1071794405 161051 5614032138240
          (relRow 16 9 896409866 214358881 11311226248704 .empty .empty)
          (.empty))))
        (relRow 16 9 1091281576 19487171 9856005445760
          (relRow 16 9 1071794405 857435524 431683106400
          (relRow 16 9 1071794405 448204933 2541245179200
          (relRow 16 9 1071794405 216130442 4804997047200 .empty .empty)
          (.empty))
          (relRow 16 9 1073565966 214358881 17116904431680
          (relRow 16 9 1071955456 0 20833112831360 .empty .empty)
          (.empty)))
          (relRow 16 9 1286153286 1771561 16547014520640
          (relRow 16 9 1110768747 0 42009981800000
          (relRow 16 9 1091281576 428717762 8428396982400 .empty .empty)
          (.empty))
          (relRow 16 9 1286153286 643076643 4760305804800
          (relRow 16 9 1286153286 233846052 15906519642240 .empty .empty)
          (.empty)))))
      (relRow 17 5 121 29282 1
        (relRow 17 5 0 1452 12
          (relRow 16 9 1519999338 0 179653748425984
          (relRow 16 9 1500512167 19487171 49450484556480
          (relRow 16 9 1305640457 214358881 54581637437760 .empty .empty)
          (relRow 16 9 1500512167 428717762 39610439537760 .empty .empty))
          (relRow 16 9 1929229929 0 690467218751232
          (relRow 16 9 1714871048 214358881 228485796698880 .empty .empty)
          (.empty)))
          (relRow 17 5 0 29403 393
          (relRow 17 5 0 17303 496
          (relRow 17 5 0 14652 8 .empty .empty)
          (.empty))
          (relRow 17 5 0 73205 7915
          (relRow 17 5 0 45254 6106 .empty .empty)
          (.empty))))
        (relRow 17 5 14641 58564 882
          (relRow 17 5 14641 2662 4
          (relRow 17 5 1331 43923 46
          (relRow 17 5 1331 15972 4 .empty .empty)
          (.empty))
          (relRow 17 5 14641 30613 268
          (relRow 17 5 14641 14762 6 .empty .empty)
          (.empty)))
          (relRow 17 5 29282 43923 48
          (relRow 17 5 29282 15972 4
          (relRow 17 5 15972 29282 1 .empty .empty)
          (.empty))
          (relRow 17 6 0 1 5526288
          (relRow 17 5 43923 29282 1 .empty .empty)
          (.empty))))))

private def chunk35 : Table :=
  relRow 17 6 336743 14641 2546164
    (relRow 17 6 29282 322102 7295860
      (relRow 17 6 121 322102 7057428
        (relRow 17 6 0 484484 276598584
          (relRow 17 6 0 177023 297886320
          (relRow 17 6 0 43923 47280896
          (relRow 17 6 0 14762 45685008 .empty .empty)
          (relRow 17 6 0 161062 43250780 .empty .empty))
          (relRow 17 6 0 351384 394469760
          (relRow 17 6 0 322223 148172136 .empty .empty)
          (.empty)))
          (relRow 17 6 1 0 189722
          (relRow 17 6 0 966306 40047888
          (relRow 17 6 0 658845 307295368 .empty .empty)
          (.empty))
          (relRow 17 6 121 14641 1947904
          (relRow 17 6 11 161051 1605094 .empty .empty)
          (.empty))))
        (relRow 17 6 14641 162382 26644644
          (relRow 17 6 2662 0 189820
          (relRow 17 6 1331 175692 18373848
          (relRow 17 6 1331 1331 2775960 .empty .empty)
          (relRow 17 6 1331 483153 19929712 .empty .empty))
          (relRow 17 6 14641 29282 12449928
          (relRow 17 6 14641 121 3733696 .empty .empty)
          (.empty)))
          (relRow 17 6 14762 0 190868
          (relRow 17 6 14641 644204 38940811
          (relRow 17 6 14641 336743 81912604 .empty .empty)
          (.empty))
          (relRow 17 6 29282 14641 1997408
          (relRow 17 6 15972 161051 1622088 .empty .empty)
          (.empty)))))
      (relRow 17 6 175692 1331 3208536
        (relRow 17 6 161051 497794 256355884
          (relRow 17 6 161051 161172 40937160
          (relRow 17 6 161051 11 5264080
          (relRow 17 6 43923 0 193160 .empty .empty)
          (relRow 17 6 161051 15972 41332248 .empty .empty))
          (relRow 17 6 161051 323433 138174576
          (relRow 17 6 161051 190333 132230968 .empty .empty)
          (.empty)))
          (relRow 17 6 161172 161051 1801460
          (relRow 17 6 161062 0 208079
          (relRow 17 6 161051 805255 63338881 .empty .empty)
          (.empty))
          (relRow 17 6 162382 322102 8196855
          (relRow 17 6 162382 14641 2220338 .empty .empty)
          (.empty))))
        (relRow 17 6 322102 29282 17245992
          (relRow 17 6 177023 0 209324
          (relRow 17 6 175692 483153 24640522
          (relRow 17 6 175692 175692 22016536 .empty .empty)
          (.empty))
          (relRow 17 6 322102 121 4795232
          (relRow 17 6 190333 161051 1835544 .empty .empty)
          (.empty)))
          (relRow 17 6 322102 644204 59801945
          (relRow 17 6 322102 336743 118965816
          (relRow 17 6 322102 162382 36275196 .empty .empty)
          (.empty))
          (relRow 17 6 323433 161051 2017022
          (relRow 17 6 322223 0 227680 .empty .empty)
          (.empty))))))
    (relRow 17 7 0 7100885 13393514124
      (relRow 17 7 0 1 33550862968
        (relRow 17 6 497794 161051 2269062
          (relRow 17 6 483153 175692 29553432
          (relRow 17 6 351384 0 230172
          (relRow 17 6 336743 322102 9601514 .empty .empty)
          (relRow 17 6 483153 1331 4090320 .empty .empty))
          (relRow 17 6 484484 0 248626
          (relRow 17 6 483153 483153 34560484 .empty .empty)
          (.empty)))
          (relRow 17 6 658845 0 272168
          (relRow 17 6 644204 322102 12491256
          (relRow 17 6 644204 14641 3209480 .empty .empty)
          (.empty))
          (relRow 17 6 966306 0 319564
          (relRow 17 6 805255 161051 2780324 .empty .empty)
          (.empty))))
        (relRow 17 7 0 1933943 101322939584
          (relRow 17 7 0 336743 39868605120
          (relRow 17 7 0 161172 56544356440
          (relRow 17 7 0 15972 54881086320 .empty .empty)
          (.empty))
          (relRow 17 7 0 1800843 48881235852
          (relRow 17 7 0 1771572 70458534648 .empty .empty)
          (.empty)))
          (relRow 17 7 0 3718814 79537864152
          (relRow 17 7 0 3543243 64594531610
          (relRow 17 7 0 2254714 20717957760 .empty .empty)
          (.empty))
          (relRow 17 7 0 5636785 20046209736
          (relRow 17 7 0 5316014 34897834224 .empty .empty)
          (.empty)))))
      (relRow 17 7 14641 3704173 38577033328
        (relRow 17 7 1331 14641 16160306760
          (relRow 17 7 11 1771561 17008173552
          (relRow 17 7 0 12400927 245072646
          (relRow 17 7 0 9018856 4293973560 .empty .empty)
          (relRow 17 7 1 0 7063868700 .empty .empty))
          (relRow 17 7 121 3543122 19327163476
          (relRow 17 7 121 161051 14138630184 .empty .empty)
          (.empty)))
          (relRow 17 7 14641 1331 20326722104
          (relRow 17 7 1331 5314683 13677854484
          (relRow 17 7 1331 1932612 34200685760 .empty .empty)
          (.empty))
          (relRow 17 7 14641 1786202 40796592888
          (relRow 17 7 14641 322102 16466866320 .empty .empty)
          (.empty))))
        (relRow 17 7 161051 1772892 55060668896
          (relRow 17 7 29282 1771561 17760808772
          (relRow 17 7 15972 0 7220203932
          (relRow 17 7 14641 7086244 6921895914 .empty .empty)
          (.empty))
          (relRow 17 7 161051 175692 43043304864
          (relRow 17 7 161051 121 26929130280 .empty .empty)
          (.empty)))
          (relRow 17 7 161051 5475734 28544320064
          (relRow 17 7 161051 3557763 50223253416
          (relRow 17 7 161051 2093663 40771818368 .empty .empty)
          (.empty))
          (relRow 17 7 161172 0 7626042046
          (relRow 17 7 161051 8857805 2926697424 .empty .empty)
          (.empty))))))

private def chunk36 : Table :=
  relRow 17 7 3718814 0 14385021990
    (relRow 17 7 1800843 0 10047121356
      (relRow 17 7 1771561 1947253 138405087912
        (relRow 17 7 483153 1771561 21901897512
          (relRow 17 7 322102 1932612 42596662864
          (relRow 17 7 175692 3543122 21971895044
          (relRow 17 7 175692 161051 15945895424 .empty .empty)
          (relRow 17 7 322102 14641 19737875808 .empty .empty))
          (relRow 17 7 336743 0 8346323944
          (relRow 17 7 322102 5314683 17288247264 .empty .empty)
          (.empty)))
          (relRow 17 7 1771561 162382 73386605376
          (relRow 17 7 1771561 29282 35534904876
          (relRow 17 7 1771561 11 42730311048 .empty .empty)
          (.empty))
          (relRow 17 7 1771561 1771682 91807566340
          (relRow 17 7 1771561 483153 19054134176 .empty .empty)
          (.empty))))
        (relRow 17 7 1771682 1771561 24093474618
          (relRow 17 7 1771561 7247295 20591104344
          (relRow 17 7 1771561 3865224 59906260288
          (relRow 17 7 1771561 3544453 87058636104 .empty .empty)
          (relRow 17 7 1771561 5329324 49533353742 .empty .empty))
          (relRow 17 7 1771572 0 9722616666
          (relRow 17 7 1771561 10629366 1504769076 .empty .empty)
          (.empty)))
          (relRow 17 7 1786202 14641 24173162604
          (relRow 17 7 1772892 3543122 28574411512
          (relRow 17 7 1772892 161051 20488550736 .empty .empty)
          (.empty))
          (relRow 17 7 1786202 5314683 21652915048
          (relRow 17 7 1786202 1932612 52742261048 .empty .empty)
          (.empty)))))
      (relRow 17 7 3543122 1772892 114144196784
        (relRow 17 7 1947253 1771561 26623166066
          (relRow 17 7 1932612 3704173 67165705640
          (relRow 17 7 1932612 322102 27652898592
          (relRow 17 7 1932612 1331 32287944872 .empty .empty)
          (relRow 17 7 1932612 1786202 67871893368 .empty .empty))
          (relRow 17 7 1933943 0 10478355276
          (relRow 17 7 1932612 7086244 12413423312 .empty .empty)
          (.empty)))
          (relRow 17 7 2254714 0 11995157736
          (relRow 17 7 2093663 3543122 34357922176
          (relRow 17 7 2093663 161051 24391927824 .empty .empty)
          (.empty))
          (relRow 17 7 3543122 175692 91138230960
          (relRow 17 7 3543122 121 52297385440 .empty .empty)
          (.empty))))
        (relRow 17 7 3544453 1771561 33819405480
          (relRow 17 7 3543122 5475734 68645650416
          (relRow 17 7 3543122 3557763 112011883152
          (relRow 17 7 3543122 2093663 92657556128 .empty .empty)
          (.empty))
          (relRow 17 7 3543243 0 13253676730
          (relRow 17 7 3543122 8857805 7361436084 .empty .empty)
          (.empty)))
          (relRow 17 7 3704173 14641 37428452124
          (relRow 17 7 3557763 3543122 42212717916
          (relRow 17 7 3557763 161051 29699635696 .empty .empty)
          (.empty))
          (relRow 17 7 3704173 5314683 35572421728
          (relRow 17 7 3704173 1932612 84336519232 .empty .empty)
          (.empty))))))
    (relRow 17 8 0 1771682 380829147264
      (relRow 17 7 7086244 1932612 162179107856
        (relRow 17 7 5316014 0 17930046510
          (relRow 17 7 5314683 1786202 136085064708
          (relRow 17 7 5314683 1331 61260963992
          (relRow 17 7 3865224 1771561 39208215024 .empty .empty)
          (relRow 17 7 5314683 322102 56062489296 .empty .empty))
          (relRow 17 7 5314683 7086244 27480120354
          (relRow 17 7 5314683 3704173 142451026960 .empty .empty)
          (.empty)))
          (relRow 17 7 5475734 3543122 64449925400
          (relRow 17 7 5475734 161051 44481945824
          (relRow 17 7 5329324 1771561 47422410344 .empty .empty)
          (.empty))
          (relRow 17 7 7086244 14641 69103093392
          (relRow 17 7 5636785 0 20300805526 .empty .empty)
          (.empty))))
        (relRow 17 7 9018856 0 33632382276
          (relRow 17 7 7247295 1771561 68454860024
          (relRow 17 7 7100885 0 24235302972
          (relRow 17 7 7086244 5314683 70874234248 .empty .empty)
          (.empty))
          (relRow 17 7 8857805 3543122 117695104416
          (relRow 17 7 8857805 161051 79195275424 .empty .empty)
          (.empty)))
          (relRow 17 8 0 1 917198966528
          (relRow 17 7 12400927 0 54619279050
          (relRow 17 7 10629366 1771561 116779351328 .empty .empty)
          (.empty))
          (relRow 17 8 0 162382 322277605920
          (relRow 17 8 0 29282 155085730432 .empty .empty)
          (.empty)))))
      (relRow 17 8 0 60394125 45945900000
        (relRow 17 8 0 23191344 57324146880
          (relRow 17 8 0 19487182 776016786272
          (relRow 17 8 0 3557763 59663346880
          (relRow 17 8 0 2093663 49374556560 .empty .empty)
          (relRow 17 8 0 7086244 2395993600 .empty .empty))
          (relRow 17 8 0 21260063 308940286000
          (relRow 17 8 0 19662863 257149588800 .empty .empty)
          (.empty)))
          (relRow 17 8 0 40760544 136448680320
          (relRow 17 8 0 39296444 58512517056
          (relRow 17 8 0 38974463 339724176768 .empty .empty)
          (.empty))
          (relRow 17 8 0 58462844 103412275680
          (relRow 17 8 0 44289025 11884672800 .empty .empty)
          (.empty))))
        (relRow 17 8 1 0 999146782512
          (relRow 17 8 0 97596906 5562516960
          (relRow 17 8 0 81491806 7494286800
          (relRow 17 8 0 77963325 25248153840 .empty .empty)
          (.empty))
          (relRow 17 8 0 155897368 64324260
          (relRow 17 8 0 118694587 1304863560 .empty .empty)
          (.empty)))
          (relRow 17 8 121 38974342 486684201688
          (relRow 17 8 121 1771561 612389698064
          (relRow 17 8 11 19487171 993981668188 .empty .empty)
          (.empty))
          (relRow 17 8 1331 21258732 580729306136
          (relRow 17 8 1331 161051 574186754580 .empty .empty)
          (.empty))))))

private def chunk37 : Table :=
  relRow 17 8 19487171 19809273 380264930712
    (relRow 17 8 1771561 58622564 123452616336
      (relRow 17 8 161051 97435855 10384033296
        (relRow 17 8 161051 1331 746456206300
          (relRow 17 8 14641 40745903 287768149264
          (relRow 17 8 14641 3543122 174662558176
          (relRow 17 8 14641 14641 622425627808 .empty .empty)
          (relRow 17 8 14641 19648222 564662238816 .empty .empty))
          (relRow 17 8 29282 0 1094595009680
          (relRow 17 8 14641 77948684 43717933584 .empty .empty)
          (.empty)))
          (relRow 17 8 161051 23030293 170692831600
          (relRow 17 8 161051 19501812 648406245392
          (relRow 17 8 161051 1932612 360517516560 .empty .empty)
          (.empty))
          (relRow 17 8 161051 60233074 104749638072
          (relRow 17 8 161051 39135393 295241443512 .empty .empty)
          (.empty))))
        (relRow 17 8 1771561 1786202 466132389696
          (relRow 17 8 322102 38974342 612265140208
          (relRow 17 8 175692 19487171 1168851427744
          (relRow 17 8 162382 0 1132331195674 .empty .empty)
          (relRow 17 8 322102 1771561 781900408496 .empty .empty))
          (relRow 17 8 1771561 322102 211492034640
          (relRow 17 8 1771561 121 1004067767712 .empty .empty)
          (.empty)))
          (relRow 17 8 1771561 21419783 400453814784
          (relRow 17 8 1771561 19488502 865254311360
          (relRow 17 8 1771561 5314683 35688023840 .empty .empty)
          (.empty))
          (relRow 17 8 1771561 42517464 105347457760
          (relRow 17 8 1771561 38988983 385680366528 .empty .empty)
          (.empty)))))
      (relRow 17 8 3543122 19648222 993111399744
        (relRow 17 8 1932612 161051 860416306776
          (relRow 17 8 1772892 19487171 1315533882364
          (relRow 17 8 1771561 116923026 2593390800
          (relRow 17 8 1771561 79720245 35714722680 .empty .empty)
          (relRow 17 8 1771682 0 1288388064880 .empty .empty))
          (relRow 17 8 1786202 38974342 666891262992
          (relRow 17 8 1786202 1771561 852458417968 .empty .empty)
          (.empty)))
          (relRow 17 8 2093663 0 1563470406576
          (relRow 17 8 1932612 58461513 237275691472
          (relRow 17 8 1932612 21258732 876199442568 .empty .empty)
          (.empty))
          (relRow 17 8 3543122 3543122 321684603872
          (relRow 17 8 3543122 14641 1076276513344 .empty .empty)
          (.empty))))
        (relRow 17 8 5314683 38974342 1065521404864
          (relRow 17 8 3557763 0 1691823207296
          (relRow 17 8 3543122 77948684 72893667736
          (relRow 17 8 3543122 40745903 503859203968 .empty .empty)
          (.empty))
          (relRow 17 8 5314683 1771561 1382281564928
          (relRow 17 8 3704173 19487171 1843751201960 .empty .empty)
          (.empty)))
          (relRow 17 8 19487171 1772892 937467034120
          (relRow 17 8 19487171 175692 831483131088
          (relRow 17 8 19487171 11 1839400606148 .empty .empty)
          (.empty))
          (relRow 17 8 19487171 19487292 1680924934944
          (relRow 17 8 19487171 3704173 215301506160 .empty .empty)
          (.empty))))))
    (relRow 17 8 21258732 1932612 1074595392168
      (relRow 17 8 19488502 38974342 1020978249952
        (relRow 17 8 19487171 78109735 70440800976
          (relRow 17 8 19487171 40906954 414793361976
          (relRow 17 8 19487171 24801854 78860913760
          (relRow 17 8 19487171 21273373 842730578048 .empty .empty)
          (relRow 17 8 19487171 38975673 791048357100 .empty .empty))
          (relRow 17 8 19487171 62004635 82867627440
          (relRow 17 8 19487171 58476154 260577056448 .empty .empty)
          (.empty)))
          (relRow 17 8 19487182 0 1898091966550
          (relRow 17 8 19487171 136410197 1075134060
          (relRow 17 8 19487171 99207416 18576437880 .empty .empty)
          (.empty))
          (relRow 17 8 19488502 1771561 1283332179736
          (relRow 17 8 19487292 19487171 1978614533576 .empty .empty)
          (.empty))))
        (relRow 17 8 19648222 19648222 1381669738560
          (relRow 17 8 19501812 58461513 365025397128
          (relRow 17 8 19501812 21258732 1325363830768
          (relRow 17 8 19501812 161051 1254317927472 .empty .empty)
          (.empty))
          (relRow 17 8 19648222 3543122 455715774984
          (relRow 17 8 19648222 14641 1441608515680 .empty .empty)
          (.empty)))
          (relRow 17 8 19662863 0 2172154205660
          (relRow 17 8 19648222 77948684 106255530066
          (relRow 17 8 19648222 40745903 727425052048 .empty .empty)
          (.empty))
          (relRow 17 8 21258732 1331 1906351689020
          (relRow 17 8 19809273 19487171 2413421089876 .empty .empty)
          (.empty)))))
      (relRow 17 8 23191344 0 3263172212512
        (relRow 17 8 21273373 19487171 2615567212168
          (relRow 17 8 21258732 60233074 314371365760
          (relRow 17 8 21258732 23030293 539801879376
          (relRow 17 8 21258732 19501812 1773052546592 .empty .empty)
          (relRow 17 8 21258732 39135393 857216617776 .empty .empty))
          (relRow 17 8 21260063 0 2424781641480
          (relRow 17 8 21258732 97435855 29844618804 .empty .empty)
          (.empty)))
          (relRow 17 8 23030293 161051 2042677885272
          (relRow 17 8 21419783 38974342 1430359684652
          (relRow 17 8 21419783 1771561 1823142518184 .empty .empty)
          (.empty))
          (relRow 17 8 23030293 58461513 577240302368
          (relRow 17 8 23030293 21258732 2171807191648 .empty .empty)
          (.empty))))
        (relRow 17 8 38974342 19488502 3295434286040
          (relRow 17 8 38974342 322102 922629839040
          (relRow 17 8 38974342 121 3413748447504
          (relRow 17 8 24801854 19487171 3990522234464 .empty .empty)
          (.empty))
          (relRow 17 8 38974342 5314683 204313757984
          (relRow 17 8 38974342 1786202 1996020096192 .empty .empty)
          (.empty)))
          (relRow 17 8 38974342 42517464 548204016496
          (relRow 17 8 38974342 38988983 1636262702400
          (relRow 17 8 38974342 21419783 1950602685072 .empty .empty)
          (.empty))
          (relRow 17 8 38974342 79720245 177152537976
          (relRow 17 8 38974342 58622564 576367750440 .empty .empty)
          (.empty))))))

private def chunk38 : Table :=
  relRow 17 8 116923026 38974342 23185978972672
    (relRow 17 8 58462844 0 6354240526792
      (relRow 17 8 40745903 77948684 264010076772
        (relRow 17 8 39135393 58461513 795476233812
          (relRow 17 8 38988983 38974342 2074712214712
          (relRow 17 8 38975673 19487171 3817233807812
          (relRow 17 8 38974463 0 3508873883936 .empty .empty)
          (relRow 17 8 38988983 1771561 2603030488608 .empty .empty))
          (relRow 17 8 39135393 21258732 2940761274264
          (relRow 17 8 39135393 161051 2690439132684 .empty .empty)
          (.empty)))
          (relRow 17 8 40745903 3543122 1183191076272
          (relRow 17 8 40745903 14641 3414746454528
          (relRow 17 8 39296444 0 4163034044912 .empty .empty)
          (.empty))
          (relRow 17 8 40745903 40745903 1858538835008
          (relRow 17 8 40745903 19648222 3424404618024 .empty .empty)
          (.empty))))
        (relRow 17 8 58461513 1932612 3924191203992
          (relRow 17 8 42517464 38974342 3171763329600
          (relRow 17 8 40906954 19487171 5171067488268
          (relRow 17 8 40760544 0 4491128645496 .empty .empty)
          (relRow 17 8 42517464 1771561 4028634439952 .empty .empty))
          (relRow 17 8 58461513 1331 5966598436660
          (relRow 17 8 44289025 0 6573130155248 .empty .empty)
          (.empty)))
          (relRow 17 8 58461513 39135393 3155126507844
          (relRow 17 8 58461513 23030293 2141540550928
          (relRow 17 8 58461513 19501812 6030315149408 .empty .empty)
          (.empty))
          (relRow 17 8 58461513 97435855 114560214516
          (relRow 17 8 58461513 60233074 1226681224224 .empty .empty)
          (.empty)))))
      (relRow 17 8 77948684 77948684 858721199376
        (relRow 17 8 60394125 0 8338593616668
          (relRow 17 8 60233074 161051 5979695253228
          (relRow 17 8 58622564 1771561 5240634988664
          (relRow 17 8 58476154 19487171 7226729789680 .empty .empty)
          (relRow 17 8 58622564 38974342 4185559759552 .empty .empty))
          (relRow 17 8 60233074 58461513 1794638655376
          (relRow 17 8 60233074 21258732 6728060891376 .empty .empty)
          (.empty)))
          (relRow 17 8 77948684 3543122 3833050936704
          (relRow 17 8 77948684 14641 9983083253248
          (relRow 17 8 62004635 19487171 10661520694040 .empty .empty)
          (.empty))
          (relRow 17 8 77948684 40745903 6082999195360
          (relRow 17 8 77948684 19648222 10640024630352 .empty .empty)
          (.empty))))
        (relRow 17 8 97435855 161051 16443143228640
          (relRow 17 8 79720245 1771561 10998850459008
          (relRow 17 8 78109735 19487171 13689386018272
          (relRow 17 8 77963325 0 11371682212256 .empty .empty)
          (.empty))
          (relRow 17 8 81491806 0 16209109116736
          (relRow 17 8 79720245 38974342 8807791561712 .empty .empty)
          (.empty)))
          (relRow 17 8 97596906 0 20450547674624
          (relRow 17 8 97435855 58461513 5173940703312
          (relRow 17 8 97435855 21258732 19310870612256 .empty .empty)
          (.empty))
          (relRow 17 8 116923026 1771561 28542709678736
          (relRow 17 8 99207416 19487171 27139183665504 .empty .empty)
          (.empty))))))
    (relRow 17 9 235617613 1771561 2070073308312
      (relRow 17 9 58461513 643076643 405587757120
        (relRow 17 9 38988983 0 4188730381504
          (relRow 17 9 5314683 0 3140532051904
          (relRow 17 8 136410197 19487171 66349841438872
          (relRow 17 8 118694587 0 38545675202160 .empty .empty)
          (relRow 17 8 155897368 0 88764225544592 .empty .empty))
          (relRow 17 9 23030293 214358881 2664655496592
          (relRow 17 9 21419783 0 3539303673616 .empty .empty)
          (.empty)))
          (relRow 17 9 40745903 428717762 1218990794960
          (relRow 17 9 40745903 19487171 1149081843200
          (relRow 17 9 39135393 214358881 3026197172256 .empty .empty)
          (.empty))
          (relRow 17 9 58461513 233846052 1136909854080
          (relRow 17 9 58461513 1771561 1138914426624 .empty .empty)
          (.empty))))
        (relRow 17 9 217902003 19487171 2052901711808
          (relRow 17 9 214680983 0 6360072703192
          (relRow 17 9 214358881 1714871048 34459425
          (relRow 17 9 77948684 214358881 7192398946048 .empty .empty)
          (.empty))
          (relRow 17 9 216291493 214358881 4965726651988
          (relRow 17 9 216145083 0 6676283865560 .empty .empty)
          (.empty)))
          (relRow 17 9 233860693 214358881 5887426114672
          (relRow 17 9 233847383 0 8049556956192
          (relRow 17 9 217902003 428717762 2047496227758 .empty .empty)
          (.empty))
          (relRow 17 9 234007103 428717762 2326079754960
          (relRow 17 9 234007103 19487171 2356652928960 .empty .empty)
          (.empty)))))
      (relRow 17 9 428717762 1500512167 1507025520
        (relRow 17 9 253333223 448204933 1074127679040
          (relRow 17 9 253333223 161051 2589680108544
          (relRow 17 9 235617613 643076643 688394591976
          (relRow 17 9 235617613 233846052 2004796236256 .empty .empty)
          (relRow 17 9 237389174 0 13092766203488 .empty .empty))
          (relRow 17 9 253333223 216130442 2088441582960
          (relRow 17 9 253333223 38974342 506953425920 .empty .empty)
          (.empty)))
          (relRow 17 9 255104784 214358881 11221726512928
          (relRow 17 9 253494274 0 14542046083808
          (relRow 17 9 253333223 857435524 191649538080 .empty .empty)
          (.empty))
          (relRow 17 9 272820394 428717762 5155316313600
          (relRow 17 9 272820394 19487171 5742745089152 .empty .empty)
          (.empty))))
        (relRow 17 9 428878813 233846052 3928405818944
          (relRow 17 9 428732403 19487171 4772948738160
          (relRow 17 9 428719093 214358881 11273595303776
          (relRow 17 9 428717883 0 15083570647224 .empty .empty)
          (.empty))
          (relRow 17 9 428878813 1771561 4079790902856
          (relRow 17 9 428732403 428717762 4500543326172 .empty .empty)
          (.empty)))
          (relRow 17 9 430489323 38974342 894165653472
          (relRow 17 9 430489323 161051 4442155143104
          (relRow 17 9 428878813 643076643 1303267692480 .empty .empty)
          (.empty))
          (relRow 17 9 430489323 448204933 1841738897808
          (relRow 17 9 430489323 216130442 3602021664780 .empty .empty)
          (.empty))))))

private def chunk39 : Table :=
  relRow 17 9 857435524 253333223 7938369291840
    (relRow 17 9 643076643 467692104 1153782249360
      (relRow 17 9 449976494 428717762 8076332045472
        (relRow 17 9 448204933 430489323 2010103876704
          (relRow 17 9 448204933 21258732 1950775704000
          (relRow 17 9 432260884 214358881 17197809499504
          (relRow 17 9 430650374 0 21663194525664 .empty .empty)
          (relRow 17 9 448204933 14641 5983216433280 .empty .empty))
          (relRow 17 9 448204933 253333223 1028494016000
          (relRow 17 9 448204933 214519932 4625085493248 .empty .empty)
          (.empty)))
          (relRow 17 9 448219574 0 25105858609984
          (relRow 17 9 448204933 1071794405 81800038320
          (relRow 17 9 448204933 662563814 737667272160 .empty .empty)
          (.empty))
          (relRow 17 9 449976494 19487171 9208968812192
          (relRow 17 9 448365984 214358881 19157351549984 .empty .empty)
          (.empty))))
        (relRow 17 9 643076643 3543122 1924363660698
          (relRow 17 9 469463665 0 45292164324304
          (relRow 17 9 467692104 233846052 8939357206656
          (relRow 17 9 467692104 1771561 9673453579584 .empty .empty)
          (relRow 17 9 467692104 643076643 2743789567712 .empty .empty))
          (relRow 17 9 643076643 1331 13663519523520
          (relRow 17 9 487179275 214358881 39225874659104 .empty .empty)
          (.empty)))
          (relRow 17 9 643076643 214373522 10684025987640
          (relRow 17 9 643076643 58461513 352741279680
          (relRow 17 9 643076643 19648222 4513437298560 .empty .empty)
          (.empty))
          (relRow 17 9 643076643 428878813 4516944814176
          (relRow 17 9 643076643 235617613 4062071272320 .empty .empty)
          (.empty)))))
      (relRow 17 9 662563814 38974342 4195312264256
        (relRow 17 9 643237694 428717762 13932326919576
          (relRow 17 9 643077974 0 43504294355616
          (relRow 17 9 643076643 876922695 432602089920
          (relRow 17 9 643076643 644848204 1435785427440 .empty .empty)
          (relRow 17 9 643076643 1286153286 33972398460 .empty .empty))
          (relRow 17 9 643237694 19487171 16172549759616
          (relRow 17 9 643091284 214358881 33509899165040 .empty .empty)
          (.empty)))
          (relRow 17 9 644848204 643076643 4319930804172
          (relRow 17 9 644848204 233846052 14244837201360
          (relRow 17 9 644848204 1771561 15254851599240 .empty .empty)
          (.empty))
          (relRow 17 9 662563814 161051 19086631179520
          (relRow 17 9 646619765 0 64741194004864 .empty .empty)
          (.empty))))
        (relRow 17 9 682050985 19487171 33655478079968
          (relRow 17 9 662563814 857435524 1245273417024
          (relRow 17 9 662563814 448204933 7752275148672
          (relRow 17 9 662563814 216130442 15560754591936 .empty .empty)
          (.empty))
          (relRow 17 9 664335375 214358881 57510165791232
          (relRow 17 9 662724865 0 71276171100832 .empty .empty)
          (.empty)))
          (relRow 17 9 857435524 14641 39387233271600
          (relRow 17 9 701538156 0 140071728788640
          (relRow 17 9 682050985 428717762 27207075606992 .empty .empty)
          (.empty))
          (relRow 17 9 857435524 214519932 31730422941312
          (relRow 17 9 857435524 21258732 15508074751488 .empty .empty)
          (.empty))))))
    (relRow 17 9 1286153286 643076643 61932741373920
      (relRow 17 9 1071794405 161051 101412242734400
        (relRow 17 9 859207085 428717762 40441576833984
          (relRow 17 9 857450165 0 115810597065320
          (relRow 17 9 857435524 662563814 5156294534400
          (relRow 17 9 857435524 430489323 14157222757488 .empty .empty)
          (relRow 17 9 857435524 1071794405 530944137360 .empty .empty))
          (relRow 17 9 859207085 19487171 50213098820576
          (relRow 17 9 857596575 214358881 92205295949536 .empty .empty)
          (.empty)))
          (relRow 17 9 876922695 643076643 14170467424032
          (relRow 17 9 876922695 233846052 50054316284992
          (relRow 17 9 876922695 1771561 54363562988256 .empty .empty)
          (.empty))
          (relRow 17 9 896409866 214358881 173813237354560
          (relRow 17 9 878694256 0 194478078202400 .empty .empty)
          (.empty))))
        (relRow 17 9 1073565966 214358881 245691753092488
          (relRow 17 9 1071794405 448204933 42550460409120
          (relRow 17 9 1071794405 216130442 85171704195600
          (relRow 17 9 1071794405 38974342 24936595615200 .empty .empty)
          (.empty))
          (relRow 17 9 1071955456 0 294391148286096
          (relRow 17 9 1071794405 857435524 6417398625600 .empty .empty)
          (.empty)))
          (relRow 17 9 1110768747 0 545022858373504
          (relRow 17 9 1091281576 428717762 119375777193600
          (relRow 17 9 1091281576 19487171 156559548960320 .empty .empty)
          (.empty))
          (relRow 17 9 1286153286 233846052 230449840385280
          (relRow 17 9 1286153286 1771561 248014758036912 .empty .empty)
          (.empty)))))
      (relRow 18 5 14641 30613 6
        (relRow 17 9 1929229929 0 6411923609914720
          (relRow 17 9 1500512167 428717762 463082659704672
          (relRow 17 9 1305640457 214358881 676337687624352
          (relRow 17 9 1287924847 0 738678481781200 .empty .empty)
          (relRow 17 9 1500512167 19487171 631948473534560 .empty .empty))
          (relRow 17 9 1714871048 214358881 2402144589623680
          (relRow 17 9 1519999338 0 1933925032330784 .empty .empty)
          (.empty)))
          (relRow 18 5 0 45254 360
          (relRow 18 5 0 29403 9
          (relRow 18 5 0 17303 12 .empty .empty)
          (.empty))
          (relRow 18 5 1331 43923 1
          (relRow 18 5 0 73205 882 .empty .empty)
          (.empty))))
        (relRow 18 6 0 43923 24899856
          (relRow 18 6 0 1 1138332
          (relRow 18 5 29282 43923 1
          (relRow 18 5 14641 58564 48 .empty .empty)
          (.empty))
          (relRow 18 6 0 14762 15259008
          (relRow 18 6 0 2662 8327880 .empty .empty)
          (.empty)))
          (relRow 18 6 0 322223 69166872
          (relRow 18 6 0 177023 149743080
          (relRow 18 6 0 161062 13289550 .empty .empty)
          (.empty))
          (relRow 18 6 0 484484 197963712
          (relRow 18 6 0 351384 296056176 .empty .empty)
          (.empty))))))

private def chunk40 : Table :=
  relRow 18 6 644204 14641 553622
    (relRow 18 6 161051 805255 59809860
      (relRow 18 6 14641 336743 36626574
        (relRow 18 6 1331 175692 5484816
          (relRow 18 6 121 14641 389862
          (relRow 18 6 1 0 23394
          (relRow 18 6 0 966306 63338881 .empty .empty)
          (relRow 18 6 11 161051 288664 .empty .empty))
          (relRow 18 6 1331 1331 569877
          (relRow 18 6 121 322102 1918425 .empty .empty)
          (.empty)))
          (relRow 18 6 14641 121 763480
          (relRow 18 6 2662 0 23396
          (relRow 18 6 1331 483153 8288217 .empty .empty)
          (.empty))
          (relRow 18 6 14641 162382 8075586
          (relRow 18 6 14641 29282 3995312 .empty .empty)
          (.empty))))
        (relRow 18 6 161051 11 1040395
          (relRow 18 6 29282 14641 394454
          (relRow 18 6 14762 0 23448
          (relRow 18 6 14641 644204 24680097 .empty .empty)
          (relRow 18 6 15972 161051 290057 .empty .empty))
          (relRow 18 6 43923 0 23556
          (relRow 18 6 29282 322102 1952785 .empty .empty)
          (.empty)))
          (relRow 18 6 161051 190333 61279560
          (relRow 18 6 161051 161172 12001080
          (relRow 18 6 161051 15972 13078098 .empty .empty)
          (.empty))
          (relRow 18 6 161051 497794 168252966
          (relRow 18 6 161051 323433 60866154 .empty .empty)
          (.empty)))))
      (relRow 18 6 322102 336743 48775314
        (relRow 18 6 175692 483153 9696450
          (relRow 18 6 162382 322102 2139816
          (relRow 18 6 161172 161051 312883
          (relRow 18 6 161062 0 24846 .empty .empty)
          (relRow 18 6 162382 14641 427058 .empty .empty))
          (relRow 18 6 175692 175692 6238094
          (relRow 18 6 175692 1331 628395 .empty .empty)
          (.empty)))
          (relRow 18 6 322102 121 910728
          (relRow 18 6 190333 161051 315671
          (relRow 18 6 177023 0 24902 .empty .empty)
          (.empty))
          (relRow 18 6 322102 162382 10142184
          (relRow 18 6 322102 29282 5092832 .empty .empty)
          (.empty))))
        (relRow 18 6 351384 0 26466
          (relRow 18 6 323433 161051 338601
          (relRow 18 6 322223 0 26354
          (relRow 18 6 322102 644204 34601823 .empty .empty)
          (.empty))
          (relRow 18 6 336743 322102 2397967
          (relRow 18 6 336743 14641 469046 .empty .empty)
          (.empty)))
          (relRow 18 6 483153 483153 12593346
          (relRow 18 6 483153 175692 7769526
          (relRow 18 6 483153 1331 746313 .empty .empty)
          (.empty))
          (relRow 18 6 497794 161051 367217
          (relRow 18 6 484484 0 27920 .empty .empty)
          (.empty))))))
    (relRow 18 7 1331 1932612 63032048656
      (relRow 18 7 0 3543243 188443383720
        (relRow 18 7 0 161172 124551411480
          (relRow 18 6 966306 0 32966
          (relRow 18 6 658845 0 29600
          (relRow 18 6 644204 322102 2921469 .empty .empty)
          (relRow 18 6 805255 161051 424779 .empty .empty))
          (relRow 18 7 0 15972 125621393352
          (relRow 18 7 0 1 49447080900 .empty .empty)
          (.empty)))
          (relRow 18 7 0 1800843 157924683540
          (relRow 18 7 0 1771572 144779352360
          (relRow 18 7 0 336743 135487208688 .empty .empty)
          (.empty))
          (relRow 18 7 0 2254714 100597770912
          (relRow 18 7 0 1933943 320310686208 .empty .empty)
          (.empty))))
        (relRow 18 7 0 12400927 1504769076
          (relRow 18 7 0 5636785 116994900416
          (relRow 18 7 0 5316014 141770054040
          (relRow 18 7 0 3718814 354582694728 .empty .empty)
          (.empty))
          (relRow 18 7 0 9018856 26444499192
          (relRow 18 7 0 7100885 70299041484 .empty .empty)
          (.empty)))
          (relRow 18 7 121 161051 18781028244
          (relRow 18 7 11 1771561 21255361182
          (relRow 18 7 1 0 6654999520 .empty .empty)
          (.empty))
          (relRow 18 7 1331 14641 22679343540
          (relRow 18 7 121 3543122 33041692194 .empty .empty)
          (.empty)))))
      (relRow 18 7 161051 3557763 134617374252
        (relRow 18 7 15972 0 6730958044
          (relRow 18 7 14641 1786202 78881157312
          (relRow 18 7 14641 1331 29120357880
          (relRow 18 7 1331 5314683 32663527968 .empty .empty)
          (relRow 18 7 14641 322102 32569945984 .empty .empty))
          (relRow 18 7 14641 7086244 22868224104
          (relRow 18 7 14641 3704173 100107702384 .empty .empty)
          (.empty)))
          (relRow 18 7 161051 175692 87611324208
          (relRow 18 7 161051 121 38173461010
          (relRow 18 7 29282 1771561 21772939536 .empty .empty)
          (.empty))
          (relRow 18 7 161051 2093663 113635163840
          (relRow 18 7 161051 1772892 107114087960 .empty .empty)
          (.empty))))
        (relRow 18 7 175692 3543122 36028642852
          (relRow 18 7 161172 0 7004039061
          (relRow 18 7 161051 8857805 12653710640
          (relRow 18 7 161051 5475734 102971381640 .empty .empty)
          (.empty))
          (relRow 18 7 175692 161051 20371678204
          (relRow 18 7 162382 1771561 22588562240 .empty .empty)
          (.empty)))
          (relRow 18 7 322102 5314683 38758565120
          (relRow 18 7 322102 1932612 73801971776
          (relRow 18 7 322102 14641 26110992864 .empty .empty)
          (.empty))
          (relRow 18 7 483153 1771561 25261720188
          (relRow 18 7 336743 0 7429408554 .empty .empty)
          (.empty))))))

private def chunk41 : Table :=
  relRow 18 7 5329324 1771561 48683943759
    (relRow 18 7 2093663 161051 28737991236
      (relRow 18 7 1772892 161051 25396879108
        (relRow 18 7 1771561 3865224 227383437168
          (relRow 18 7 1771561 1771682 172808009310
          (relRow 18 7 1771561 162382 146575777696
          (relRow 18 7 1771561 29282 72543881232 .empty .empty)
          (relRow 18 7 1771561 483153 55353078080 .empty .empty))
          (relRow 18 7 1771561 3544453 228590014968
          (relRow 18 7 1771561 1947253 385406687160 .empty .empty)
          (.empty)))
          (relRow 18 7 1771561 10629366 7401483972
          (relRow 18 7 1771561 7247295 93779792408
          (relRow 18 7 1771561 5329324 177247226880 .empty .empty)
          (.empty))
          (relRow 18 7 1771682 1771561 28164576017
          (relRow 18 7 1771572 0 8612750019 .empty .empty)
          (.empty))))
        (relRow 18 7 1932612 322102 49606691680
          (relRow 18 7 1786202 5314683 47467864662
          (relRow 18 7 1786202 14641 31383710844
          (relRow 18 7 1772892 3543122 45360728326 .empty .empty)
          (relRow 18 7 1786202 1932612 89540931712 .empty .empty))
          (relRow 18 7 1932612 1331 42197634112
          (relRow 18 7 1800843 0 8768035755 .empty .empty)
          (.empty)))
          (relRow 18 7 1932612 7086244 37143366000
          (relRow 18 7 1932612 3704173 157324995088
          (relRow 18 7 1932612 1786202 119026512510 .empty .empty)
          (.empty))
          (relRow 18 7 1947253 1771561 30090171043
          (relRow 18 7 1933943 0 9051239510 .empty .empty)
          (.empty)))))
      (relRow 18 7 3557763 3543122 62215649752
        (relRow 18 7 3543122 3557763 263829363360
          (relRow 18 7 3543122 175692 164336362152
          (relRow 18 7 2254714 0 9929333064
          (relRow 18 7 2093663 3543122 51692559582 .empty .empty)
          (relRow 18 7 3543122 121 66322162590 .empty .empty))
          (relRow 18 7 3543122 2093663 225788929216
          (relRow 18 7 3543122 1772892 196916804504 .empty .empty)
          (.empty)))
          (relRow 18 7 3543243 0 11066866387
          (relRow 18 7 3543122 8857805 27847085444
          (relRow 18 7 3543122 5475734 215337763656 .empty .empty)
          (.empty))
          (relRow 18 7 3557763 161051 34328305440
          (relRow 18 7 3544453 1771561 37057504788 .empty .empty)
          (.empty))))
        (relRow 18 7 5314683 1331 72096925368
          (relRow 18 7 3704173 5314683 71275495080
          (relRow 18 7 3704173 1932612 131218747344
          (relRow 18 7 3704173 14641 44684812770 .empty .empty)
          (.empty))
          (relRow 18 7 3865224 1771561 41065728628
          (relRow 18 7 3718814 0 11677909936 .empty .empty)
          (.empty)))
          (relRow 18 7 5314683 3704173 297164710308
          (relRow 18 7 5314683 1786202 213733765860
          (relRow 18 7 5314683 322102 90090477664 .empty .empty)
          (.empty))
          (relRow 18 7 5316014 0 14134832998
          (relRow 18 7 5314683 7086244 73219032354 .empty .empty)
          (.empty))))))
    (relRow 18 8 0 38974463 4601030145072
      (relRow 18 7 12400927 0 35177452332
        (relRow 18 7 7100885 0 18024902490
          (relRow 18 7 7086244 14641 74842009404
          (relRow 18 7 5475734 3543122 87703171798
          (relRow 18 7 5475734 161051 47657187904 .empty .empty)
          (relRow 18 7 5636785 0 15392645448 .empty .empty))
          (relRow 18 7 7086244 5314683 127942111800
          (relRow 18 7 7086244 1932612 228121363600 .empty .empty)
          (.empty)))
          (relRow 18 7 8857805 3543122 145724511934
          (relRow 18 7 8857805 161051 77531170764
          (relRow 18 7 7247295 1771561 65450301628 .empty .empty)
          (.empty))
          (relRow 18 7 10629366 1771561 102416957052
          (relRow 18 7 9018856 0 23456678836 .empty .empty)
          (.empty))))
        (relRow 18 8 0 3557763 1630915012096
          (relRow 18 8 0 162382 5110302391800
          (relRow 18 8 0 29282 2489702511232
          (relRow 18 8 0 1 7993174260096 .empty .empty)
          (.empty))
          (relRow 18 8 0 2093663 1504536618960
          (relRow 18 8 0 1771682 5682473723808 .empty .empty)
          (.empty)))
          (relRow 18 8 0 19662863 5035350822528
          (relRow 18 8 0 19487182 8797272283464
          (relRow 18 8 0 7086244 71376047680 .empty .empty)
          (.empty))
          (relRow 18 8 0 23191344 1528287630528
          (relRow 18 8 0 21260063 5571622187520 .empty .empty)
          (.empty)))))
      (relRow 18 8 121 1771561 4314920829816
        (relRow 18 8 0 81491806 154297072800
          (relRow 18 8 0 58462844 1609612221960
          (relRow 18 8 0 40760544 2765163908160
          (relRow 18 8 0 39296444 1265989261248 .empty .empty)
          (relRow 18 8 0 44289025 289555829280 .empty .empty))
          (relRow 18 8 0 77963325 435448790784
          (relRow 18 8 0 60394125 975947508864 .empty .empty)
          (.empty)))
          (relRow 18 8 0 155897368 1075134060
          (relRow 18 8 0 118694587 23763219480
          (relRow 18 8 0 97596906 101592900864 .empty .empty)
          (.empty))
          (relRow 18 8 11 19487171 6202207102912
          (relRow 18 8 1 0 4845294992704 .empty .empty)
          (.empty))))
        (relRow 18 8 14641 3543122 1968876607592
          (relRow 18 8 1331 21258732 5307558765464
          (relRow 18 8 1331 161051 4241749010322
          (relRow 18 8 121 38974342 3770252155056 .empty .empty)
          (.empty))
          (relRow 18 8 14641 14641 4780567011072
          (relRow 18 8 1331 58461513 1495933609090 .empty .empty)
          (.empty)))
          (relRow 18 8 14641 77948684 456723217710
          (relRow 18 8 14641 40745903 3181254201640
          (relRow 18 8 14641 19648222 5425885138920 .empty .empty)
          (.empty))
          (relRow 18 8 161051 1331 5839339222860
          (relRow 18 8 29282 0 5106415285272 .empty .empty)
          (.empty))))))

private def chunk42 : Table :=
  relRow 18 8 19487292 19487171 10914742357044
    (relRow 18 8 1932612 21258732 7229678043424
      (relRow 18 8 1771561 5314683 664087165504
        (relRow 18 8 175692 19487171 6890089772626
          (relRow 18 8 161051 60233074 1325101009536
          (relRow 18 8 161051 23030293 2392561035888
          (relRow 18 8 161051 19501812 6424353608496 .empty .empty)
          (relRow 18 8 161051 39135393 3457901972232 .empty .empty))
          (relRow 18 8 162382 0 5246539511478
          (relRow 18 8 161051 97435855 119990002752 .empty .empty)
          (.empty)))
          (relRow 18 8 1771561 121 7800786923928
          (relRow 18 8 322102 38974342 4442429595636
          (relRow 18 8 322102 1771561 5073974510424 .empty .empty)
          (.empty))
          (relRow 18 8 1771561 1786202 5663709638144
          (relRow 18 8 1771561 322102 2630130156180 .empty .empty)
          (.empty))))
        (relRow 18 8 1771561 116923026 31560127326
          (relRow 18 8 1771561 42517464 1607658916520
          (relRow 18 8 1771561 21419783 5848492247664
          (relRow 18 8 1771561 19488502 8613210164060 .empty .empty)
          (relRow 18 8 1771561 38988983 4545311101232 .empty .empty))
          (relRow 18 8 1771561 79720245 481628569032
          (relRow 18 8 1771561 58622564 1622617748688 .empty .empty)
          (.empty)))
          (relRow 18 8 1786202 1771561 5476753308536
          (relRow 18 8 1772892 19487171 7638119981850
          (relRow 18 8 1771682 0 5849223693696 .empty .empty)
          (.empty))
          (relRow 18 8 1932612 161051 5712273099060
          (relRow 18 8 1786202 38974342 4799441051972 .empty .empty)
          (.empty)))))
      (relRow 18 8 19487171 19487292 15355894183608
        (relRow 18 8 3704173 19487171 9837756246314
          (relRow 18 8 3543122 19648222 8439837433032
          (relRow 18 8 3543122 14641 7279601139328
          (relRow 18 8 1932612 58461513 2019358241814 .empty .empty)
          (relRow 18 8 3543122 3543122 3110066538248 .empty .empty))
          (relRow 18 8 3543122 77948684 698205097190
          (relRow 18 8 3543122 40745903 4996223766648 .empty .empty)
          (.empty)))
          (relRow 18 8 19487171 175692 9396978343248
          (relRow 18 8 19487171 11 13320194628818
          (relRow 18 8 5314683 38974342 6991362045936 .empty .empty)
          (.empty))
          (relRow 18 8 19487171 3704173 3556206714408
          (relRow 18 8 19487171 1772892 10285908633160 .empty .empty)
          (.empty))))
        (relRow 18 8 19487171 58476154 3131262125136
          (relRow 18 8 19487171 24801854 1304635474496
          (relRow 18 8 19487171 21273373 10944903452032
          (relRow 18 8 19487171 19809273 5116520290572 .empty .empty)
          (.empty))
          (relRow 18 8 19487171 40906954 5926848940920
          (relRow 18 8 19487171 38975673 8464920067410 .empty .empty)
          (.empty)))
          (relRow 18 8 19487171 99207416 241135749144
          (relRow 18 8 19487171 78109735 908527854762
          (relRow 18 8 19487171 62004635 1196992957752 .empty .empty)
          (.empty))
          (relRow 18 8 19487182 0 8236695771722
          (relRow 18 8 19487171 136410197 12759677658 .empty .empty)
          (.empty))))))
    (relRow 18 8 23030293 21258732 15188367446048
      (relRow 18 8 21258732 1331 12420328148510
        (relRow 18 8 19648222 3543122 4100942739688
          (relRow 18 8 19501812 21258732 10238354183120
          (relRow 18 8 19488502 38974342 6931523150282
          (relRow 18 8 19488502 1771561 7799474054048 .empty .empty)
          (relRow 18 8 19501812 161051 7916931305862 .empty .empty))
          (relRow 18 8 19648222 14641 9344962363952
          (relRow 18 8 19501812 58461513 2906769705832 .empty .empty)
          (.empty)))
          (relRow 18 8 19648222 77948684 957849695136
          (relRow 18 8 19648222 40745903 6725337189000
          (relRow 18 8 19648222 19648222 11061922160466 .empty .empty)
          (.empty))
          (relRow 18 8 19809273 19487171 12519312678984
          (relRow 18 8 19662863 0 8990260786108 .empty .empty)
          (.empty))))
        (relRow 18 8 21258732 97435855 289699861338
          (relRow 18 8 21258732 23030293 5871836174280
          (relRow 18 8 21258732 19501812 14413532626144
          (relRow 18 8 21258732 1932612 9975244002504 .empty .empty)
          (.empty))
          (relRow 18 8 21258732 60233074 3247052751728
          (relRow 18 8 21258732 39135393 8153743799670 .empty .empty)
          (.empty)))
          (relRow 18 8 21419783 1771561 10133788029144
          (relRow 18 8 21273373 19487171 13457706225720
          (relRow 18 8 21260063 0 9886000259522 .empty .empty)
          (.empty))
          (relRow 18 8 23030293 161051 11601926408490
          (relRow 18 8 21419783 38974342 9031660355614 .empty .empty)
          (.empty)))))
      (relRow 18 8 38974342 116923026 119285261190
        (relRow 18 8 38974342 19488502 25365571671620
          (relRow 18 8 38974342 322102 8191268443656
          (relRow 18 8 24801854 19487171 18778717306836
          (relRow 18 8 23030293 58461513 4279449828732 .empty .empty)
          (relRow 18 8 38974342 121 21209162460360 .empty .empty))
          (relRow 18 8 38974342 5314683 2425208378656
          (relRow 18 8 38974342 1786202 17489711013824 .empty .empty)
          (.empty)))
          (relRow 18 8 38974342 42517464 6038569370728
          (relRow 18 8 38974342 38988983 14607974783136
          (relRow 18 8 38974342 21419783 20031170166960 .empty .empty)
          (.empty))
          (relRow 18 8 38974342 79720245 1817353454256
          (relRow 18 8 38974342 58622564 5694195973260 .empty .empty)
          (.empty))))
        (relRow 18 8 39135393 21258732 19688794077544
          (relRow 18 8 38988983 1771561 13903525227784
          (relRow 18 8 38975673 19487171 18862646659206
          (relRow 18 8 38974463 0 13766633931204 .empty .empty)
          (.empty))
          (relRow 18 8 39135393 161051 14796394738848
          (relRow 18 8 38988983 38974342 12544722825456 .empty .empty)
          (.empty)))
          (relRow 18 8 40745903 14641 19068146003472
          (relRow 18 8 39296444 0 15477167444104
          (relRow 18 8 39135393 58461513 5629262749110 .empty .empty)
          (.empty))
          (relRow 18 8 40745903 19648222 23468945180220
          (relRow 18 8 40745903 3543122 8858425953928 .empty .empty)
          (.empty))))))

private def chunk43 : Table :=
  relRow 18 9 3543122 643076643 4213463484366
    (relRow 18 8 77948684 77948684 5851417067142
      (relRow 18 8 58462844 0 22696517916036
        (relRow 18 8 58461513 1932612 28608937713696
          (relRow 18 8 42517464 1771561 19605036233320
          (relRow 18 8 40760544 0 16556951383416
          (relRow 18 8 40745903 77948684 2090111479778 .empty .empty)
          (relRow 18 8 40906954 19487171 23776869633586 .empty .empty))
          (relRow 18 8 58461513 1331 32381200733790
          (relRow 18 8 42517464 38974342 17752999574204 .empty .empty)
          (.empty)))
          (relRow 18 8 58461513 39135393 24217976555190
          (relRow 18 8 58461513 23030293 18111029325336
          (relRow 18 8 58461513 19501812 40062126200784 .empty .empty)
          (.empty))
          (relRow 18 8 58461513 97435855 921625823682
          (relRow 18 8 58461513 60233074 10248431284032 .empty .empty)
          (.empty))))
        (relRow 18 8 60394125 0 27878927996110
          (relRow 18 8 60233074 161051 28950356149314
          (relRow 18 8 58622564 1771561 24864757132344
          (relRow 18 8 58476154 19487171 32244230422492 .empty .empty)
          (relRow 18 8 58622564 38974342 22745551658034 .empty .empty))
          (relRow 18 8 60233074 58461513 11397691179072
          (relRow 18 8 60233074 21258732 39564867564736 .empty .empty)
          (.empty)))
          (relRow 18 8 77948684 3543122 23738780245000
          (relRow 18 8 77948684 14641 47754152245472
          (relRow 18 8 62004635 19487171 43943020405208 .empty .empty)
          (.empty))
          (relRow 18 8 77948684 40745903 40706674064760
          (relRow 18 8 77948684 19648222 61766438016528 .empty .empty)
          (.empty)))))
      (relRow 18 8 118694587 0 105077054627452
        (relRow 18 8 97435855 21258732 98523972483904
          (relRow 18 8 79720245 38974342 43169570552896
          (relRow 18 8 78109735 19487171 55352700697554
          (relRow 18 8 77963325 0 37125582173332 .empty .empty)
          (relRow 18 8 79720245 1771561 46567816755048 .empty .empty))
          (relRow 18 8 97435855 161051 69543412806042
          (relRow 18 8 81491806 0 49110316398648 .empty .empty)
          (.empty)))
          (relRow 18 8 99207416 19487171 99418608425380
          (relRow 18 8 97596906 0 61080648006628
          (relRow 18 8 97435855 58461513 28940688321420 .empty .empty)
          (.empty))
          (relRow 18 8 116923026 38974342 101175451785852
          (relRow 18 8 116923026 1771561 106947496219848 .empty .empty)
          (.empty))))
        (relRow 18 9 1772892 0 50083520291840
          (relRow 18 9 0 1929229929 34459425
          (relRow 18 8 155897368 0 219155558223376
          (relRow 18 8 136410197 19487171 218202978495336 .empty .empty)
          (.empty))
          (relRow 18 9 322102 214358881 35200089165720
          (relRow 18 9 175692 0 46643991956700 .empty .empty)
          (.empty)))
          (relRow 18 9 1932612 428717762 14545108988460
          (relRow 18 9 1932612 19487171 16784852179456
          (relRow 18 9 1786202 214358881 36857298127548 .empty .empty)
          (.empty))
          (relRow 18 9 3543122 233846052 13526916838704
          (relRow 18 9 3543122 1771561 15364456179312 .empty .empty)
          (.empty))))))
    (relRow 18 9 214358881 1714871048 1571349780
      (relRow 18 9 23030293 214358881 65571997410832
        (relRow 18 9 19648222 643076643 4748182974144
          (relRow 18 9 19501812 428717762 17044702756436
          (relRow 18 9 19488502 214358881 43892648439488
          (relRow 18 9 19487292 0 60168532937552 .empty .empty)
          (relRow 18 9 19501812 19487171 19760194848184 .empty .empty))
          (relRow 18 9 19648222 233846052 15322247221632
          (relRow 18 9 19648222 1771561 17286192783744 .empty .empty)
          (.empty)))
          (relRow 18 9 21258732 216130442 14089321295880
          (relRow 18 9 21258732 38974342 3335264116960
          (relRow 18 9 21258732 161051 18672499597632 .empty .empty)
          (.empty))
          (relRow 18 9 21258732 857435524 1108701187776
          (relRow 18 9 21258732 448204933 6694064638992 .empty .empty)
          (.empty))))
        (relRow 18 9 38974342 662563814 2454864534720
          (relRow 18 9 38974342 214519932 17655426366720
          (relRow 18 9 38974342 21258732 7097471839296
          (relRow 18 9 38974342 14641 24362286195680 .empty .empty)
          (.empty))
          (relRow 18 9 38974342 430489323 7168505337792
          (relRow 18 9 38974342 253333223 3546728626560 .empty .empty)
          (.empty)))
          (relRow 18 9 40745903 428717762 29917324269224
          (relRow 18 9 39135393 214358881 72455179662656
          (relRow 18 9 38974342 1071794405 258718299840 .empty .empty)
          (.empty))
          (relRow 18 9 58461513 643076643 9693158704176
          (relRow 18 9 58461513 233846052 33862361848992 .empty .empty)
          (.empty)))))
      (relRow 18 9 214680983 0 127509749949456
        (relRow 18 9 214373522 643076643 8831770934508
          (relRow 18 9 214360212 428717762 31111134604416
          (relRow 18 9 214359002 214358881 77806292653096
          (relRow 18 9 214358892 0 102853700655136 .empty .empty)
          (relRow 18 9 214360212 19487171 36744890101952 .empty .empty))
          (relRow 18 9 214373522 233846052 29172501093968
          (relRow 18 9 214373522 1771561 31882101079788 .empty .empty)
          (.empty)))
          (relRow 18 9 214519932 216130442 26027692465908
          (relRow 18 9 214519932 38974342 6636838042736
          (relRow 18 9 214519932 161051 33052137558240 .empty .empty)
          (.empty))
          (relRow 18 9 214519932 857435524 2039758221852
          (relRow 18 9 214519932 448204933 12594249203616 .empty .empty)
          (.empty))))
        (relRow 18 9 216130442 662563814 4124356168392
          (relRow 18 9 216130442 214519932 28838896424928
          (relRow 18 9 216130442 21258732 12506858482104
          (relRow 18 9 216130442 14641 38481983624880 .empty .empty)
          (.empty))
          (relRow 18 9 216130442 430489323 11974358993310
          (relRow 18 9 216130442 253333223 6140784983904 .empty .empty)
          (.empty)))
          (relRow 18 9 216291493 214358881 104534515699940
          (relRow 18 9 216145083 0 133195061418008
          (relRow 18 9 216130442 1071794405 428303168748 .empty .empty)
          (.empty))
          (relRow 18 9 217902003 428717762 44581821291504
          (relRow 18 9 217902003 19487171 55839542639248 .empty .empty)
          (.empty))))))

private def chunk44 : Table :=
  relRow 18 9 430489323 857435524 6253875251532
    (relRow 18 9 428717762 1932612 31565744891712
      (relRow 18 9 234007103 19487171 61930336192528
        (relRow 18 9 233846052 467692104 3646973471760
          (relRow 18 9 233846052 214373522 38795815431240
          (relRow 18 9 233846052 19648222 16289936968512
          (relRow 18 9 233846052 3543122 6959238520464 .empty .empty)
          (relRow 18 9 233846052 58461513 1159508411040 .empty .empty))
          (relRow 18 9 233846052 428878813 15521202332640
          (relRow 18 9 233846052 235617613 13739222404944 .empty .empty)
          (.empty)))
          (relRow 18 9 233846052 1286153286 96330173940
          (relRow 18 9 233846052 876922695 1299113361000
          (relRow 18 9 233846052 644848204 4628020442472 .empty .empty)
          (.empty))
          (relRow 18 9 233860693 214358881 120344423673304
          (relRow 18 9 233847383 0 156373890428672 .empty .empty)
          (.empty))))
        (relRow 18 9 253333223 216130442 56589201314640
          (relRow 18 9 235617613 643076643 14854616667684
          (relRow 18 9 235617613 1771561 59015443716816
          (relRow 18 9 234007103 428717762 49407004617608 .empty .empty)
          (relRow 18 9 235617613 233846052 52313784057592 .empty .empty))
          (relRow 18 9 253333223 38974342 15274599369168
          (relRow 18 9 253333223 161051 72415877351264 .empty .empty)
          (.empty)))
          (relRow 18 9 255104784 214358881 201083696830556
          (relRow 18 9 253333223 857435524 4028562633996
          (relRow 18 9 253333223 448204933 26637349292112 .empty .empty)
          (.empty))
          (relRow 18 9 428717762 121 110039812529136
          (relRow 18 9 272820394 428717762 94069614970080 .empty .empty)
          (.empty)))))
      (relRow 18 9 428717762 1500512167 36637260660
        (relRow 18 9 428717762 428732403 35079076159740
          (relRow 18 9 428717762 217902003 13607983550574
          (relRow 18 9 428717762 40745903 7071975527616
          (relRow 18 9 428717762 19501812 38015050911600 .empty .empty)
          (relRow 18 9 428717762 214360212 85346389569600 .empty .empty))
          (relRow 18 9 428717762 272820394 2591220484800
          (relRow 18 9 428717762 234007103 31435590077568 .empty .empty)
          (.empty)))
          (relRow 18 9 428717762 682050985 2824829195760
          (relRow 18 9 428717762 643237694 10352162312352
          (relRow 18 9 428717762 449976494 14574920143104 .empty .empty)
          (.empty))
          (relRow 18 9 428717762 1091281576 641184223680
          (relRow 18 9 428717762 859207085 2571200731008 .empty .empty)
          (.empty))))
        (relRow 18 9 428878813 233846052 88596845146912
          (relRow 18 9 428732403 19487171 105232753072232
          (relRow 18 9 428719093 214358881 201428357114304
          (relRow 18 9 428717883 0 255808014149608 .empty .empty)
          (.empty))
          (relRow 18 9 428878813 1771561 96724052212296
          (relRow 18 9 428732403 428717762 83859954397688 .empty .empty)
          (.empty)))
          (relRow 18 9 430489323 38974342 24224955825472
          (relRow 18 9 430489323 161051 107242612997664
          (relRow 18 9 428878813 643076643 25029606735864 .empty .empty)
          (.empty))
          (relRow 18 9 430489323 448204933 41572803323952
          (relRow 18 9 430489323 216130442 86540996687712 .empty .empty)
          (.empty))))))
    (relRow 18 9 643076643 467692104 25949614043232
      (relRow 18 9 449976494 428717762 135445379391968
        (relRow 18 9 448204933 430489323 46790483795784
          (relRow 18 9 448204933 21258732 54597549480048
          (relRow 18 9 432260884 214358881 281697386357568
          (relRow 18 9 430650374 0 334487319238160 .empty .empty)
          (relRow 18 9 448204933 14641 140522775541480 .empty .empty))
          (relRow 18 9 448204933 253333223 26248835776032
          (relRow 18 9 448204933 214519932 109658649364416 .empty .empty)
          (.empty)))
          (relRow 18 9 448219574 0 381871104178756
          (relRow 18 9 448204933 1071794405 1551020083704
          (relRow 18 9 448204933 662563814 16038379395360 .empty .empty)
          (.empty))
          (relRow 18 9 449976494 19487171 178828151509152
          (relRow 18 9 448365984 214358881 309188832134896 .empty .empty)
          (.empty))))
        (relRow 18 9 643076643 3543122 49830500737152
          (relRow 18 9 467692104 643076643 46082211355680
          (relRow 18 9 467692104 233846052 172559330310144
          (relRow 18 9 467692104 1771561 192877194436728 .empty .empty)
          (.empty))
          (relRow 18 9 643076643 1331 277411168752336
          (relRow 18 9 487179275 214358881 565598856971040 .empty .empty)
          (.empty)))
          (relRow 18 9 643076643 214373522 222497439496560
          (relRow 18 9 643076643 58461513 9271201165344
          (relRow 18 9 643076643 19648222 111754815488064 .empty .empty)
          (.empty))
          (relRow 18 9 643076643 428878813 95138098518528
          (relRow 18 9 643076643 235617613 98071798054032 .empty .empty)
          (.empty)))))
      (relRow 18 9 662563814 38974342 84415955755408
        (relRow 18 9 643237694 428717762 213045365971032
          (relRow 18 9 643077974 0 601857343887752
          (relRow 18 9 643076643 876922695 8506495651176
          (relRow 18 9 643076643 644848204 29838925002636 .empty .empty)
          (relRow 18 9 643076643 1286153286 595476574056 .empty .empty))
          (relRow 18 9 643237694 19487171 279260880603232
          (relRow 18 9 643091284 214358881 491186164404264 .empty .empty)
          (.empty)))
          (relRow 18 9 644848204 643076643 67629191494320
          (relRow 18 9 644848204 233846052 252332226828408
          (relRow 18 9 644848204 1771561 274516324530168 .empty .empty)
          (.empty))
          (relRow 18 9 662563814 161051 340771646715648
          (relRow 18 9 646619765 0 823739655187672 .empty .empty)
          (.empty))))
        (relRow 18 9 682050985 19487171 519562951820816
          (relRow 18 9 662563814 857435524 19281576313188
          (relRow 18 9 662563814 448204933 135531369730656
          (relRow 18 9 662563814 216130442 281614130121768 .empty .empty)
          (.empty))
          (relRow 18 9 664335375 214358881 775015836147484
          (relRow 18 9 662724865 0 899872917431552 .empty .empty)
          (.empty)))
          (relRow 18 9 857435524 21258732 292442290737984
          (relRow 18 9 857435524 14641 635044040156280
          (relRow 18 9 682050985 428717762 378659562270584 .empty .empty)
          (.empty))
          (relRow 18 9 857435524 253333223 143421477707808
          (relRow 18 9 857435524 214519932 525276844963776 .empty .empty)
          (.empty))))))

private def chunk45 : Table :=
  relRow 19 6 1331 175692 1008300
    (relRow 18 9 1305640457 214358881 6628869189793504
      (relRow 18 9 1071794405 38974342 377997243898000
        (relRow 18 9 876922695 1771561 790237888316160
          (relRow 18 9 857596575 214358881 1156620329144240
          (relRow 18 9 857435524 1071794405 7601036100336
          (relRow 18 9 857435524 662563814 82402564179744 .empty .empty)
          (relRow 18 9 857450165 0 1363878115016636 .empty .empty))
          (relRow 18 9 859207085 428717762 529408111137216
          (relRow 18 9 859207085 19487171 718837381225168 .empty .empty)
          (.empty)))
          (relRow 18 9 878694256 0 2106088385022160
          (relRow 18 9 876922695 643076643 187569905112720
          (relRow 18 9 876922695 233846052 730548035965984 .empty .empty)
          (.empty))
          (relRow 18 9 1071794405 161051 1368817561393440
          (relRow 18 9 896409866 214358881 2012433225887072 .empty .empty)
          (.empty))))
        (relRow 18 9 1091281576 428717762 1367023243464896
          (relRow 18 9 1071955456 0 3027417152629880
          (relRow 18 9 1071794405 448204933 582398280115920
          (relRow 18 9 1071794405 216130442 1181071921150248 .empty .empty)
          (relRow 18 9 1071794405 857435524 79806238099020 .empty .empty))
          (relRow 18 9 1091281576 19487171 1912052884331424
          (relRow 18 9 1073565966 214358881 2705536557613068 .empty .empty)
          (.empty)))
          (relRow 18 9 1286153286 233846052 2743604427591168
          (relRow 18 9 1286153286 1771561 2892687975829128
          (relRow 18 9 1110768747 0 5156756767855248 .empty .empty)
          (.empty))
          (relRow 18 9 1287924847 0 6738499686881968
          (relRow 18 9 1286153286 643076643 685886751409968 .empty .empty)
          (.empty)))))
      (relRow 19 6 0 161062 2483715
        (relRow 19 5 0 73205 48
          (relRow 18 9 1714871048 214358881 20585764262002464
          (relRow 18 9 1500512167 428717762 4559261897171208
          (relRow 18 9 1500512167 19487171 6468438267401872 .empty .empty)
          (relRow 18 9 1519999338 0 15788002527004936 .empty .empty))
          (relRow 19 5 0 45254 8
          (relRow 18 9 1929229929 0 46217170383303616 .empty .empty)
          (.empty)))
          (relRow 19 6 0 2662 1709631
          (relRow 19 6 0 1 140364
          (relRow 19 5 14641 58564 1 .empty .empty)
          (.empty))
          (relRow 19 6 0 43923 7990624
          (relRow 19 6 0 14762 3086408 .empty .empty)
          (.empty))))
        (relRow 19 6 0 966306 59809860
          (relRow 19 6 0 351384 134532708
          (relRow 19 6 0 322223 19674780
          (relRow 19 6 0 177023 45683718 .empty .empty)
          (.empty))
          (relRow 19 6 0 658845 217613160
          (relRow 19 6 0 484484 85730805 .empty .empty)
          (.empty)))
          (relRow 19 6 121 14641 47304
          (relRow 19 6 11 161051 31518
          (relRow 19 6 1 0 1677 .empty .empty)
          (.empty))
          (relRow 19 6 1331 1331 70197
          (relRow 19 6 121 322102 323890 .empty .empty)
          (.empty))))))
    (relRow 19 6 175692 175692 1101528
      (relRow 19 6 161051 11 124230
        (relRow 19 6 14641 644204 9700860
          (relRow 19 6 14641 29282 788920
          (relRow 19 6 2662 0 1677
          (relRow 19 6 1331 483153 2149356 .empty .empty)
          (relRow 19 6 14641 121 93792 .empty .empty))
          (relRow 19 6 14641 336743 10144744
          (relRow 19 6 14641 162382 1498584 .empty .empty)
          (.empty)))
          (relRow 19 6 29282 14641 47520
          (relRow 19 6 15972 161051 31577
          (relRow 19 6 14762 0 1678 .empty .empty)
          (.empty))
          (relRow 19 6 43923 0 1680
          (relRow 19 6 29282 322102 326684 .empty .empty)
          (.empty))))
        (relRow 19 6 161051 805255 34602705
          (relRow 19 6 161051 190333 17569032
          (relRow 19 6 161051 161172 2162260
          (relRow 19 6 161051 15972 2537964 .empty .empty)
          (.empty))
          (relRow 19 6 161051 497794 68168574
          (relRow 19 6 161051 323433 16561641 .empty .empty)
          (.empty)))
          (relRow 19 6 162382 14641 50218
          (relRow 19 6 161172 161051 33242
          (relRow 19 6 161062 0 1737 .empty .empty)
          (.empty))
          (relRow 19 6 175692 1331 74715
          (relRow 19 6 162382 322102 349908 .empty .empty)
          (.empty)))))
      (relRow 19 6 351384 0 1800
        (relRow 19 6 322102 336743 12566552
          (relRow 19 6 322102 121 105416
          (relRow 19 6 177023 0 1738
          (relRow 19 6 175692 483153 2407700 .empty .empty)
          (relRow 19 6 190333 161051 33360 .empty .empty))
          (relRow 19 6 322102 162382 1762134
          (relRow 19 6 322102 29282 938104 .empty .empty)
          (.empty)))
          (relRow 19 6 323433 161051 35027
          (relRow 19 6 322223 0 1798
          (relRow 19 6 322102 644204 12597852 .empty .empty)
          (.empty))
          (relRow 19 6 336743 322102 378830
          (relRow 19 6 336743 14641 53352 .empty .empty)
          (.empty))))
        (relRow 19 6 644204 14641 59632
          (relRow 19 6 483153 483153 2931588
          (relRow 19 6 483153 175692 1289220
          (relRow 19 6 483153 1331 83769 .empty .empty)
          (.empty))
          (relRow 19 6 497794 161051 36932
          (relRow 19 6 484484 0 1860 .empty .empty)
          (.empty)))
          (relRow 19 6 805255 161051 40748
          (relRow 19 6 658845 0 1924
          (relRow 19 6 644204 322102 437004 .empty .empty)
          (.empty))
          (relRow 19 7 0 1 46584996640
          (relRow 19 6 966306 0 2052 .empty .empty)
          (.empty))))))

private def chunk46 : Table :=
  relRow 19 7 1771561 5329324 406430921058
    (relRow 19 7 15972 0 4178220904
      (relRow 19 7 0 12400927 7401483972
        (relRow 19 7 0 3543243 338016470280
          (relRow 19 7 0 1800843 309187353168
          (relRow 19 7 0 336743 272932486368
          (relRow 19 7 0 161172 170252063240 .empty .empty)
          (relRow 19 7 0 1771572 185873393376 .empty .empty))
          (relRow 19 7 0 2254714 282623405760
          (relRow 19 7 0 1933943 612932148240 .empty .empty)
          (.empty)))
          (relRow 19 7 0 5636785 433326200448
          (relRow 19 7 0 5316014 359244126840
          (relRow 19 7 0 3718814 954964542816 .empty .empty)
          (.empty))
          (relRow 19 7 0 9018856 119087213688
          (relRow 19 7 0 7100885 245851899192 .empty .empty)
          (.empty))))
        (relRow 19 7 1331 5314683 49895297130
          (relRow 19 7 121 3543122 36368074904
          (relRow 19 7 11 1771561 17335047375
          (relRow 19 7 1 0 4154555275 .empty .empty)
          (relRow 19 7 121 161051 16335603876 .empty .empty))
          (relRow 19 7 1331 1932612 74728632260
          (relRow 19 7 1331 14641 20740291284 .empty .empty)
          (.empty)))
          (relRow 19 7 14641 1786202 97595906748
          (relRow 19 7 14641 322102 41188811720
          (relRow 19 7 14641 1331 27023517064 .empty .empty)
          (.empty))
          (relRow 19 7 14641 7086244 49086422889
          (relRow 19 7 14641 3704173 164787867156 .empty .empty)
          (.empty)))))
      (relRow 19 7 322102 14641 22851793986
        (relRow 19 7 161051 5475734 236179075352
          (relRow 19 7 161051 1772892 132690216816
          (relRow 19 7 161051 121 35033484855
          (relRow 19 7 29282 1771561 17562001677 .empty .empty)
          (relRow 19 7 161051 175692 113486763420 .empty .empty))
          (relRow 19 7 161051 3557763 227706332202
          (relRow 19 7 161051 2093663 197802747584 .empty .empty)
          (.empty)))
          (relRow 19 7 162382 1771561 18046827158
          (relRow 19 7 161172 0 4296039110
          (relRow 19 7 161051 8857805 37523399286 .empty .empty)
          (.empty))
          (relRow 19 7 175692 3543122 38539868311
          (relRow 19 7 175692 161051 17244435500 .empty .empty)
          (.empty))))
        (relRow 19 7 1771561 162382 185998043664
          (relRow 19 7 483153 1771561 19471707456
          (relRow 19 7 322102 5314683 56424569162
          (relRow 19 7 322102 1932612 83562566580 .empty .empty)
          (.empty))
          (relRow 19 7 1771561 29282 94159460412
          (relRow 19 7 1771561 11 51677638446 .empty .empty)
          (.empty)))
          (relRow 19 7 1771561 1947253 671161925388
          (relRow 19 7 1771561 1771682 207158332225
          (relRow 19 7 1771561 483153 99238283216 .empty .empty)
          (.empty))
          (relRow 19 7 1771561 3865224 540734975568
          (relRow 19 7 1771561 3544453 378428884680 .empty .empty)
          (.empty))))))
    (relRow 19 7 3543122 5475734 441389156424
      (relRow 19 7 1932612 1786202 135978511089
        (relRow 19 7 1786202 14641 26939116644
          (relRow 19 7 1771682 1771561 21756338987
          (relRow 19 7 1771561 10629366 27910424325
          (relRow 19 7 1771561 7247295 289958733162 .empty .empty)
          (relRow 19 7 1771572 0 5110286046 .empty .empty))
          (relRow 19 7 1772892 3543122 47053136958
          (relRow 19 7 1772892 161051 20883000136 .empty .empty)
          (.empty)))
          (relRow 19 7 1800843 0 5158208872
          (relRow 19 7 1786202 5314683 67693111305
          (relRow 19 7 1786202 1932612 99418638152 .empty .empty)
          (.empty))
          (relRow 19 7 1932612 322102 57986712656
          (relRow 19 7 1932612 1331 36317407488 .empty .empty)
          (.empty))))
        (relRow 19 7 2093663 3543122 51562241318
          (relRow 19 7 1933943 0 5278550126
          (relRow 19 7 1932612 7086244 73217782704
          (relRow 19 7 1932612 3704173 238334901720 .empty .empty)
          (.empty))
          (relRow 19 7 2093663 161051 22756883668
          (relRow 19 7 1947253 1771561 22718516824 .empty .empty)
          (.empty)))
          (relRow 19 7 3543122 1772892 220489280424
          (relRow 19 7 3543122 175692 192530441136
          (relRow 19 7 3543122 121 55349702275 .empty .empty)
          (.empty))
          (relRow 19 7 3543122 3557763 401096338560
          (relRow 19 7 3543122 2093663 353242643824 .empty .empty)
          (.empty)))))
      (relRow 19 7 5314683 1786202 222182841453
        (relRow 19 7 3704173 1932612 135626308072
          (relRow 19 7 3557763 161051 26664042200
          (relRow 19 7 3543243 0 6252901628
          (relRow 19 7 3543122 8857805 73718685360 .empty .empty)
          (relRow 19 7 3544453 1771561 27159301230 .empty .empty))
          (relRow 19 7 3704173 14641 35774666220
          (relRow 19 7 3557763 3543122 60802178211 .empty .empty)
          (.empty)))
          (relRow 19 7 3865224 1771561 29131948880
          (relRow 19 7 3718814 0 6472843954
          (relRow 19 7 3704173 5314683 94363470246 .empty .empty)
          (.empty))
          (relRow 19 7 5314683 322102 95958948296
          (relRow 19 7 5314683 1331 56677752304 .empty .empty)
          (.empty))))
        (relRow 19 7 5475734 3543122 80293505506
          (relRow 19 7 5316014 0 7615544332
          (relRow 19 7 5314683 7086244 130561623396
          (relRow 19 7 5314683 3704173 408377959572 .empty .empty)
          (.empty))
          (relRow 19 7 5475734 161051 34758571844
          (relRow 19 7 5329324 1771561 33842672958 .empty .empty)
          (.empty)))
          (relRow 19 7 7086244 1932612 216202293116
          (relRow 19 7 7086244 14641 55034052378
          (relRow 19 7 5636785 0 8063084644 .empty .empty)
          (.empty))
          (relRow 19 7 7100885 0 9257544796
          (relRow 19 7 7086244 5314683 154878316002 .empty .empty)
          (.empty))))))

private def chunk47 : Table :=
  relRow 19 8 1771561 1786202 36786526199008
    (relRow 19 8 0 118694587 304256003796
      (relRow 19 8 0 19487182 56735644349202
        (relRow 19 8 0 29282 19122268044288
          (relRow 19 7 10629366 1771561 62316670212
          (relRow 19 7 8857805 3543122 123015553614
          (relRow 19 7 8857805 161051 52275840716 .empty .empty)
          (relRow 19 7 9018856 0 11421971350 .empty .empty))
          (relRow 19 8 0 1 38762359941632
          (relRow 19 7 12400927 0 15976117888 .empty .empty)
          (.empty)))
          (relRow 19 8 0 2093663 18176898683376
          (relRow 19 8 0 1771682 41491098826752
          (relRow 19 8 0 162382 38726762720190 .empty .empty)
          (.empty))
          (relRow 19 8 0 7086244 1328174331008
          (relRow 19 8 0 3557763 19202925706656 .empty .empty)
          (.empty))))
        (relRow 19 8 0 44289025 4519953307536
          (relRow 19 8 0 38974463 37977407113944
          (relRow 19 8 0 21260063 54050122788600
          (relRow 19 8 0 19662863 50373579724416 .empty .empty)
          (relRow 19 8 0 23191344 22430874317400 .empty .empty))
          (relRow 19 8 0 40760544 32760542461056
          (relRow 19 8 0 39296444 15490226207268 .empty .empty)
          (.empty)))
          (relRow 19 8 0 77963325 4958154995976
          (relRow 19 8 0 60394125 13147387466904
          (relRow 19 8 0 58462844 15944588112860 .empty .empty)
          (.empty))
          (relRow 19 8 0 97596906 1268497863018
          (relRow 19 8 0 81491806 2160250095816 .empty .empty)
          (.empty)))))
      (relRow 19 8 14641 77948684 3434778739864
        (relRow 19 8 1331 21258732 29227787482844
          (relRow 19 8 121 1771561 17993639129864
          (relRow 19 8 1 0 14752276625264
          (relRow 19 8 0 155897368 12759677658 .empty .empty)
          (relRow 19 8 11 19487171 24257134195370 .empty .empty))
          (relRow 19 8 1331 161051 18511065474774
          (relRow 19 8 121 38974342 18915507778632 .empty .empty)
          (.empty)))
          (relRow 19 8 14641 3543122 12080549769024
          (relRow 19 8 14641 14641 21584916747600
          (relRow 19 8 1331 58461513 9391728367414 .empty .empty)
          (.empty))
          (relRow 19 8 14641 40745903 22569368168160
          (relRow 19 8 14641 19648222 31234275669828 .empty .empty)
          (.empty))))
        (relRow 19 8 161051 60233074 11496478266212
          (relRow 19 8 161051 19501812 37971252988992
          (relRow 19 8 161051 1932612 27543001258872
          (relRow 19 8 161051 1331 26670243764070 .empty .empty)
          (.empty))
          (relRow 19 8 161051 39135393 25520170585734
          (relRow 19 8 161051 23030293 19514870153256 .empty .empty)
          (.empty)))
          (relRow 19 8 322102 38974342 21194927599356
          (relRow 19 8 175692 19487171 25963301068860
          (relRow 19 8 161051 97435855 1042338844116 .empty .empty)
          (.empty))
          (relRow 19 8 1771561 322102 17294743980720
          (relRow 19 8 1771561 121 35240121514536 .empty .empty)
          (.empty))))))
    (relRow 19 8 19487171 38975673 60211630806750
      (relRow 19 8 3543122 19648222 44300739690528
        (relRow 19 8 1771561 79720245 4775685442068
          (relRow 19 8 1771561 38988983 34036606996152
          (relRow 19 8 1771561 19488502 50987814825200
          (relRow 19 8 1771561 5314683 6320730847408 .empty .empty)
          (relRow 19 8 1771561 21419783 49253118388296 .empty .empty))
          (relRow 19 8 1771561 58622564 14493014691048
          (relRow 19 8 1771561 42517464 16215268408824 .empty .empty)
          (.empty)))
          (relRow 19 8 1786202 38974342 22704679750208
          (relRow 19 8 1772892 19487171 28344320163310
          (relRow 19 8 1771561 116923026 300233244870 .empty .empty)
          (.empty))
          (relRow 19 8 1932612 58461513 11915818338842
          (relRow 19 8 1932612 21258732 36925044191916 .empty .empty)
          (.empty))))
        (relRow 19 8 19487171 1772892 63962577978740
          (relRow 19 8 5314683 38974342 30572962371492
          (relRow 19 8 3543122 77948684 4933995969164
          (relRow 19 8 3543122 40745903 32521051708856 .empty .empty)
          (.empty))
          (relRow 19 8 19487171 175692 59828233708656
          (relRow 19 8 19487171 11 57706317482954 .empty .empty)
          (.empty)))
          (relRow 19 8 19487171 19809273 41534959608594
          (relRow 19 8 19487171 19487292 86842395954984
          (relRow 19 8 19487171 3704173 32388803432760 .empty .empty)
          (.empty))
          (relRow 19 8 19487171 24801854 14269478498128
          (relRow 19 8 19487171 21273373 87590503684800 .empty .empty)
          (.empty)))))
      (relRow 19 8 19501812 58461513 16467601269900
        (relRow 19 8 19487182 0 23104381487266
          (relRow 19 8 19487171 78109735 8638044100152
          (relRow 19 8 19487171 58476154 26376823660504
          (relRow 19 8 19487171 40906954 56869252028028 .empty .empty)
          (relRow 19 8 19487171 62004635 12649669774600 .empty .empty))
          (relRow 19 8 19487171 136410197 120790030266
          (relRow 19 8 19487171 99207416 2423197676124 .empty .empty)
          (.empty)))
          (relRow 19 8 19488502 38974342 31551952391928
          (relRow 19 8 19488502 1771561 29496046940064
          (relRow 19 8 19487292 19487171 39022467787648 .empty .empty)
          (.empty))
          (relRow 19 8 19501812 21258732 50384449921432
          (relRow 19 8 19501812 161051 31148232530796 .empty .empty)
          (.empty))))
        (relRow 19 8 19809273 19487171 42833584149498
          (relRow 19 8 19648222 19648222 56382844034160
          (relRow 19 8 19648222 3543122 21986691061872
          (relRow 19 8 19648222 14641 37671160679184 .empty .empty)
          (.empty))
          (relRow 19 8 19648222 77948684 6478721851642
          (relRow 19 8 19648222 40745903 42056566875372 .empty .empty)
          (.empty)))
          (relRow 19 8 21258732 19501812 74529196558784
          (relRow 19 8 21258732 1932612 54974766445260
          (relRow 19 8 21258732 1331 50078528974610 .empty .empty)
          (.empty))
          (relRow 19 8 21258732 39135393 52361244940314
          (relRow 19 8 21258732 23030293 40758134210920 .empty .empty)
          (.empty))))))

private def chunk48 : Table :=
  relRow 19 8 77963325 0 83213828097372
    (relRow 19 8 40745903 19648222 106568096706324
      (relRow 19 8 38974342 42517464 48408661006152
        (relRow 19 8 38974342 322102 44692196662548
          (relRow 19 8 23030293 21258732 68894962593232
          (relRow 19 8 21273373 19487171 45635645656420
          (relRow 19 8 21258732 97435855 2231663243230 .empty .empty)
          (relRow 19 8 21419783 38974342 38634718365516 .empty .empty))
          (relRow 19 8 38974342 121 82861265392152
          (relRow 19 8 23030293 58461513 22644079723160 .empty .empty)
          (.empty)))
          (relRow 19 8 38974342 19488502 127416936815880
          (relRow 19 8 38974342 5314683 17928155834928
          (relRow 19 8 38974342 1786202 94363855159680 .empty .empty)
          (.empty))
          (relRow 19 8 38974342 38988983 91123507694664
          (relRow 19 8 38974342 21419783 136093189070544 .empty .empty)
          (.empty))))
        (relRow 19 8 38988983 38974342 52106690648972
          (relRow 19 8 38974463 0 35740119835026
          (relRow 19 8 38974342 79720245 14748436324364
          (relRow 19 8 38974342 58622564 41741455422216 .empty .empty)
          (relRow 19 8 38974342 116923026 946962175158 .empty .empty))
          (relRow 19 8 38988983 1771561 47954570183760
          (relRow 19 8 38975673 19487171 61972710143530 .empty .empty)
          (.empty)))
          (relRow 19 8 39135393 58461513 28961331281346
          (relRow 19 8 39135393 21258732 87199849597548
          (relRow 19 8 39135393 161051 52703747716500 .empty .empty)
          (.empty))
          (relRow 19 8 40745903 3543122 41894756906304
          (relRow 19 8 40745903 14641 68818970441584 .empty .empty)
          (.empty)))))
      (relRow 19 8 58476154 19487171 97633752018174
        (relRow 19 8 58461513 19501812 179759295973296
          (relRow 19 8 42517464 38974342 68710558158832
          (relRow 19 8 40745903 77948684 12799654614316
          (relRow 19 8 40745903 40745903 82017001026544 .empty .empty)
          (relRow 19 8 40906954 19487171 73778862746628 .empty .empty))
          (relRow 19 8 58461513 1932612 135040744373076
          (relRow 19 8 58461513 1331 114637526302560 .empty .empty)
          (.empty)))
          (relRow 19 8 58461513 60233074 66005851816352
          (relRow 19 8 58461513 39135393 133520765760990
          (relRow 19 8 58461513 23030293 105864754111848 .empty .empty)
          (.empty))
          (relRow 19 8 58462844 0 54709811522016
          (relRow 19 8 58461513 97435855 6152674183950 .empty .empty)
          (.empty))))
        (relRow 19 8 62004635 19487171 124470037509798
          (relRow 19 8 60233074 161051 93350416621806
          (relRow 19 8 58622564 38974342 86390844650676
          (relRow 19 8 58622564 1771561 78377298205272 .empty .empty)
          (.empty))
          (relRow 19 8 60233074 58461513 53332146889652
          (relRow 19 8 60233074 21258732 158000048672880 .empty .empty)
          (.empty)))
          (relRow 19 8 77948684 19648222 247479697588392
          (relRow 19 8 77948684 3543122 98215779770592
          (relRow 19 8 77948684 14641 153218439109776 .empty .empty)
          (.empty))
          (relRow 19 8 77948684 77948684 31791313425772
          (relRow 19 8 77948684 40745903 198548834070312 .empty .empty)
          (.empty))))))
    (relRow 19 9 14641 448204933 90640337810016
      (relRow 19 8 155897368 0 386975712210096
        (relRow 19 8 97596906 0 127179166165470
          (relRow 19 8 97435855 161051 201366578985444
          (relRow 19 8 79720245 1771561 133904656682832
          (relRow 19 8 78109735 19487171 154474840177008 .empty .empty)
          (relRow 19 8 79720245 38974342 149663712138156 .empty .empty))
          (relRow 19 8 97435855 58461513 121445641170384
          (relRow 19 8 97435855 21258732 351264411280464 .empty .empty)
          (.empty)))
          (relRow 19 8 116923026 38974342 316871132924808
          (relRow 19 8 116923026 1771561 278119821301704
          (relRow 19 8 99207416 19487171 254828479418820 .empty .empty)
          (.empty))
          (relRow 19 8 136410197 19487171 509016795536010
          (relRow 19 8 118694587 0 202367582499534 .empty .empty)
          (.empty))))
        (relRow 19 9 1331 1771561 229760489560344
          (relRow 19 9 11 214358881 478754999719120
          (relRow 19 9 1 0 579057912231108
          (relRow 19 9 0 1929229929 1571349780 .empty .empty)
          (.empty))
          (relRow 19 9 121 428717762 200900061353248
          (relRow 19 9 121 19487171 260653093633096 .empty .empty)
          (.empty)))
          (relRow 19 9 14641 161051 234089077039728
          (relRow 19 9 1331 643076643 58509337897224
          (relRow 19 9 1331 233846052 211193260714320 .empty .empty)
          (.empty))
          (relRow 19 9 14641 216130442 190264069967136
          (relRow 19 9 14641 38974342 54233569829136 .empty .empty)
          (.empty)))))
      (relRow 19 9 1771561 58461513 7531092444640
        (relRow 19 9 161051 662563814 27962475232896
          (relRow 19 9 161051 214519932 201760997484480
          (relRow 19 9 161051 14641 261303723555900
          (relRow 19 9 14641 857435524 13502803870404 .empty .empty)
          (relRow 19 9 161051 21258732 101043259850592 .empty .empty))
          (relRow 19 9 161051 430489323 84130569060600
          (relRow 19 9 161051 253333223 45958053620144 .empty .empty)
          (.empty)))
          (relRow 19 9 1771561 1331 316467099343728
          (relRow 19 9 322102 214358881 565070179201760
          (relRow 19 9 161051 1071794405 2689903065564 .empty .empty)
          (.empty))
          (relRow 19 9 1771561 19648222 113773231869632
          (relRow 19 9 1771561 3543122 50368431037104 .empty .empty)
          (.empty))))
        (relRow 19 9 1771561 876922695 7315395127344
          (relRow 19 9 1771561 428878813 95162352939792
          (relRow 19 9 1771561 235617613 90307244638680
          (relRow 19 9 1771561 214373522 238740555303540 .empty .empty)
          (.empty))
          (relRow 19 9 1771561 644848204 27582573472776
          (relRow 19 9 1771561 467692104 22192031674368 .empty .empty)
          (.empty)))
          (relRow 19 9 1932612 428717762 256255344111064
          (relRow 19 9 1786202 214358881 588764905322094
          (relRow 19 9 1771561 1286153286 505933361388 .empty .empty)
          (.empty))
          (relRow 19 9 3543122 643076643 79680228677496
          (relRow 19 9 3543122 233846052 300737705538624 .empty .empty)
          (.empty))))))

private def chunk49 : Table :=
  relRow 19 9 214358892 0 1270041564832384
    (relRow 19 9 38974342 1071794405 5057429005620
      (relRow 19 9 19487171 1091281576 1959129277560
        (relRow 19 9 19487171 272820394 8832077322720
          (relRow 19 9 19487171 214360212 324641667838176
          (relRow 19 9 19487171 19501812 153097168819800
          (relRow 19 9 19487171 1932612 130197620750400 .empty .empty)
          (relRow 19 9 19487171 40745903 25729023660000 .empty .empty))
          (relRow 19 9 19487171 234007103 118420106404800
          (relRow 19 9 19487171 217902003 51759180930600 .empty .empty)
          (.empty)))
          (relRow 19 9 19487171 643237694 36255729392352
          (relRow 19 9 19487171 449976494 51086269524096
          (relRow 19 9 19487171 428732403 128848165879300 .empty .empty)
          (.empty))
          (relRow 19 9 19487171 859207085 8462088510120
          (relRow 19 9 19487171 682050985 9173890832400 .empty .empty)
          (.empty))))
        (relRow 19 9 21258732 448204933 152822573908096
          (relRow 19 9 19648222 233846052 332199540005792
          (relRow 19 9 19488502 214358881 685842407305472
          (relRow 19 9 19487171 1500512167 104931246420 .empty .empty)
          (relRow 19 9 19501812 428717762 293394377748200 .empty .empty))
          (relRow 19 9 21258732 216130442 327022152139872
          (relRow 19 9 19648222 643076643 87984185126096 .empty .empty)
          (.empty)))
          (relRow 19 9 38974342 253333223 98106679867376
          (relRow 19 9 38974342 214519932 408326343670176
          (relRow 19 9 21258732 857435524 21562258665294 .empty .empty)
          (.empty))
          (relRow 19 9 38974342 662563814 55748555333712
          (relRow 19 9 38974342 430489323 170544430243752 .empty .empty)
          (.empty)))))
      (relRow 19 9 214358881 255104784 54501062919744
        (relRow 19 9 214358881 23030293 52943589106200
          (relRow 19 9 214358881 322102 134698252744192
          (relRow 19 9 58461513 643076643 157902532463688
          (relRow 19 9 40745903 428717762 460936274194408 .empty .empty)
          (relRow 19 9 214358881 11 830822779501184 .empty .empty))
          (relRow 19 9 214358881 19488502 330319248157728
          (relRow 19 9 214358881 1786202 279966758665380 .empty .empty)
          (.empty)))
          (relRow 19 9 214358881 214359002 663481133384272
          (relRow 19 9 214358881 77948684 2390392869760
          (relRow 19 9 214358881 39135393 60758141120064 .empty .empty)
          (.empty))
          (relRow 19 9 214358881 233860693 267040809431440
          (relRow 19 9 214358881 216291493 227228554852656 .empty .empty)
          (.empty))))
        (relRow 19 9 214358881 664335375 37179977042088
          (relRow 19 9 214358881 448365984 115620155465472
          (relRow 19 9 214358881 432260884 50797049791752
          (relRow 19 9 214358881 428719093 276614227341168 .empty .empty)
          (.empty))
          (relRow 19 9 214358881 643091284 80847543054240
          (relRow 19 9 214358881 487179275 10174723257600 .empty .empty)
          (.empty)))
          (relRow 19 9 214358881 1073565966 3957703138116
          (relRow 19 9 214358881 896409866 5577352990560
          (relRow 19 9 214358881 857596575 18946643990544 .empty .empty)
          (.empty))
          (relRow 19 9 214358881 1714871048 37712394720
          (relRow 19 9 214358881 1305640457 857607791040 .empty .empty)
          (.empty))))))
    (relRow 19 9 233846052 214373522 783760025247800
      (relRow 19 9 216130442 21258732 326123055018336
        (relRow 19 9 214519932 161051 615544680080768
          (relRow 19 9 214373522 1771561 578610949659828
          (relRow 19 9 214360212 19487171 633727647088840
          (relRow 19 9 214359002 214358881 1095205337897510 .empty .empty)
          (relRow 19 9 214360212 428717762 479561302546152 .empty .empty))
          (relRow 19 9 214373522 643076643 146238749589192
          (relRow 19 9 214373522 233846052 548458160304040 .empty .empty)
          (.empty)))
          (relRow 19 9 214519932 448204933 252526359594168
          (relRow 19 9 214519932 216130442 521604187881900
          (relRow 19 9 214519932 38974342 160236155073368 .empty .empty)
          (.empty))
          (relRow 19 9 216130442 14641 728935147419030
          (relRow 19 9 214519932 857435524 35740892663226 .empty .empty)
          (.empty))))
        (relRow 19 9 216291493 214358881 1363083248733518
          (relRow 19 9 216130442 430489323 255516777174180
          (relRow 19 9 216130442 253333223 151340597830920
          (relRow 19 9 216130442 214519932 590997125948752 .empty .empty)
          (.empty))
          (relRow 19 9 216130442 1071794405 7774234827102
          (relRow 19 9 216130442 662563814 85678327072296 .empty .empty)
          (.empty)))
          (relRow 19 9 233846052 3543122 189068044096368
          (relRow 19 9 233846052 1331 977366001272256
          (relRow 19 9 217902003 428717762 637946478330492 .empty .empty)
          (.empty))
          (relRow 19 9 233846052 58461513 33378485589056
          (relRow 19 9 233846052 19648222 418450536519360 .empty .empty)
          (.empty)))))
      (relRow 19 9 253333223 857435524 62805295871810
        (relRow 19 9 233860693 214358881 1548691772783836
          (relRow 19 9 233846052 644848204 99578886992940
          (relRow 19 9 233846052 428878813 329368785872512
          (relRow 19 9 233846052 235617613 351460487460312 .empty .empty)
          (relRow 19 9 233846052 467692104 87385289562512 .empty .empty))
          (relRow 19 9 233846052 1286153286 1749528147276
          (relRow 19 9 233846052 876922695 26756448561504 .empty .empty)
          (.empty)))
          (relRow 19 9 235617613 643076643 224772288505008
          (relRow 19 9 235617613 233846052 878012211187168
          (relRow 19 9 234007103 428717762 698483054360928 .empty .empty)
          (.empty))
          (relRow 19 9 253333223 448204933 465752165698264
          (relRow 19 9 253333223 216130442 976163476473756 .empty .empty)
          (.empty))))
        (relRow 19 9 428717762 214360212 1525895160095520
          (relRow 19 9 428717762 1932612 732453355351200
          (relRow 19 9 428717762 121 1826093760588356
          (relRow 19 9 272820394 428717762 1204939788312360 .empty .empty)
          (.empty))
          (relRow 19 9 428717762 40745903 190510667495856
          (relRow 19 9 428717762 19501812 833352755897960 .empty .empty)
          (.empty)))
          (relRow 19 9 428717762 272820394 64957255324960
          (relRow 19 9 428717762 234007103 712879629524928
          (relRow 19 9 428717762 217902003 322218509903928 .empty .empty)
          (.empty))
          (relRow 19 9 428717762 449976494 331152716025888
          (relRow 19 9 428717762 428732403 663555888285700 .empty .empty)
          (.empty))))))

private def chunk50 : Table :=
  relRow 19 9 662563814 857435524 241924105374738
    (relRow 19 9 449976494 428717762 1638189882104588
      (relRow 19 9 430489323 38974342 442940601204904
        (relRow 19 9 428732403 19487171 1462789064313656
          (relRow 19 9 428717762 1500512167 629597001852
          (relRow 19 9 428717762 859207085 50925570971076
          (relRow 19 9 428717762 682050985 61037547040656 .empty .empty)
          (relRow 19 9 428717762 1091281576 12233386633752 .empty .empty))
          (relRow 19 9 428719093 214358881 2400405802689248
          (relRow 19 9 428717883 0 2684743608054310 .empty .empty)
          (.empty)))
          (relRow 19 9 428878813 233846052 1347944169432352
          (relRow 19 9 428878813 1771561 1389683956540380
          (relRow 19 9 428732403 428717762 1092600090129248 .empty .empty)
          (.empty))
          (relRow 19 9 430489323 161051 1566588069430640
          (relRow 19 9 428878813 643076643 349060438903184 .empty .empty)
          (.empty))))
        (relRow 19 9 448204933 214519932 1735136302098560
          (relRow 19 9 432260884 214358881 3124177671354620
          (relRow 19 9 430489323 448204933 672197432045024
          (relRow 19 9 430489323 216130442 1369684392478992 .empty .empty)
          (relRow 19 9 430489323 857435524 91406919208122 .empty .empty))
          (relRow 19 9 448204933 21258732 1024488663162384
          (relRow 19 9 448204933 14641 2054332197466340 .empty .empty)
          (.empty)))
          (relRow 19 9 448204933 662563814 263656344764512
          (relRow 19 9 448204933 430489323 775285476712992
          (relRow 19 9 448204933 253333223 488085049873360 .empty .empty)
          (.empty))
          (relRow 19 9 448365984 214358881 3405645990283264
          (relRow 19 9 448204933 1071794405 22916642668884 .empty .empty)
          (.empty)))))
      (relRow 19 9 643076643 1286153286 8304475307364
        (relRow 19 9 643076643 214373522 3233833178637840
          (relRow 19 9 643076643 3543122 867747402292356
          (relRow 19 9 467692104 643076643 591375399961704
          (relRow 19 9 467692104 233846052 2371160552700336 .empty .empty)
          (relRow 19 9 643076643 1331 3736805210851104 .empty .empty))
          (relRow 19 9 643076643 58461513 180882007280992
          (relRow 19 9 643076643 19648222 1893179483198336 .empty .empty)
          (.empty)))
          (relRow 19 9 643076643 467692104 446035979313552
          (relRow 19 9 643076643 428878813 1457606612884560
          (relRow 19 9 643076643 235617613 1717362828661848 .empty .empty)
          (.empty))
          (relRow 19 9 643076643 876922695 131008449989448
          (relRow 19 9 643076643 644848204 469023182714268 .empty .empty)
          (.empty))))
        (relRow 19 9 644848204 233846052 3250397710955976
          (relRow 19 9 643237694 19487171 3276489834254992
          (relRow 19 9 643091284 214358881 5105108668973268
          (relRow 19 9 643077974 0 5516442023728284 .empty .empty)
          (.empty))
          (relRow 19 9 644848204 1771561 3292343395187262
          (relRow 19 9 643237694 428717762 2422073972950444 .empty .empty)
          (.empty)))
          (relRow 19 9 662563814 38974342 1242582818165752
          (relRow 19 9 662563814 161051 4111782874015472
          (relRow 19 9 644848204 643076643 821226859072164 .empty .empty)
          (.empty))
          (relRow 19 9 662563814 448204933 1837615241613112
          (relRow 19 9 662563814 216130442 3692982231993348 .empty .empty)
          (.empty))))))
    (relRow 19 9 1091281576 19487171 17117532047935840
      (relRow 19 9 859207085 428717762 5356883980353600
        (relRow 19 9 857435524 430489323 3052350697972296
          (relRow 19 9 857435524 21258732 4068333713103312
          (relRow 19 9 682050985 428717762 4003506140661844
          (relRow 19 9 664335375 214358881 7476272253277490 .empty .empty)
          (relRow 19 9 857435524 14641 7245339521155380 .empty .empty))
          (relRow 19 9 857435524 253333223 2038352153595120
          (relRow 19 9 857435524 214519932 6483885956552416 .empty .empty)
          (.empty)))
          (relRow 19 9 857450165 0 11106766258907306
          (relRow 19 9 857435524 1071794405 91438054556724
          (relRow 19 9 857435524 662563814 1076817475750416 .empty .empty)
          (.empty))
          (relRow 19 9 859207085 19487171 7312306835660728
          (relRow 19 9 857596575 214358881 10679690637560312 .empty .empty)
          (.empty))))
        (relRow 19 9 1071794405 38974342 4442988469440376
          (relRow 19 9 876922695 643076643 2017330897113144
          (relRow 19 9 876922695 233846052 8154504012880816
          (relRow 19 9 876922695 1771561 8133938568433872 .empty .empty)
          (.empty))
          (relRow 19 9 1071794405 161051 13558507731370208
          (relRow 19 9 896409866 214358881 17223949373067552 .empty .empty)
          (.empty)))
          (relRow 19 9 1071794405 857435524 848053667998074
          (relRow 19 9 1071794405 448204933 6539378735689496
          (relRow 19 9 1071794405 216130442 12711951871527276 .empty .empty)
          (.empty))
          (relRow 19 9 1073565966 214358881 22448772312008474
          (relRow 19 9 1071955456 0 22144982108110748 .empty .empty)
          (.empty)))))
      (relRow 20 6 0 1 10062
        (relRow 19 9 1500512167 19487171 50302396094748976
          (relRow 19 9 1286153286 643076643 6416666431920792
          (relRow 19 9 1286153286 1771561 25262689806867228
          (relRow 19 9 1091281576 428717762 12443436457642880 .empty .empty)
          (relRow 19 9 1286153286 233846052 26087439754211280 .empty .empty))
          (relRow 19 9 1305640457 214358881 49724855673740696
          (relRow 19 9 1287924847 0 44563128241083792 .empty .empty)
          (.empty)))
          (relRow 19 9 1714871048 214358881 137839671505482128
          (relRow 19 9 1519999338 0 94678200778206600
          (relRow 19 9 1500512167 428717762 36701184619970988 .empty .empty)
          (.empty))
          (relRow 20 5 0 73205 1
          (relRow 19 9 1929229929 0 249239091530882976 .empty .empty)
          (.empty))))
        (relRow 20 6 0 322223 3457820
          (relRow 20 6 0 43923 1577840
          (relRow 20 6 0 14762 376800
          (relRow 20 6 0 2662 210591 .empty .empty)
          (.empty))
          (relRow 20 6 0 177023 8560032
          (relRow 20 6 0 161062 281820 .empty .empty)
          (.empty)))
          (relRow 20 6 0 658845 87570294
          (relRow 20 6 0 484484 23009709
          (relRow 20 6 0 351384 37858520 .empty .empty)
          (.empty))
          (relRow 20 6 1 0 64
          (relRow 20 6 0 966306 34602705 .empty .empty)
          (.empty))))))

private def chunk51 : Table :=
  relRow 20 6 966306 0 70
    (relRow 20 6 162382 322102 35561
      (relRow 20 6 15972 161051 2026
        (relRow 20 6 14641 121 6712
          (relRow 20 6 1331 175692 113396
          (relRow 20 6 121 322102 33770
          (relRow 20 6 121 14641 3364 .empty .empty)
          (relRow 20 6 1331 1331 5031 .empty .empty))
          (relRow 20 6 2662 0 64
          (relRow 20 6 1331 483153 350404 .empty .empty)
          (.empty)))
          (relRow 20 6 14641 336743 1754920
          (relRow 20 6 14641 162382 169446
          (relRow 20 6 14641 29282 95040 .empty .empty)
          (.empty))
          (relRow 20 6 14762 0 64
          (relRow 20 6 14641 644204 2407940 .empty .empty)
          (.empty))))
        (relRow 20 6 161051 323433 2811858
          (relRow 20 6 161051 15972 300084
          (relRow 20 6 29282 322102 33888
          (relRow 20 6 29282 14641 3368 .empty .empty)
          (relRow 20 6 161051 11 8685 .empty .empty))
          (relRow 20 6 161051 190333 3141160
          (relRow 20 6 161051 161172 238384 .empty .empty)
          (.empty)))
          (relRow 20 6 161062 0 65
          (relRow 20 6 161051 805255 12597900
          (relRow 20 6 161051 497794 17381960 .empty .empty)
          (.empty))
          (relRow 20 6 162382 14641 3484
          (relRow 20 6 161172 161051 2090 .empty .empty)
          (.empty)))))
      (relRow 20 6 336743 14641 3608
        (relRow 20 6 322102 29282 106704
          (relRow 20 6 177023 0 65
          (relRow 20 6 175692 175692 120096
          (relRow 20 6 175692 1331 5214 .empty .empty)
          (relRow 20 6 175692 483153 379330 .empty .empty))
          (relRow 20 6 322102 121 7192
          (relRow 20 6 190333 161051 2092 .empty .empty)
          (.empty)))
          (relRow 20 6 322102 644204 2931830
          (relRow 20 6 322102 336743 2046904
          (relRow 20 6 322102 162382 188850 .empty .empty)
          (.empty))
          (relRow 20 6 323433 161051 2156
          (relRow 20 6 322223 0 66 .empty .empty)
          (.empty))))
        (relRow 20 6 484484 0 67
          (relRow 20 6 483153 1331 5580
          (relRow 20 6 351384 0 66
          (relRow 20 6 336743 322102 37472 .empty .empty)
          (.empty))
          (relRow 20 6 483153 483153 437512
          (relRow 20 6 483153 175692 133520 .empty .empty)
          (.empty)))
          (relRow 20 6 644204 322102 41300
          (relRow 20 6 644204 14641 3856
          (relRow 20 6 497794 161051 2224 .empty .empty)
          (.empty))
          (relRow 20 6 805255 161051 2360
          (relRow 20 6 658845 0 68 .empty .empty)
          (.empty))))))
    (relRow 20 7 14641 1786202 79973681526
      (relRow 20 7 0 7100885 553690189725
        (relRow 20 7 0 1933943 750293006336
          (relRow 20 7 0 336743 350539962000
          (relRow 20 7 0 15972 164031716328
          (relRow 20 7 0 1 29081886925 .empty .empty)
          (relRow 20 7 0 161172 151744989090 .empty .empty))
          (relRow 20 7 0 1800843 386947180656
          (relRow 20 7 0 1771572 155687922696 .empty .empty)
          (.empty)))
          (relRow 20 7 0 3718814 1620938191260
          (relRow 20 7 0 3543243 388998706745
          (relRow 20 7 0 2254714 494843778384 .empty .empty)
          (.empty))
          (relRow 20 7 0 5636785 1013093126272
          (relRow 20 7 0 5316014 578010073200 .empty .empty)
          (.empty))))
        (relRow 20 7 121 3543122 26653252004
          (relRow 20 7 1 0 1760424549
          (relRow 20 7 0 12400927 27910424325
          (relRow 20 7 0 9018856 365005531734 .empty .empty)
          (.empty))
          (relRow 20 7 121 161051 9593106486
          (relRow 20 7 11 1771561 9501808518 .empty .empty)
          (.empty)))
          (relRow 20 7 1331 5314683 50247431853
          (relRow 20 7 1331 1932612 59060419910
          (relRow 20 7 1331 14641 12722018739 .empty .empty)
          (.empty))
          (relRow 20 7 14641 322102 34671347452
          (relRow 20 7 14641 1331 16738731212 .empty .empty)
          (.empty)))))
      (relRow 20 7 322102 1932612 63824643014
        (relRow 20 7 161051 2093663 225380911232
          (relRow 20 7 161051 121 21482679265
          (relRow 20 7 14641 7086244 69025485525
          (relRow 20 7 14641 3704173 178342184566 .empty .empty)
          (relRow 20 7 29282 1771561 9566660680 .empty .empty))
          (relRow 20 7 161051 1772892 108544065680
          (relRow 20 7 161051 175692 97482578190 .empty .empty)
          (.empty)))
          (relRow 20 7 161051 8857805 73576641864
          (relRow 20 7 161051 5475734 352054492684
          (relRow 20 7 161051 3557763 251855308437 .empty .empty)
          (.empty))
          (relRow 20 7 175692 3543122 27700372557
          (relRow 20 7 162382 1771561 9754598546 .empty .empty)
          (.empty))))
        (relRow 20 7 1771561 1771682 164133880925
          (relRow 20 7 1771561 29282 80819059563
          (relRow 20 7 1771561 11 30661856640
          (relRow 20 7 322102 5314683 54834143093 .empty .empty)
          (.empty))
          (relRow 20 7 1771561 483153 115981415936
          (relRow 20 7 1771561 162382 156169901928 .empty .empty)
          (.empty)))
          (relRow 20 7 1771561 3865224 830046979972
          (relRow 20 7 1771561 3544453 408721503036
          (relRow 20 7 1771561 1947253 762789061488 .empty .empty)
          (.empty))
          (relRow 20 7 1771561 7247295 588042334992
          (relRow 20 7 1771561 5329324 604261403280 .empty .empty)
          (.empty))))))

private def chunk52 : Table :=
  relRow 20 8 0 162382 172566058666080
    (relRow 20 7 3704173 14641 19652573175
      (relRow 20 7 1947253 1771561 11727186794
        (relRow 20 7 1786202 5314683 64480986660
          (relRow 20 7 1772892 3543122 32861261554
          (relRow 20 7 1771682 1771561 11404775601
          (relRow 20 7 1771572 0 2075825104 .empty .empty)
          (relRow 20 7 1772892 161051 11704234416 .empty .empty))
          (relRow 20 7 1786202 1932612 74460631456
          (relRow 20 7 1786202 14641 15683690409 .empty .empty)
          (.empty)))
          (relRow 20 7 1932612 1786202 104313398409
          (relRow 20 7 1932612 322102 45714601740
          (relRow 20 7 1932612 1331 21142304152 .empty .empty)
          (.empty))
          (relRow 20 7 1932612 7086244 95878558851
          (relRow 20 7 1932612 3704173 240809250966 .empty .empty)
          (.empty))))
        (relRow 20 7 3543122 5475734 598111689852
          (relRow 20 7 3543122 1772892 165358631304
          (relRow 20 7 3543122 121 31267240315
          (relRow 20 7 2093663 3543122 35005347494 .empty .empty)
          (relRow 20 7 3543122 175692 151592218686 .empty .empty))
          (relRow 20 7 3543122 3557763 404879691783
          (relRow 20 7 3543122 2093663 367515767920 .empty .empty)
          (.empty)))
          (relRow 20 7 3544453 1771561 13634365052
          (relRow 20 7 3543243 0 2438448735
          (relRow 20 7 3543122 8857805 130989687966 .empty .empty)
          (.empty))
          (relRow 20 7 3557763 3543122 40456900909
          (relRow 20 7 3557763 161051 14256261066 .empty .empty)
          (.empty)))))
      (relRow 20 7 7086244 14641 28057448571
        (relRow 20 7 5314683 3704173 379284330742
          (relRow 20 7 5314683 1331 30494827952
          (relRow 20 7 3704173 5314683 84546539045
          (relRow 20 7 3704173 1932612 95703424410 .empty .empty)
          (relRow 20 7 3865224 1771561 14288887468 .empty .empty))
          (relRow 20 7 5314683 1786202 157015287351
          (relRow 20 7 5314683 322102 69755141548 .empty .empty)
          (.empty)))
          (relRow 20 7 5329324 1771561 16269901672
          (relRow 20 7 5316014 0 2854480450
          (relRow 20 7 5314683 7086244 156767524353 .empty .empty)
          (.empty))
          (relRow 20 7 5475734 3543122 50638551594
          (relRow 20 7 5475734 161051 17632384524 .empty .empty)
          (.empty))))
        (relRow 20 7 8857805 3543122 72334535134
          (relRow 20 7 7100885 0 3335165822
          (relRow 20 7 7086244 5314683 128453380101
          (relRow 20 7 7086244 1932612 141445114030 .empty .empty)
          (.empty))
          (relRow 20 7 8857805 161051 24751643976
          (relRow 20 7 7247295 1771561 19663081166 .empty .empty)
          (.empty)))
          (relRow 20 7 12400927 0 5181223070
          (relRow 20 7 10629366 1771561 26759539216
          (relRow 20 7 9018856 0 3937194490 .empty .empty)
          (.empty))
          (relRow 20 8 0 29282 86339666990400
          (relRow 20 8 0 1 118018213002112 .empty .empty)
          (.empty))))))
    (relRow 20 8 14641 40745903 105049489592552
      (relRow 20 8 0 58462844 107170272643820
        (relRow 20 8 0 21260063 312077145043360
          (relRow 20 8 0 7086244 12641461694816
          (relRow 20 8 0 2093663 117218491738056
          (relRow 20 8 0 1771682 178442077808256 .empty .empty)
          (relRow 20 8 0 3557763 121895251474112 .empty .empty))
          (relRow 20 8 0 19662863 298679095354944
          (relRow 20 8 0 19487182 227506256850544 .empty .empty)
          (.empty)))
          (relRow 20 8 0 39296444 118095471365796
          (relRow 20 8 0 38974463 200335442626776
          (relRow 20 8 0 23191344 189439650669120 .empty .empty)
          (.empty))
          (relRow 20 8 0 44289025 46700015315776
          (relRow 20 8 0 40760544 245941190349744 .empty .empty)
          (.empty))))
        (relRow 20 8 0 155897368 120790030266
          (relRow 20 8 0 81491806 22201040658736
          (relRow 20 8 0 77963325 40115938619960
          (relRow 20 8 0 60394125 120344716208760 .empty .empty)
          (.empty))
          (relRow 20 8 0 118694587 3023664165864
          (relRow 20 8 0 97596906 11765060632500 .empty .empty)
          (.empty)))
          (relRow 20 8 1331 21258732 103553034459476
          (relRow 20 8 121 38974342 62915690946028
          (relRow 20 8 11 19487171 62710240917070 .empty .empty)
          (.empty))
          (relRow 20 8 14641 19648222 115696525624416
          (relRow 20 8 1331 58461513 40313252704164 .empty .empty)
          (.empty)))))
      (relRow 20 8 1771561 79720245 34978782861704
        (relRow 20 8 322102 38974342 67974995851170
          (relRow 20 8 161051 39135393 123352667313012
          (relRow 20 8 161051 19501812 143827961631624
          (relRow 20 8 14641 77948684 18655081043376 .empty .empty)
          (relRow 20 8 161051 23030293 98832498481608 .empty .empty))
          (relRow 20 8 161051 97435855 6872327442430
          (relRow 20 8 161051 60233074 68812380491728 .empty .empty)
          (.empty)))
          (relRow 20 8 1771561 38988983 166425647940136
          (relRow 20 8 1771561 21419783 256261307487696
          (relRow 20 8 1771561 19488502 192476162731720 .empty .empty)
          (.empty))
          (relRow 20 8 1771561 58622564 89092107553608
          (relRow 20 8 1771561 42517464 107100216229976 .empty .empty)
          (.empty))))
        (relRow 20 8 19487171 11 161777255407502
          (relRow 20 8 1932612 58461513 48439956512872
          (relRow 20 8 1786202 38974342 72153982147768
          (relRow 20 8 1771561 116923026 2283473631034 .empty .empty)
          (.empty))
          (relRow 20 8 3543122 77948684 25206793489496
          (relRow 20 8 3543122 40745903 140713641959032 .empty .empty)
          (.empty)))
          (relRow 20 8 19487171 3704173 176182538562504
          (relRow 20 8 19487171 1772892 247807544712780
          (relRow 20 8 19487171 175692 237784490608536 .empty .empty)
          (.empty))
          (relRow 20 8 19487171 19809273 214149916118196
          (relRow 20 8 19487171 19487292 317181945511416 .empty .empty)
          (.empty))))))

private def chunk53 : Table :=
  relRow 20 8 60233074 21258732 435075487039064
    (relRow 20 8 38974342 5314683 84270613784800
      (relRow 20 8 19648222 19648222 190522102572732
        (relRow 20 8 19487171 99207416 19330850024512
          (relRow 20 8 19487171 58476154 157353156901104
          (relRow 20 8 19487171 38975673 285514715245800
          (relRow 20 8 19487171 24801854 99727047662528 .empty .empty)
          (relRow 20 8 19487171 40906954 367940344120104 .empty .empty))
          (relRow 20 8 19487171 78109735 61423472876334
          (relRow 20 8 19487171 62004635 97872696916472 .empty .empty)
          (.empty)))
          (relRow 20 8 19488502 38974342 97134996270147
          (relRow 20 8 19487292 19487171 93924399108410
          (relRow 20 8 19487171 136410197 954363659130 .empty .empty)
          (.empty))
          (relRow 20 8 19501812 58461513 65015057373308
          (relRow 20 8 19501812 21258732 164168137835008 .empty .empty)
          (.empty))))
        (relRow 20 8 21258732 97435855 13398246150340
          (relRow 20 8 21258732 23030293 183959673827392
          (relRow 20 8 19648222 77948684 32196471308910
          (relRow 20 8 19648222 40745903 177792446667684 .empty .empty)
          (relRow 20 8 21258732 19501812 254554697730440 .empty .empty))
          (relRow 20 8 21258732 60233074 131625351419536
          (relRow 20 8 21258732 39135393 227304291379032 .empty .empty)
          (.empty)))
          (relRow 20 8 38974342 121 214729947680424
          (relRow 20 8 23030293 58461513 83906380703960
          (relRow 20 8 21419783 38974342 113161898213455 .empty .empty)
          (.empty))
          (relRow 20 8 38974342 1786202 330441149853776
          (relRow 20 8 38974342 322102 158608749423492 .empty .empty)
          (.empty)))))
      (relRow 20 8 40745903 40745903 314991604262504
        (relRow 20 8 38974342 116923026 6260305420404
          (relRow 20 8 38974342 42517464 272280204717416
          (relRow 20 8 38974342 21419783 613028739514776
          (relRow 20 8 38974342 19488502 425591426625220 .empty .empty)
          (relRow 20 8 38974342 38988983 390020648719064 .empty .empty))
          (relRow 20 8 38974342 79720245 92780514579748
          (relRow 20 8 38974342 58622564 222201029043912 .empty .empty)
          (.empty)))
          (relRow 20 8 39135393 21258732 261567322973216
          (relRow 20 8 38988983 38974342 148824967936350
          (relRow 20 8 38975673 19487171 139272523465708 .empty .empty)
          (.empty))
          (relRow 20 8 40745903 19648222 327998190340332
          (relRow 20 8 39135393 58461513 105298184273466 .empty .empty)
          (.empty))))
        (relRow 20 8 58461513 23030293 421515733937136
          (relRow 20 8 58461513 1331 275015102310340
          (relRow 20 8 42517464 38974342 184870801156078
          (relRow 20 8 40745903 77948684 58219420314164 .empty .empty)
          (.empty))
          (relRow 20 8 58461513 19501812 548989085008824
          (relRow 20 8 58461513 1932612 426470499447288 .empty .empty)
          (.empty)))
          (relRow 20 8 58461513 97435855 32908462710490
          (relRow 20 8 58461513 60233074 312940977055504
          (relRow 20 8 58461513 39135393 514898439326406 .empty .empty)
          (.empty))
          (relRow 20 8 58622564 38974342 228848444906403
          (relRow 20 8 58476154 19487171 205143490934458 .empty .empty)
          (.empty))))))
    (relRow 20 9 0 214358892 4660862777254144
      (relRow 20 8 116923026 1771561 513709756489844
        (relRow 20 8 78109735 19487171 303147184453096
          (relRow 20 8 77948684 19648222 687397843287840
          (relRow 20 8 77948684 14641 339526002736000
          (relRow 20 8 60233074 58461513 178107963734980 .empty .empty)
          (relRow 20 8 77948684 3543122 277805127815360 .empty .empty))
          (relRow 20 8 77948684 77948684 130361223323040
          (relRow 20 8 77948684 40745903 685036801586376 .empty .empty)
          (.empty)))
          (relRow 20 8 97435855 21258732 879261081001616
          (relRow 20 8 97435855 161051 409279575893184
          (relRow 20 8 79720245 38974342 366209534510248 .empty .empty)
          (.empty))
          (relRow 20 8 99207416 19487171 464845013283540
          (relRow 20 8 97435855 58461513 368314796992224 .empty .empty)
          (.empty))))
        (relRow 20 9 0 1772892 2327964235393248
          (relRow 20 8 155897368 0 498800419539680
          (relRow 20 8 136410197 19487171 854376274790638
          (relRow 20 8 116923026 38974342 708848480903922 .empty .empty)
          (.empty))
          (relRow 20 9 0 175692 2215660279422240
          (relRow 20 9 0 1 5211521210079972 .empty .empty)
          (.empty)))
          (relRow 20 9 0 21419783 1005887976512064
          (relRow 20 9 0 19487292 2684525661124328
          (relRow 20 9 0 5314683 151105293111312 .empty .empty)
          (.empty))
          (relRow 20 9 0 60233074 74051324653920
          (relRow 20 9 0 38988983 577362186785280 .empty .empty)
          (.empty)))))
      (relRow 20 9 0 662724865 299981515181760
        (relRow 20 9 0 428717883 2069781562857008
          (relRow 20 9 0 237389174 427383684883440
          (relRow 20 9 0 216145083 1947508774411680
          (relRow 20 9 0 214680983 941742242682112 .empty .empty)
          (relRow 20 9 0 233847383 2246762148120000 .empty .empty))
          (relRow 20 9 0 292307565 20054547515200
          (relRow 20 9 0 253494274 481430568410240 .empty .empty)
          (.empty)))
          (relRow 20 9 0 469463665 223249696991040
          (relRow 20 9 0 448219574 977938830240120
          (relRow 20 9 0 430650374 849237889914432 .empty .empty)
          (.empty))
          (relRow 20 9 0 646619765 133544770210080
          (relRow 20 9 0 643077974 627670254724512 .empty .empty)
          (.empty))))
        (relRow 20 9 0 1287924847 5475503222280
          (relRow 20 9 0 878694256 76050339444360
          (relRow 20 9 0 857450165 148361562406260
          (relRow 20 9 0 701538156 28522504922400 .empty .empty)
          (.empty))
          (relRow 20 9 0 1110768747 9495611545680
          (relRow 20 9 0 1071955456 29706256252800 .empty .empty)
          (.empty)))
          (relRow 20 9 11 214358881 5024883536038144
          (relRow 20 9 0 1929229929 37712394720
          (relRow 20 9 0 1519999338 1067470283880 .empty .empty)
          (.empty))
          (relRow 20 9 1331 233846052 3070112811278864
          (relRow 20 9 121 428717762 2454929187874346 .empty .empty)
          (.empty))))))

private def chunk54 : Table :=
  relRow 20 9 214358881 487179275 244247787757520
    (relRow 20 9 19487171 859207085 170608152303912
      (relRow 20 9 1771561 644848204 533537216770656
        (relRow 20 9 161051 662563814 508586013856048
          (relRow 20 9 161051 214519932 3177820925889184
          (relRow 20 9 14641 448204933 1495264854893756
          (relRow 20 9 14641 216130442 2907233010397104 .empty .empty)
          (relRow 20 9 14641 857435524 203760695451570 .empty .empty))
          (relRow 20 9 161051 430489323 1474880880890304
          (relRow 20 9 161051 253333223 954808298110848 .empty .empty)
          (.empty)))
          (relRow 20 9 1771561 235617613 2011546135584264
          (relRow 20 9 1771561 214373522 3828693683945280
          (relRow 20 9 161051 1071794405 43912000246680 .empty .empty)
          (.empty))
          (relRow 20 9 1771561 467692104 497066966067224
          (relRow 20 9 1771561 428878813 1711288517290976 .empty .empty)
          (.empty))))
        (relRow 20 9 19487171 234007103 2629422468804992
          (relRow 20 9 3543122 643076643 1028220633103284
          (relRow 20 9 1771561 1286153286 8740017809118
          (relRow 20 9 1771561 876922695 142007684843088 .empty .empty)
          (relRow 20 9 1932612 428717762 2944517277281492 .empty .empty))
          (relRow 20 9 19487171 217902003 1201114952930520
          (relRow 20 9 19487171 214360212 5168375259332976 .empty .empty)
          (.empty)))
          (relRow 20 9 19487171 449976494 1190459232072816
          (relRow 20 9 19487171 428732403 2298565678327380
          (relRow 20 9 19487171 272820394 238631751938880 .empty .empty)
          (.empty))
          (relRow 20 9 19487171 682050985 207523400613200
          (relRow 20 9 19487171 643237694 701138146360800 .empty .empty)
          (.empty)))))
      (relRow 20 9 214358881 1786202 5118586953276420
        (relRow 20 9 38974342 430489323 2630441047878480
          (relRow 20 9 19648222 643076643 1123352826653096
          (relRow 20 9 19487171 1500512167 1851605568540
          (relRow 20 9 19487171 1091281576 38696842595520 .empty .empty)
          (relRow 20 9 19501812 428717762 3329847165680116 .empty .empty))
          (relRow 20 9 21258732 857435524 301560798145152
          (relRow 20 9 21258732 448204933 2287907319755640 .empty .empty)
          (.empty)))
          (relRow 20 9 58461513 643076643 1850656782289216
          (relRow 20 9 38974342 1071794405 74579202393704
          (relRow 20 9 38974342 662563814 899853998171872 .empty .empty)
          (.empty))
          (relRow 20 9 214358881 322102 2481300988367360
          (relRow 20 9 214358881 11 10199094878600704 .empty .empty)
          (.empty))))
        (relRow 20 9 214358881 216291493 4642235064449472
          (relRow 20 9 214358881 39135393 1497048619038848
          (relRow 20 9 214358881 23030293 1374682151931120
          (relRow 20 9 214358881 19488502 5798588983904304 .empty .empty)
          (.empty))
          (relRow 20 9 214358881 214359002 9549266770220128
          (relRow 20 9 214358881 77948684 68085145509120 .empty .empty)
          (.empty)))
          (relRow 20 9 214358881 428719093 4441240382486376
          (relRow 20 9 214358881 255104784 1369884310226640
          (relRow 20 9 214358881 233860693 5197213730702360 .empty .empty)
          (.empty))
          (relRow 20 9 214358881 448365984 2414483182107680
          (relRow 20 9 214358881 432260884 1104259067633736 .empty .empty)
          (.empty))))))
    (relRow 20 9 233846052 644848204 1537627286883660
      (relRow 20 9 214519932 448204933 3474133355556208
        (relRow 20 9 214358881 1714871048 642356679510
          (relRow 20 9 214358881 896409866 116710694259480
          (relRow 20 9 214358881 664335375 800492858695560
          (relRow 20 9 214358881 643091284 1410694224344520 .empty .empty)
          (relRow 20 9 214358881 857596575 351182570524272 .empty .empty))
          (relRow 20 9 214358881 1305640457 16036698932100
          (relRow 20 9 214358881 1073565966 75516773315400 .empty .empty)
          (.empty)))
          (relRow 20 9 214373522 233846052 6680824041503976
          (relRow 20 9 214360212 428717762 5096122085828684
          (relRow 20 9 214359002 214358881 10055190872926124 .empty .empty)
          (.empty))
          (relRow 20 9 214519932 216130442 6583734265346040
          (relRow 20 9 214373522 643076643 1737887390846316 .empty .empty)
          (.empty))))
        (relRow 20 9 216130442 1071794405 108003351623526
          (relRow 20 9 216130442 253333223 2472218837070960
          (relRow 20 9 216130442 214519932 7613199324706192
          (relRow 20 9 214519932 857435524 464390923626432 .empty .empty)
          (.empty))
          (relRow 20 9 216130442 662563814 1288160427190580
          (relRow 20 9 216130442 430489323 3659121427388382 .empty .empty)
          (.empty)))
          (relRow 20 9 233846052 235617613 5903009531786064
          (relRow 20 9 233846052 214373522 10125136147740000
          (relRow 20 9 217902003 428717762 6380069843627240 .empty .empty)
          (.empty))
          (relRow 20 9 233846052 467692104 1513834879422624
          (relRow 20 9 233846052 428878813 4737505612417904 .empty .empty)
          (.empty)))))
      (relRow 20 9 428717762 234007103 10995930857416576
        (relRow 20 9 428717762 121 18965353535695280
          (relRow 20 9 235617613 643076643 2504369039822496
          (relRow 20 9 233846052 1286153286 25028189107632
          (relRow 20 9 233846052 876922695 419363450771024 .empty .empty)
          (relRow 20 9 234007103 428717762 6940050512179540 .empty .empty))
          (relRow 20 9 253333223 857435524 758631473460924
          (relRow 20 9 253333223 448204933 5854337391972776 .empty .empty)
          (.empty)))
          (relRow 20 9 428717762 40745903 3465007611122400
          (relRow 20 9 428717762 19501812 11604584995247040
          (relRow 20 9 428717762 1932612 10428530081595168 .empty .empty)
          (.empty))
          (relRow 20 9 428717762 217902003 5090850951361056
          (relRow 20 9 428717762 214360212 18388879633124448 .empty .empty)
          (.empty))))
        (relRow 20 9 428717762 859207085 766862517854028
          (relRow 20 9 428717762 449976494 5437706744679672
          (relRow 20 9 428717762 428732403 8865090655236160
          (relRow 20 9 428717762 272820394 1194630970639040 .empty .empty)
          (.empty))
          (relRow 20 9 428717762 682050985 1007289008775040
          (relRow 20 9 428717762 643237694 2926434635802208 .empty .empty)
          (.empty)))
          (relRow 20 9 428719093 214358881 19639099795562968
          (relRow 20 9 428717762 1500512167 8648132789160
          (relRow 20 9 428717762 1091281576 183513666702240 .empty .empty)
          (.empty))
          (relRow 20 9 428878813 233846052 14206378990259536
          (relRow 20 9 428732403 428717762 10315252901727084 .empty .empty)
          (.empty))))))

private def chunk55 : Table :=
  relRow 20 9 1305640457 214358881 278167799105081416
    (relRow 20 9 662563814 216130442 34893930304885968
      (relRow 20 9 643076643 19648222 21984960406872032
        (relRow 20 9 448204933 662563814 3377245834041088
          (relRow 20 9 448204933 214519932 18944363943351328
          (relRow 20 9 430489323 448204933 7980794785059688
          (relRow 20 9 430489323 216130442 14810898411998208 .empty .empty)
          (relRow 20 9 430489323 857435524 1049366768376516 .empty .empty))
          (relRow 20 9 448204933 430489323 9396621976516680
          (relRow 20 9 448204933 253333223 6572972874469248 .empty .empty)
          (.empty)))
          (relRow 20 9 467692104 643076643 5842196054720616
          (relRow 20 9 449976494 428717762 14484045261575532
          (relRow 20 9 448204933 1071794405 276807683940488 .empty .empty)
          (.empty))
          (relRow 20 9 643076643 3543122 10187555677949232
          (relRow 20 9 643076643 1331 33728722731178560 .empty .empty)
          (.empty))))
        (relRow 20 9 643076643 876922695 1654463801055048
          (relRow 20 9 643076643 428878813 16778213799280688
          (relRow 20 9 643076643 214373522 33670337471225640
          (relRow 20 9 643076643 58461513 2596903887286272 .empty .empty)
          (relRow 20 9 643076643 235617613 22084152049008048 .empty .empty))
          (relRow 20 9 643076643 644848204 5783891924221248
          (relRow 20 9 643076643 467692104 6012736868231312 .empty .empty)
          (.empty)))
          (relRow 20 9 643237694 428717762 20594007632229992
          (relRow 20 9 643091284 214358881 37675663181764572
          (relRow 20 9 643076643 1286153286 97781314699800 .empty .empty)
          (.empty))
          (relRow 20 9 644848204 643076643 7795724515355004
          (relRow 20 9 644848204 233846052 30221313814504856 .empty .empty)
          (.empty)))))
      (relRow 20 9 876922695 233846052 67606386737816912
        (relRow 20 9 857435524 253333223 22380796027999392
          (relRow 20 9 857435524 14641 57749655289549600
          (relRow 20 9 662563814 857435524 2485770192135168
          (relRow 20 9 662563814 448204933 19166039268142584 .empty .empty)
          (relRow 20 9 682050985 428717762 31783017100506712 .empty .empty))
          (relRow 20 9 857435524 214519932 59409031000246432
          (relRow 20 9 857435524 21258732 40519149895638528 .empty .empty)
          (.empty)))
          (relRow 20 9 857435524 1071794405 944458054574352
          (relRow 20 9 857435524 662563814 11571440316414176
          (relRow 20 9 857435524 430489323 30914810808535008 .empty .empty)
          (.empty))
          (relRow 20 9 859207085 428717762 41361842635941392
          (relRow 20 9 857596575 214358881 71640376215288440 .empty .empty)
          (.empty))))
        (relRow 20 9 1071794405 857435524 7649660507475540
          (relRow 20 9 1071794405 38974342 38526991730972608
          (relRow 20 9 1071794405 161051 96298728254917696
          (relRow 20 9 876922695 643076643 17384518849722816 .empty .empty)
          (.empty))
          (relRow 20 9 1071794405 448204933 58861681803843016
          (relRow 20 9 1071794405 216130442 103609450045724184 .empty .empty)
          (.empty)))
          (relRow 20 9 1286153286 1771561 160679245724461416
          (relRow 20 9 1091281576 428717762 87586965843561756
          (relRow 20 9 1073565966 214358881 137443935781500180 .empty .empty)
          (.empty))
          (relRow 20 9 1286153286 643076643 49338538797424296
          (relRow 20 9 1286153286 233846052 190288869495269456 .empty .empty)
          (.empty))))))
    (relRow 21 6 14641 162382 11292
      (relRow 21 6 0 484484 3863070
        (relRow 21 6 0 14762 26880
          (relRow 20 9 1929229929 0 996795033448712056
          (relRow 20 9 1500512167 428717762 232521782896990784
          (relRow 20 9 1500512167 19487171 287795439203469376 .empty .empty)
          (relRow 20 9 1714871048 214358881 698434394510538912 .empty .empty))
          (relRow 21 6 0 2662 15093
          (relRow 21 6 0 1 384 .empty .empty)
          (.empty)))
          (relRow 21 6 0 177023 979164
          (relRow 21 6 0 161062 18810
          (relRow 21 6 0 43923 190080 .empty .empty)
          (.empty))
          (relRow 21 6 0 351384 6651000
          (relRow 21 6 0 322223 373464 .empty .empty)
          (.empty))))
        (relRow 21 6 121 322102 2100
          (relRow 21 6 1 0 1
          (relRow 21 6 0 966306 12597900
          (relRow 21 6 0 658845 22197840 .empty .empty)
          (.empty))
          (relRow 21 6 121 14641 128
          (relRow 21 6 11 161051 70 .empty .empty)
          (.empty)))
          (relRow 21 6 1331 483153 35571
          (relRow 21 6 1331 175692 7536
          (relRow 21 6 1331 1331 192 .empty .empty)
          (.empty))
          (relRow 21 6 14641 29282 6736
          (relRow 21 6 14641 121 256 .empty .empty)
          (.empty)))))
      (relRow 21 6 161172 161051 71
        (relRow 21 6 161051 161172 15552
          (relRow 21 6 29282 322102 2102
          (relRow 21 6 14641 644204 379335
          (relRow 21 6 14641 336743 187872 .empty .empty)
          (relRow 21 6 15972 161051 70 .empty .empty))
          (relRow 21 6 161051 15972 20880
          (relRow 21 6 161051 11 325 .empty .empty)
          (.empty)))
          (relRow 21 6 161051 497794 2805564
          (relRow 21 6 161051 323433 295533
          (relRow 21 6 161051 190333 346896 .empty .empty)
          (.empty))
          (relRow 21 6 161062 0 1
          (relRow 21 6 161051 805255 2931831 .empty .empty)
          (.empty))))
        (relRow 21 6 190333 161051 71
          (relRow 21 6 175692 1331 195
          (relRow 21 6 162382 322102 2166
          (relRow 21 6 162382 14641 130 .empty .empty)
          (.empty))
          (relRow 21 6 175692 483153 37482
          (relRow 21 6 175692 175692 7792 .empty .empty)
          (.empty)))
          (relRow 21 6 322102 162382 12048
          (relRow 21 6 322102 29282 7216
          (relRow 21 6 322102 121 264 .empty .empty)
          (.empty))
          (relRow 21 6 322102 644204 437517
          (relRow 21 6 322102 336743 208464 .empty .empty)
          (.empty))))))

private def chunk56 : Table :=
  relRow 21 7 1771561 5329324 598345661472
    (relRow 21 7 0 7100885 811337859855
      (relRow 21 6 966306 0 1
        (relRow 21 6 484484 0 1
          (relRow 21 6 483153 1331 201
          (relRow 21 6 336743 14641 132
          (relRow 21 6 323433 161051 72 .empty .empty)
          (relRow 21 6 336743 322102 2234 .empty .empty))
          (relRow 21 6 483153 483153 41310
          (relRow 21 6 483153 175692 8304 .empty .empty)
          (.empty)))
          (relRow 21 6 644204 322102 2370
          (relRow 21 6 644204 14641 136
          (relRow 21 6 497794 161051 73 .empty .empty)
          (.empty))
          (relRow 21 6 805255 161051 75
          (relRow 21 6 658845 0 1 .empty .empty)
          (.empty))))
        (relRow 21 7 0 1933943 609499712928
          (relRow 21 7 0 336743 298979198736
          (relRow 21 7 0 15972 101104268592
          (relRow 21 7 0 1 12322971843 .empty .empty)
          (relRow 21 7 0 161172 90930890960 .empty .empty))
          (relRow 21 7 0 1800843 320740104141
          (relRow 21 7 0 1771572 87672707748 .empty .empty)
          (.empty)))
          (relRow 21 7 0 3718814 1801526232060
          (relRow 21 7 0 3543243 297400140945
          (relRow 21 7 0 2254714 566743238400 .empty .empty)
          (.empty))
          (relRow 21 7 0 5636785 1534155965340
          (relRow 21 7 0 5316014 609711230448 .empty .empty)
          (.empty)))))
      (relRow 21 7 161051 5475734 350827818328
        (relRow 21 7 14641 1786202 44469821640
          (relRow 21 7 121 3543122 13347012445
          (relRow 21 7 0 12400927 73778495220
          (relRow 21 7 0 9018856 735195618720 .empty .empty)
          (relRow 21 7 11 1771561 3574391079 .empty .empty))
          (relRow 21 7 1331 5314683 34322907133
          (relRow 21 7 1331 1932612 31892260940 .empty .empty)
          (.empty)))
          (relRow 21 7 161051 1772892 60167613976
          (relRow 21 7 14641 7086244 65175167823
          (relRow 21 7 14641 3704173 130538232414 .empty .empty)
          (.empty))
          (relRow 21 7 161051 3557763 187483545207
          (relRow 21 7 161051 2093663 173439604808 .empty .empty)
          (.empty))))
        (relRow 21 7 1771561 162382 89101922768
          (relRow 21 7 322102 5314683 36486256593
          (relRow 21 7 175692 3543122 13688432330
          (relRow 21 7 161051 8857805 96086175081 .empty .empty)
          (.empty))
          (relRow 21 7 1771561 29282 47051281818
          (relRow 21 7 1771561 11 12454960686 .empty .empty)
          (.empty)))
          (relRow 21 7 1771561 1947253 583609469904
          (relRow 21 7 1771561 1771682 88291400140
          (relRow 21 7 1771561 483153 91430781320 .empty .empty)
          (.empty))
          (relRow 21 7 1771561 3865224 849172128372
          (relRow 21 7 1771561 3544453 296807135340 .empty .empty)
          (.empty))))))
    (relRow 21 7 5314683 3704173 243561651414
      (relRow 21 7 3543122 1772892 85039680568
        (relRow 21 7 1932612 1786202 54926075910
          (relRow 21 7 1772892 3543122 15815342000
          (relRow 21 7 1771561 10629366 131024290671
          (relRow 21 7 1771561 7247295 789956377848 .empty .empty)
          (relRow 21 7 1771682 1771561 4134687319 .empty .empty))
          (relRow 21 7 1786202 5314683 42079639812
          (relRow 21 7 1786202 1932612 38454288002 .empty .empty)
          (.empty)))
          (relRow 21 7 2093663 3543122 16508055474
          (relRow 21 7 1932612 7086244 85306117648
          (relRow 21 7 1932612 3704173 166444876042 .empty .empty)
          (.empty))
          (relRow 21 7 3543122 175692 82083089748
          (relRow 21 7 3543122 121 12192542865 .empty .empty)
          (.empty))))
        (relRow 21 7 3557763 3543122 18712358306
          (relRow 21 7 3543122 5475734 548762453928
          (relRow 21 7 3543122 3557763 278460642921
          (relRow 21 7 3543122 2093663 261243989728 .empty .empty)
          (.empty))
          (relRow 21 7 3544453 1771561 4768940799
          (relRow 21 7 3543122 8857805 157000336383 .empty .empty)
          (.empty)))
          (relRow 21 7 5314683 1331 11422869948
          (relRow 21 7 3704173 5314683 52443800753
          (relRow 21 7 3704173 1932612 47026253772 .empty .empty)
          (.empty))
          (relRow 21 7 5314683 1786202 76970740476
          (relRow 21 7 5314683 322102 35321838200 .empty .empty)
          (.empty)))))
      (relRow 21 8 0 19662863 1132054478001072
        (relRow 21 7 7247295 1771561 6378863687
          (relRow 21 7 7086244 14641 10061694309
          (relRow 21 7 5329324 1771561 5491265421
          (relRow 21 7 5314683 7086244 129345325254 .empty .empty)
          (relRow 21 7 5475734 3543122 22409287778 .empty .empty))
          (relRow 21 7 7086244 5314683 74511266361
          (relRow 21 7 7086244 1932612 65040574748 .empty .empty)
          (.empty)))
          (relRow 21 7 10629366 1771561 8205879519
          (relRow 21 7 8857805 3543122 30125487470
          (relRow 21 7 8857805 161051 8339840670 .empty .empty)
          (.empty))
          (relRow 21 8 0 19487182 600748941826992
          (relRow 21 7 12400927 0 1208530278 .empty .empty)
          (.empty))))
        (relRow 21 8 0 44289025 313927480122480
          (relRow 21 8 0 38974463 694676091187584
          (relRow 21 8 0 23191344 985202648982720
          (relRow 21 8 0 21260063 1150525042473600 .empty .empty)
          (.empty))
          (relRow 21 8 0 40760544 1198622234361696
          (relRow 21 8 0 39296444 584207918057232 .empty .empty)
          (.empty)))
          (relRow 21 8 0 77963325 231973481074608
          (relRow 21 8 0 60394125 752561700702504
          (relRow 21 8 0 58462844 487080978766620 .empty .empty)
          (.empty))
          (relRow 21 8 0 97596906 82040455203624
          (relRow 21 8 0 81491806 167830262639880 .empty .empty)
          (.empty))))))

private def chunk57 : Table :=
  relRow 21 8 58622564 38974342 428944863472782
    (relRow 21 8 19487171 136410197 6288215844729
      (relRow 21 8 1771561 116923026 13593619120615
        (relRow 21 8 161051 60233074 282374787515856
          (relRow 21 8 14641 40745903 329146089536928
          (relRow 21 8 121 38974342 142540913143914
          (relRow 21 8 0 155897368 954363659130 .empty .empty)
          (relRow 21 8 1331 58461513 118420666830790 .empty .empty))
          (relRow 21 8 161051 39135393 401011107647112
          (relRow 21 8 14641 77948684 71303048111198 .empty .empty)
          (.empty)))
          (relRow 21 8 1771561 42517464 468426237124272
          (relRow 21 8 1771561 38988983 544904656541112
          (relRow 21 8 161051 97435855 33512601283203 .empty .empty)
          (.empty))
          (relRow 21 8 1771561 79720245 183863966057198
          (relRow 21 8 1771561 58622564 374838921676548 .empty .empty)
          (.empty))))
        (relRow 21 8 19487171 38975673 911655406682700
          (relRow 21 8 19487171 19809273 730562004322344
          (relRow 21 8 3543122 77948684 90930137860490
          (relRow 21 8 1932612 58461513 136163546120206 .empty .empty)
          (relRow 21 8 19487171 19487292 778432030253580 .empty .empty))
          (relRow 21 8 19487171 24801854 452684805217968
          (relRow 21 8 19487171 21273373 1496973389661024 .empty .empty)
          (.empty)))
          (relRow 21 8 19487171 62004635 536544000682760
          (relRow 21 8 19487171 58476154 650658888285496
          (relRow 21 8 19487171 40906954 1602635600467152 .empty .empty)
          (.empty))
          (relRow 21 8 19487171 99207416 119942012412162
          (relRow 21 8 19487171 78109735 319344133160367 .empty .empty)
          (.empty)))))
      (relRow 21 8 38974342 58622564 834216275712264
        (relRow 21 8 21258732 97435855 60051797901641
          (relRow 21 8 19648222 77948684 113937962595165
          (relRow 21 8 19501812 58461513 178153578723022
          (relRow 21 8 19488502 38974342 206472302762972 .empty .empty)
          (relRow 21 8 19648222 40745903 515587890920916 .empty .empty))
          (relRow 21 8 21258732 60233074 493211017325504
          (relRow 21 8 21258732 39135393 676112542019844 .empty .empty)
          (.empty)))
          (relRow 21 8 38974342 21419783 1871936303553096
          (relRow 21 8 38974342 19488502 972483984814220
          (relRow 21 8 23030293 58461513 217850777932814 .empty .empty)
          (.empty))
          (relRow 21 8 38974342 42517464 1056198315800904
          (relRow 21 8 38974342 38988983 1146840429979896 .empty .empty)
          (.empty))))
        (relRow 21 8 40745903 77948684 190176067436290
          (relRow 21 8 38988983 38974342 297202899902262
          (relRow 21 8 38974342 116923026 33251392671205
          (relRow 21 8 38974342 79720245 432380930012486 .empty .empty)
          (.empty))
          (relRow 21 8 40745903 40745903 842516077666824
          (relRow 21 8 39135393 58461513 269030685230182 .empty .empty)
          (.empty)))
          (relRow 21 8 58461513 39135393 1387160187232788
          (relRow 21 8 58461513 23030293 1160047273126200
          (relRow 21 8 58461513 19501812 1166282987618232 .empty .empty)
          (.empty))
          (relRow 21 8 58461513 97435855 133398335275191
          (relRow 21 8 58461513 60233074 1057805999968224 .empty .empty)
          (.empty))))))
    (relRow 21 9 0 701538156 659294588983920
      (relRow 21 9 0 216145083 31140833057097780
        (relRow 21 8 97435855 58461513 802071785903710
          (relRow 21 8 77948684 77948684 388290596859642
          (relRow 21 8 77948684 19648222 1348581392642412
          (relRow 21 8 60233074 58461513 422462772056278 .empty .empty)
          (relRow 21 8 77948684 40745903 1672027052888160 .empty .empty))
          (relRow 21 8 97435855 21258732 1573388310162760
          (relRow 21 8 79720245 38974342 641104877922898 .empty .empty)
          (.empty)))
          (relRow 21 8 155897368 0 477848922308288
          (relRow 21 8 136410197 19487171 1050393033614076
          (relRow 21 8 116923026 38974342 1146228437763882 .empty .empty)
          (.empty))
          (relRow 21 9 0 214680983 15192584691924096
          (relRow 21 9 0 214358892 50398163166905856 .empty .empty)
          (.empty))))
        (relRow 21 9 0 430650374 15675624139883616
          (relRow 21 9 0 253494274 10575126749092224
          (relRow 21 9 0 237389174 9811550464544952
          (relRow 21 9 0 233847383 34556016370243440 .empty .empty)
          (.empty))
          (relRow 21 9 0 428717883 26733771085340550
          (relRow 21 9 0 292307565 545348649386880 .empty .empty)
          (.empty)))
          (relRow 21 9 0 643077974 9259256986717032
          (relRow 21 9 0 469463665 5242003672573944
          (relRow 21 9 0 448219574 17270669361825900 .empty .empty)
          (.empty))
          (relRow 21 9 0 662724865 5851103530253472
          (relRow 21 9 0 646619765 2704870717945704 .empty .empty)
          (.empty)))))
      (relRow 21 9 161051 662563814 6497563091345736
        (relRow 21 9 0 1929229929 642356679510
          (relRow 21 9 0 1110768747 194104379450520
          (relRow 21 9 0 878694256 1567732217832648
          (relRow 21 9 0 857450165 2429497701602370 .empty .empty)
          (relRow 21 9 0 1071955456 526830571510992 .empty .empty))
          (relRow 21 9 0 1519999338 19739910069180
          (relRow 21 9 0 1287924847 101736826742754 .empty .empty)
          (.empty)))
          (relRow 21 9 14641 448204933 16545965702228960
          (relRow 21 9 1331 643076643 7831776042063936
          (relRow 21 9 121 428717762 20377602765205156 .empty .empty)
          (.empty))
          (relRow 21 9 161051 430489323 16965577828962852
          (relRow 21 9 14641 857435524 2262796444543140 .empty .empty)
          (.empty))))
        (relRow 21 9 1771561 1286153286 117432800802702
          (relRow 21 9 1771561 467692104 7461439812429312
          (relRow 21 9 1771561 428878813 20123846446251408
          (relRow 21 9 161051 1071794405 542734317209196 .empty .empty)
          (.empty))
          (relRow 21 9 1771561 876922695 2025441148603788
          (relRow 21 9 1771561 644848204 7102123365440754 .empty .empty)
          (.empty)))
          (relRow 21 9 19487171 449976494 18388647735436224
          (relRow 21 9 19487171 428732403 27095882794072040
          (relRow 21 9 3543122 643076643 9528419870678004 .empty .empty)
          (.empty))
          (relRow 21 9 19487171 682050985 3402347038401312
          (relRow 21 9 19487171 643237694 9391380673510128 .empty .empty)
          (.empty))))))

private def chunk58 : Table :=
  relRow 21 9 448204933 430489323 83491688864931948
    (relRow 21 9 216130442 430489323 36727173867463488
      (relRow 21 9 214358881 448365984 34613416694826960
        (relRow 21 9 214358881 214359002 89579195903028692
          (relRow 21 9 21258732 857435524 3167849400920388
          (relRow 21 9 19487171 1500512167 25994509349760
          (relRow 21 9 19487171 1091281576 586663840553616 .empty .empty)
          (relRow 21 9 19648222 643076643 10343100850763432 .empty .empty))
          (relRow 21 9 38974342 1071794405 864376550616096
          (relRow 21 9 38974342 662563814 10612205301928176 .empty .empty)
          (.empty)))
          (relRow 21 9 214358881 255104784 22877122836576528
          (relRow 21 9 214358881 233860693 65571054643290280
          (relRow 21 9 214358881 216291493 59901744212452848 .empty .empty)
          (.empty))
          (relRow 21 9 214358881 432260884 16186310704891998
          (relRow 21 9 214358881 428719093 49165947590723328 .empty .empty)
          (.empty))))
        (relRow 21 9 214358881 1305640457 236593709083368
          (relRow 21 9 214358881 857596575 4824114268927896
          (relRow 21 9 214358881 643091284 17661697882111560
          (relRow 21 9 214358881 487179275 4269000744800064 .empty .empty)
          (relRow 21 9 214358881 664335375 12497787316227492 .empty .empty))
          (relRow 21 9 214358881 1073565966 1102637633357106
          (relRow 21 9 214358881 896409866 1868216950975824 .empty .empty)
          (.empty)))
          (relRow 21 9 214373522 643076643 15269224929012602
          (relRow 21 9 214360212 428717762 38234634414654546
          (relRow 21 9 214358881 1714871048 8768922819426 .empty .empty)
          (.empty))
          (relRow 21 9 214519932 857435524 4633794852371976
          (relRow 21 9 214519932 448204933 33868578729179016 .empty .empty)
          (.empty)))))
      (relRow 21 9 428717762 272820394 16035703762181376
        (relRow 21 9 233846052 1286153286 295201152364608
          (relRow 21 9 233846052 467692104 19095772301241264
          (relRow 21 9 216130442 1071794405 1193285826292464
          (relRow 21 9 216130442 662563814 14419868615590752 .empty .empty)
          (relRow 21 9 233846052 428878813 48075629123132184 .empty .empty))
          (relRow 21 9 233846052 876922695 5160300939070104
          (relRow 21 9 233846052 644848204 17602855133785632 .empty .empty)
          (.empty)))
          (relRow 21 9 428717762 214360212 152598356280832752
          (relRow 21 9 253333223 857435524 7145695350731844
          (relRow 21 9 235617613 643076643 20771287135830762 .empty .empty)
          (.empty))
          (relRow 21 9 428717762 234007103 118082232595534752
          (relRow 21 9 428717762 217902003 55284741688911840 .empty .empty)
          (.empty))))
        (relRow 21 9 428717762 1091281576 2264882853980232
          (relRow 21 9 428717762 643237694 31970380150315152
          (relRow 21 9 428717762 449976494 65916695194086960
          (relRow 21 9 428717762 428732403 86139142228284120 .empty .empty)
          (.empty))
          (relRow 21 9 428717762 859207085 9113664478265964
          (relRow 21 9 428717762 682050985 13051778092781376 .empty .empty)
          (.empty)))
          (relRow 21 9 428878813 643076643 29424374976255368
          (relRow 21 9 428732403 428717762 70589982327833590
          (relRow 21 9 428717762 1500512167 100656362260188 .empty .empty)
          (.empty))
          (relRow 21 9 430489323 857435524 9520817053234698
          (relRow 21 9 430489323 448204933 69545881399385568 .empty .empty)
          (.empty))))))
    (relRow 21 9 1091281576 428717762 464829938704395728
      (relRow 21 9 662563814 448204933 150436785142868808
        (relRow 21 9 643076643 467692104 62823975786532128
          (relRow 21 9 643076643 214373522 250063498877741100
          (relRow 21 9 448204933 1071794405 2759579426108748
          (relRow 21 9 448204933 662563814 33571041928494048 .empty .empty)
          (relRow 21 9 467692104 643076643 43917614077211344 .empty .empty))
          (relRow 21 9 643076643 428878813 145103879899852776
          (relRow 21 9 643076643 235617613 206136472983492744 .empty .empty)
          (.empty)))
          (relRow 21 9 643076643 1286153286 992710056856470
          (relRow 21 9 643076643 876922695 17245444119914340
          (relRow 21 9 643076643 644848204 56064009154990284 .empty .empty)
          (.empty))
          (relRow 21 9 644848204 643076643 57097237808899332
          (relRow 21 9 643237694 428717762 129267325202410842 .empty .empty)
          (.empty))))
        (relRow 21 9 857435524 1071794405 8319822094597824
          (relRow 21 9 857435524 253333223 183478635404293920
          (relRow 21 9 857435524 214519932 397229524766382144
          (relRow 21 9 662563814 857435524 20625153612586284 .empty .empty)
          (.empty))
          (relRow 21 9 857435524 662563814 100225136995551984
          (relRow 21 9 857435524 430489323 239720168067409584 .empty .empty)
          (.empty)))
          (relRow 21 9 1071794405 216130442 624834904797917664
          (relRow 21 9 876922695 643076643 116871676822428888
          (relRow 21 9 859207085 428717762 238760292119066844 .empty .empty)
          (.empty))
          (relRow 21 9 1071794405 857435524 57010241442634740
          (relRow 21 9 1071794405 448204933 410297710372851720 .empty .empty)
          (.empty)))))
      (relRow 22 6 0 322223 23952
        (relRow 22 6 0 1 6
          (relRow 21 9 1714871048 214358881 2650334144792393760
          (relRow 21 9 1286153286 643076643 300467159251623552
          (relRow 21 9 1286153286 233846052 1035407337531026928 .empty .empty)
          (relRow 21 9 1500512167 428717762 1124004315558693270 .empty .empty))
          (relRow 21 10 23579476910 0 929647567106508125520
          (relRow 21 9 1929229929 0 2980843508448577184 .empty .empty)
          (.empty)))
          (relRow 22 6 0 43923 13472
          (relRow 22 6 0 14762 1024
          (relRow 22 6 0 2662 576 .empty .empty)
          (.empty))
          (relRow 22 6 0 177023 66072
          (relRow 22 6 0 161062 675 .empty .empty)
          (.empty))))
        (relRow 22 6 121 322102 71
          (relRow 22 6 0 658845 3564234
          (relRow 22 6 0 484484 402246
          (relRow 22 6 0 351384 722640 .empty .empty)
          (.empty))
          (relRow 22 6 11 161051 1
          (relRow 22 6 0 966306 2931831 .empty .empty)
          (.empty)))
          (relRow 22 6 14641 162382 405
          (relRow 22 6 1331 483153 2166
          (relRow 22 6 1331 175692 270 .empty .empty)
          (.empty))
          (relRow 22 6 14641 644204 37482
          (relRow 22 6 14641 336743 11996 .empty .empty)
          (.empty))))))

private def chunk59 : Table :=
  relRow 22 7 1771561 10629366 157012934283
    (relRow 22 7 0 1771572 33901307160
      (relRow 22 6 322102 29282 264
        (relRow 22 6 161051 805255 437517
          (relRow 22 6 161051 190333 22800
          (relRow 22 6 161051 15972 780
          (relRow 22 6 161051 11 5 .empty .empty)
          (relRow 22 6 161051 161172 548 .empty .empty))
          (relRow 22 6 161051 497794 283428
          (relRow 22 6 161051 323433 18546 .empty .empty)
          (.empty)))
          (relRow 22 6 175692 175692 274
          (relRow 22 6 162382 322102 72
          (relRow 22 6 161172 161051 1 .empty .empty)
          (.empty))
          (relRow 22 6 322102 121 4
          (relRow 22 6 175692 483153 2234 .empty .empty)
          (.empty))))
        (relRow 22 6 483153 175692 282
          (relRow 22 6 323433 161051 1
          (relRow 22 6 322102 336743 12772
          (relRow 22 6 322102 162382 417 .empty .empty)
          (relRow 22 6 322102 644204 41310 .empty .empty))
          (relRow 22 6 483153 1331 3
          (relRow 22 6 336743 322102 73 .empty .empty)
          (.empty)))
          (relRow 22 6 644204 14641 2
          (relRow 22 6 497794 161051 1
          (relRow 22 6 483153 483153 2370 .empty .empty)
          (.empty))
          (relRow 22 6 805255 161051 1
          (relRow 22 6 644204 322102 75 .empty .empty)
          (.empty)))))
      (relRow 22 7 14641 3704173 65990943702
        (relRow 22 7 0 5636785 1550827765028
          (relRow 22 7 0 3543243 155026462365
          (relRow 22 7 0 1933943 337006194480
          (relRow 22 7 0 1800843 180460746738 .empty .empty)
          (relRow 22 7 0 2254714 438309990936 .empty .empty))
          (relRow 22 7 0 5316014 434098763872
          (relRow 22 7 0 3718814 1350191257560 .empty .empty)
          (.empty)))
          (relRow 22 7 0 12400927 131024290671
          (relRow 22 7 0 9018856 982128728010
          (relRow 22 7 0 7100885 793871164941 .empty .empty)
          (.empty))
          (relRow 22 7 1331 5314683 16256471930
          (relRow 22 7 121 3543122 4652895385 .empty .empty)
          (.empty))))
        (relRow 22 7 1771561 1771682 32865998270
          (relRow 22 7 161051 5475734 239506180588
          (relRow 22 7 161051 3557763 96002962110
          (relRow 22 7 14641 7086244 42313003992 .empty .empty)
          (.empty))
          (relRow 22 7 322102 5314683 16952220084
          (relRow 22 7 161051 8857805 85381705048 .empty .empty)
          (.empty)))
          (relRow 22 7 1771561 3865224 594140392812
          (relRow 22 7 1771561 3544453 148301422032
          (relRow 22 7 1771561 1947253 307299084738 .empty .empty)
          (.empty))
          (relRow 22 7 1771561 7247295 719396887064
          (relRow 22 7 1771561 5329324 404703425427 .empty .empty)
          (.empty))))))
    (relRow 22 8 0 58462844 1503758740836650
      (relRow 22 7 5314683 3704173 110044816812
        (relRow 22 7 3543122 3557763 133119995670
          (relRow 22 7 1932612 7086244 52692203423
          (relRow 22 7 1786202 5314683 19188453245
          (relRow 22 7 1772892 3543122 5334189258 .empty .empty)
          (relRow 22 7 1932612 3704173 80210760324 .empty .empty))
          (relRow 22 7 3543122 2093663 129388341536
          (relRow 22 7 3543122 1772892 30499411176 .empty .empty)
          (.empty)))
          (relRow 22 7 3557763 3543122 6106703148
          (relRow 22 7 3543122 8857805 129426776316
          (relRow 22 7 3543122 5475734 348543655408 .empty .empty)
          (.empty))
          (relRow 22 7 5314683 1786202 26550847452
          (relRow 22 7 3704173 5314683 22923618956 .empty .empty)
          (.empty))))
        (relRow 22 7 10629366 1771561 1809109278
          (relRow 22 7 7086244 1932612 21284256784
          (relRow 22 7 5475734 3543122 7050432446
          (relRow 22 7 5314683 7086244 74789920557 .empty .empty)
          (.empty))
          (relRow 22 7 8857805 3543122 8990950500
          (relRow 22 7 7086244 5314683 30717000800 .empty .empty)
          (.empty)))
          (relRow 22 8 0 39296444 1933595327263680
          (relRow 22 8 0 38974463 1633677509117064
          (relRow 22 7 12400927 0 203040262 .empty .empty)
          (.empty))
          (relRow 22 8 0 44289025 1389537279466512
          (relRow 22 8 0 40760544 3903367060890960 .empty .empty)
          (.empty)))))
      (relRow 22 8 1771561 116923026 60568247368181
        (relRow 22 8 1331 58461513 242069985571484
          (relRow 22 8 0 97596906 419881937009976
          (relRow 22 8 0 77963325 935871080730288
          (relRow 22 8 0 60394125 3199437806367816 .empty .empty)
          (relRow 22 8 0 81491806 904271932797156 .empty .empty))
          (relRow 22 8 0 155897368 6288215844729
          (relRow 22 8 0 118694587 147129250653392 .empty .empty)
          (.empty)))
          (relRow 22 8 161051 97435855 116957702232225
          (relRow 22 8 161051 60233074 801403563209888
          (relRow 22 8 14641 77948684 190521795822487 .empty .empty)
          (.empty))
          (relRow 22 8 1771561 79720245 678747271140084
          (relRow 22 8 1771561 58622564 1087848531819882 .empty .empty)
          (.empty))))
        (relRow 22 8 19487171 78109735 1176841501357614
          (relRow 22 8 19487171 40906954 4772726586587592
          (relRow 22 8 19487171 38975673 2005142898770025
          (relRow 22 8 3543122 77948684 231179856783089 .empty .empty)
          (.empty))
          (relRow 22 8 19487171 62004635 2044154506417252
          (relRow 22 8 19487171 58476154 1860064456102432 .empty .empty)
          (.empty)))
          (relRow 22 8 19501812 58461513 343570079438527
          (relRow 22 8 19487171 136410197 33325171166425
          (relRow 22 8 19487171 99207416 553219721434488 .empty .empty)
          (.empty))
          (relRow 22 8 21258732 60233074 1295216866910732
          (relRow 22 8 19648222 77948684 285009354613231 .empty .empty)
          (.empty))))))

private def chunk60 : Table :=
  relRow 22 9 214358881 643091284 162972347852113750
    (relRow 22 9 0 857450165 28975680104827260
      (relRow 22 8 77948684 77948684 833848502858725
        (relRow 22 8 40745903 77948684 443357588179881
          (relRow 22 8 38974342 79720245 1443414025690100
          (relRow 22 8 38974342 42517464 2851380240612612
          (relRow 22 8 38974342 38988983 2357517335189304 .empty .empty)
          (relRow 22 8 38974342 58622564 2198694285685698 .empty .empty))
          (relRow 22 8 39135393 58461513 489025282145136
          (relRow 22 8 38974342 116923026 134176833323073 .empty .empty)
          (.empty)))
          (relRow 22 8 58461513 97435855 394139774737929
          (relRow 22 8 58461513 60233074 2541566940945236
          (relRow 22 8 58461513 39135393 2650107555566019 .empty .empty)
          (.empty))
          (relRow 22 8 77948684 40745903 2930162150374680
          (relRow 22 8 60233074 58461513 720271570510845 .empty .empty)
          (.empty))))
        (relRow 22 9 0 448219574 202492648742579160
          (relRow 22 8 155897368 0 345289861449456
          (relRow 22 8 116923026 38974342 1362023218966569
          (relRow 22 8 97435855 58461513 1267723641734319 .empty .empty)
          (relRow 22 8 136410197 19487171 961598848309632 .empty .empty))
          (relRow 22 9 0 430650374 188135594867058480
          (relRow 22 9 0 428717883 232222415259464784 .empty .empty)
          (.empty)))
          (relRow 22 9 0 646619765 37492680801214260
          (relRow 22 9 0 643077974 96156603843106944
          (relRow 22 9 0 469463665 82038737744736912 .empty .empty)
          (.empty))
          (relRow 22 9 0 701538156 11073694821602688
          (relRow 22 9 0 662724865 79386430407230160 .empty .empty)
          (.empty)))))
      (relRow 22 9 1771561 1286153286 1267803603321264
        (relRow 22 9 1331 643076643 55052839324617678
          (relRow 22 9 0 1287924847 1454936035765212
          (relRow 22 9 0 1071955456 6995051537764680
          (relRow 22 9 0 878694256 23576380731002088 .empty .empty)
          (relRow 22 9 0 1110768747 3041544632083056 .empty .empty))
          (relRow 22 9 0 1929229929 8768922819426
          (relRow 22 9 0 1519999338 288582727782888 .empty .empty)
          (.empty)))
          (relRow 22 9 161051 1071794405 5220134150333088
          (relRow 22 9 161051 662563814 59975705680783072
          (relRow 22 9 14641 857435524 18882786106661414 .empty .empty)
          (.empty))
          (relRow 22 9 1771561 876922695 21785355427289748
          (relRow 22 9 1771561 644848204 67637961432938748 .empty .empty)
          (.empty))))
        (relRow 22 9 21258732 857435524 25124043538819210
          (relRow 22 9 19487171 859207085 27516605612564916
          (relRow 22 9 19487171 682050985 40991503955657136
          (relRow 22 9 19487171 643237694 90375926450484344 .empty .empty)
          (.empty))
          (relRow 22 9 19487171 1500512167 302836061637648
          (relRow 22 9 19487171 1091281576 7032440824021776 .empty .empty)
          (.empty)))
          (relRow 22 9 214358881 432260884 166050471209359536
          (relRow 22 9 214358881 428719093 382700838859947612
          (relRow 22 9 38974342 1071794405 7895158078140336 .empty .empty)
          (.empty))
          (relRow 22 9 214358881 487179275 54541175844786384
          (relRow 22 9 214358881 448365984 350906427992876880 .empty .empty)
          (.empty))))))
    (relRow 22 9 448204933 1071794405 22356539692228864
      (relRow 22 9 233846052 1286153286 2891708333171266
        (relRow 22 9 214373522 643076643 98726476861233695
          (relRow 22 9 214358881 1073565966 12775562412346980
          (relRow 22 9 214358881 857596575 50737533040877664
          (relRow 22 9 214358881 664335375 145134573009132984 .empty .empty)
          (relRow 22 9 214358881 896409866 23540210233561464 .empty .empty))
          (relRow 22 9 214358881 1714871048 101610725919318
          (relRow 22 9 214358881 1305640457 2879182955996028 .empty .empty)
          (.empty)))
          (relRow 22 9 216130442 1071794405 10512605510042646
          (relRow 22 9 216130442 662563814 120137351835492800
          (relRow 22 9 214519932 857435524 35486779280183614 .empty .empty)
          (.empty))
          (relRow 22 9 233846052 876922695 49675794667933964
          (relRow 22 9 233846052 644848204 149783293680183498 .empty .empty)
          (.empty))))
        (relRow 22 9 428717762 859207085 85675350857033232
          (relRow 22 9 428717762 449976494 587220451214555160
          (relRow 22 9 428717762 428732403 606297964266574310
          (relRow 22 9 253333223 857435524 51743427887752534 .empty .empty)
          (.empty))
          (relRow 22 9 428717762 682050985 131710468695445264
          (relRow 22 9 428717762 643237694 265030591505743672 .empty .empty)
          (.empty)))
          (relRow 22 9 428878813 643076643 175753511496137956
          (relRow 22 9 428717762 1500512167 1012921397818968
          (relRow 22 9 428717762 1091281576 23147873780675640 .empty .empty)
          (.empty))
          (relRow 22 9 448204933 662563814 253835532420003752
          (relRow 22 9 430489323 857435524 67224850824584008 .empty .empty)
          (.empty)))))
      (relRow 22 9 1071794405 857435524 338215118069101774
        (relRow 22 9 662563814 857435524 134418385550994610
          (relRow 22 9 643076643 876922695 145601505206802660
          (relRow 22 9 643076643 467692104 495240243100153248
          (relRow 22 9 643076643 428878813 927384362215705704 .empty .empty)
          (relRow 22 9 643076643 644848204 419672187872610024 .empty .empty))
          (relRow 22 9 644848204 643076643 315582094808215491
          (relRow 22 9 643076643 1286153286 8626146582379548 .empty .empty)
          (.empty)))
          (relRow 22 9 857435524 1071794405 60814970448114528
          (relRow 22 9 857435524 662563814 677452740095369888
          (relRow 22 9 857435524 430489323 1391006681131050780 .empty .empty)
          (.empty))
          (relRow 22 9 1071794405 448204933 2155302660572567104
          (relRow 22 9 876922695 643076643 597028645600205544 .empty .empty)
          (.empty))))
        (relRow 23 6 0 177023 2400
          (relRow 22 9 1714871048 214358881 7570277202977242172
          (relRow 22 9 1500512167 428717762 4096184094018138774
          (relRow 22 9 1286153286 643076643 1404524369598973140 .empty .empty)
          (.empty))
          (relRow 23 6 0 161062 10
          (relRow 22 10 21221529219 2357947691 2930223362388961369608 .empty .empty)
          (.empty)))
          (relRow 23 6 0 484484 25044
          (relRow 23 6 0 351384 46792
          (relRow 23 6 0 322223 832 .empty .empty)
          (.empty))
          (relRow 23 6 0 966306 437517
          (relRow 23 6 0 658845 358392 .empty .empty)
          (.empty))))))

private def chunk61 : Table :=
  relRow 23 8 0 118694587 674356216170850
    (relRow 23 7 14641 7086244 19239559178
      (relRow 23 6 322102 644204 2370
        (relRow 23 6 161051 497794 17240
          (relRow 23 6 161051 161172 8
          (relRow 23 6 14641 336743 416
          (relRow 23 6 1331 483153 72 .empty .empty)
          (relRow 23 6 14641 644204 2234 .empty .empty))
          (relRow 23 6 161051 323433 633
          (relRow 23 6 161051 190333 812 .empty .empty)
          (.empty)))
          (relRow 23 6 175692 483153 73
          (relRow 23 6 162382 322102 1
          (relRow 23 6 161051 805255 41310 .empty .empty)
          (.empty))
          (relRow 23 6 322102 336743 428
          (relRow 23 6 322102 162382 6 .empty .empty)
          (.empty))))
        (relRow 23 7 0 5316014 213327309752
          (relRow 23 6 644204 322102 1
          (relRow 23 6 483153 175692 4
          (relRow 23 6 336743 322102 1 .empty .empty)
          (relRow 23 6 483153 483153 75 .empty .empty))
          (relRow 23 7 0 3718814 697277840064
          (relRow 23 7 0 3543243 56130475195 .empty .empty)
          (.empty)))
          (relRow 23 7 0 9018856 890160297160
          (relRow 23 7 0 7100885 531642437403
          (relRow 23 7 0 5636785 1073152753988 .empty .empty)
          (.empty))
          (relRow 23 7 1331 5314683 5422546488
          (relRow 23 7 0 12400927 157012934283 .empty .empty)
          (.empty)))))
      (relRow 23 7 3704173 5314683 7148993364
        (relRow 23 7 1771561 10629366 129429708147
          (relRow 23 7 1771561 3865224 289810584824
          (relRow 23 7 161051 8857805 52709794409
          (relRow 23 7 161051 5475734 114129457428 .empty .empty)
          (relRow 23 7 1771561 3544453 51836192160 .empty .empty))
          (relRow 23 7 1771561 7247295 453931626488
          (relRow 23 7 1771561 5329324 190685757651 .empty .empty)
          (.empty)))
          (relRow 23 7 3543122 3557763 44872200726
          (relRow 23 7 1932612 7086244 22976949956
          (relRow 23 7 1786202 5314683 6200004570 .empty .empty)
          (.empty))
          (relRow 23 7 3543122 8857805 74808386577
          (relRow 23 7 3543122 5475734 155906878516 .empty .empty)
          (.empty))))
        (relRow 23 7 12400927 0 24439664
          (relRow 23 7 7086244 5314683 9100076754
          (relRow 23 7 5314683 7086244 30774793418
          (relRow 23 7 5314683 3704173 35411986808 .empty .empty)
          (.empty))
          (relRow 23 7 10629366 1771561 287114224
          (relRow 23 7 8857805 3543122 1935926528 .empty .empty)
          (.empty)))
          (relRow 23 8 0 77963325 2622151639392380
          (relRow 23 8 0 60394125 9352634339857020
          (relRow 23 8 0 58462844 3215492826627445 .empty .empty)
          (.empty))
          (relRow 23 8 0 97596906 1527714608054289
          (relRow 23 8 0 81491806 3401649048697420 .empty .empty)
          (.empty))))))
    (relRow 23 9 0 662724865 771561103616977856
      (relRow 23 8 38974342 58622564 4121168293512045
        (relRow 23 8 19487171 62004635 5443364802199104
          (relRow 23 8 1771561 79720245 1762487224116960
          (relRow 23 8 14641 77948684 360358830386935
          (relRow 23 8 0 155897368 33325171166425 .empty .empty)
          (relRow 23 8 161051 97435855 289725122173342 .empty .empty))
          (relRow 23 8 19487171 58476154 3732231751707284
          (relRow 23 8 1771561 116923026 194995209027154 .empty .empty)
          (.empty)))
          (relRow 23 8 19487171 136410197 134307857613744
          (relRow 23 8 19487171 99207416 1832552232403024
          (relRow 23 8 19487171 78109735 3054516220690332 .empty .empty)
          (.empty))
          (relRow 23 8 21258732 97435855 449100815050738
          (relRow 23 8 19648222 77948684 509650333885909 .empty .empty)
          (.empty))))
        (relRow 23 8 77948684 77948684 1303870306807927
          (relRow 23 8 40745903 77948684 745827723849665
          (relRow 23 8 38974342 116923026 395370970641192
          (relRow 23 8 38974342 79720245 3434631554719176 .empty .empty)
          (.empty))
          (relRow 23 8 58461513 97435855 841778783564878
          (relRow 23 8 58461513 60233074 4396408283347574 .empty .empty)
          (.empty)))
          (relRow 23 8 136410197 19487171 664647404434488
          (relRow 23 8 116923026 38974342 1208164479747828
          (relRow 23 8 97435855 58461513 1477324256653451 .empty .empty)
          (.empty))
          (relRow 23 9 0 646619765 368964355508175780
          (relRow 23 9 0 643077974 713017874807653680 .empty .empty)
          (.empty)))))
      (relRow 23 9 19487171 859207085 227254833981691008
        (relRow 23 9 0 1519999338 3484855079271324
          (relRow 23 9 0 1071955456 71618069642210016
          (relRow 23 9 0 857450165 257386278385420820
          (relRow 23 9 0 701538156 136524183756100656 .empty .empty)
          (relRow 23 9 0 878694256 265523850516132060 .empty .empty))
          (relRow 23 9 0 1287924847 16578973222310772
          (relRow 23 9 0 1110768747 37605091881605016 .empty .empty)
          (.empty)))
          (relRow 23 9 161051 1071794405 38864116186359070
          (relRow 23 9 14641 857435524 117239330599225901
          (relRow 23 9 0 1929229929 101610725919318 .empty .empty)
          (.empty))
          (relRow 23 9 1771561 1286153286 10982934055001842
          (relRow 23 9 1771561 876922695 176209465404120724 .empty .empty)
          (.empty))))
        (relRow 23 9 214358881 857596575 407913579707208416
          (relRow 23 9 38974342 1071794405 55847583762346162
          (relRow 23 9 19487171 1500512167 2942014059929098
          (relRow 23 9 19487171 1091281576 66348886328134988 .empty .empty)
          (.empty))
          (relRow 23 9 214358881 664335375 1250398531887768372
          (relRow 23 9 214358881 643091284 1101434107313579435 .empty .empty)
          (.empty)))
          (relRow 23 9 214358881 1305640457 29078419697671564
          (relRow 23 9 214358881 1073565966 117633049324171146
          (relRow 23 9 214358881 896409866 231966329964110348 .empty .empty)
          (.empty))
          (relRow 23 9 214519932 857435524 204685989739195246
          (relRow 23 9 214358881 1714871048 1019209613663697 .empty .empty)
          (.empty))))))

private def chunk62 : Table :=
  relRow 24 8 0 77963325 5173667073255024
    (relRow 24 6 14641 644204 73
      (relRow 23 9 662563814 857435524 669405209595523452
        (relRow 23 9 428717762 1500512167 8743102651470230
          (relRow 23 9 428717762 682050985 1010616704684183880
          (relRow 23 9 233846052 1286153286 23120712682721216
          (relRow 23 9 233846052 876922695 366591260564810848 .empty .empty)
          (relRow 23 9 428717762 643237694 1637862021435383544 .empty .empty))
          (relRow 23 9 428717762 1091281576 192303799538049716
          (relRow 23 9 428717762 859207085 625799833034127156 .empty .empty)
          (.empty)))
          (relRow 23 9 643076643 644848204 2369068841411881107
          (relRow 23 9 448204933 1071794405 142964885094030306
          (relRow 23 9 430489323 857435524 360607441736306773 .empty .empty)
          (.empty))
          (relRow 23 9 643076643 1286153286 62387658087537868
          (relRow 23 9 643076643 876922695 964742075586936232 .empty .empty)
          (.empty))))
        (relRow 24 6 0 322223 12
          (relRow 23 9 1286153286 643076643 4973525927258931206
          (relRow 23 9 857435524 1071794405 355224452223315178
          (relRow 23 9 857435524 662563814 3476012666470302872 .empty .empty)
          (relRow 23 9 1071794405 857435524 1547053773646631356 .empty .empty))
          (relRow 23 10 18863581528 4715895382 5192845832269514088128
          (relRow 23 9 1500512167 428717762 11289207675116621048 .empty .empty)
          (.empty)))
          (relRow 24 6 0 658845 21708
          (relRow 24 6 0 484484 849
          (relRow 24 6 0 351384 1644 .empty .empty)
          (.empty))
          (relRow 24 6 1331 483153 1
          (relRow 24 6 0 966306 41310 .empty .empty)
          (.empty)))))
      (relRow 24 7 14641 7086244 6207284109
        (relRow 24 6 483153 483153 1
          (relRow 24 6 175692 483153 1
          (relRow 24 6 161051 497794 574
          (relRow 24 6 161051 323433 9 .empty .empty)
          (relRow 24 6 161051 805255 2370 .empty .empty))
          (relRow 24 6 322102 644204 75
          (relRow 24 6 322102 336743 6 .empty .empty)
          (.empty)))
          (relRow 24 7 0 7100885 248404435185
          (relRow 24 7 0 5636785 518069499680
          (relRow 24 7 0 5316014 73526378112 .empty .empty)
          (.empty))
          (relRow 24 7 0 12400927 129429708147
          (relRow 24 7 0 9018856 559351215306 .empty .empty)
          (.empty))))
        (relRow 24 7 3543122 5475734 49711441584
          (relRow 24 7 1771561 7247295 201861136820
          (relRow 24 7 1771561 5329324 63472239480
          (relRow 24 7 161051 8857805 22979575058 .empty .empty)
          (.empty))
          (relRow 24 7 1932612 7086244 7156481687
          (relRow 24 7 1771561 10629366 74808824094 .empty .empty)
          (.empty)))
          (relRow 24 7 7086244 5314683 1949466636
          (relRow 24 7 5314683 7086244 9107983053
          (relRow 24 7 3543122 8857805 30777501140 .empty .empty)
          (.empty))
          (relRow 24 7 10629366 1771561 32627988
          (relRow 24 7 8857805 3543122 301138785 .empty .empty)
          (.empty))))))
    (relRow 24 9 1771561 1286153286 74807230695357190
      (relRow 24 8 58461513 97435855 1311502058928567
        (relRow 24 8 19487171 78109735 5650650937607175
          (relRow 24 8 0 155897368 134307857613744
          (relRow 24 8 0 97596906 3923691587210358
          (relRow 24 8 0 81491806 8968339250433024 .empty .empty)
          (relRow 24 8 0 118694587 2222542650457332 .empty .empty))
          (relRow 24 8 1771561 116923026 450199905590719
          (relRow 24 8 161051 97435855 514727926100172 .empty .empty)
          (.empty)))
          (relRow 24 8 21258732 97435855 751734604107219
          (relRow 24 8 19487171 136410197 395527983575475
          (relRow 24 8 19487171 99207416 4333723345117812 .empty .empty)
          (.empty))
          (relRow 24 8 38974342 116923026 843136733521153
          (relRow 24 8 38974342 79720245 5893422395785680 .empty .empty)
          (.empty))))
        (relRow 24 9 0 1071955456 563370044452644696
          (relRow 24 8 116923026 38974342 810850530234498
          (relRow 24 8 97435855 58461513 1288824758482224
          (relRow 24 8 77948684 77948684 1507080825908871 .empty .empty)
          (.empty))
          (relRow 24 9 0 878694256 2233536596063512560
          (relRow 24 9 0 857450165 1687630760309708940 .empty .empty)
          (.empty)))
          (relRow 24 9 0 1519999338 34962447817529760
          (relRow 24 9 0 1287924847 150581851489176672
          (relRow 24 9 0 1110768747 364664102620380324 .empty .empty)
          (.empty))
          (relRow 24 9 161051 1071794405 219227617742728113
          (relRow 24 9 0 1929229929 1019209613663697 .empty .empty)
          (.empty)))))
      (relRow 24 9 448204933 1071794405 701358375256557215
        (relRow 24 9 214358881 1714871048 8776427822636655
          (relRow 24 9 214358881 896409866 1747200874862502996
          (relRow 24 9 19487171 1500512167 23387314052052616
          (relRow 24 9 19487171 1091281576 482332565386528272 .empty .empty)
          (relRow 24 9 214358881 857596575 2459228132031556908 .empty .empty))
          (relRow 24 9 214358881 1305640457 239219581119662998
          (relRow 24 9 214358881 1073565966 844903788053248215 .empty .empty)
          (.empty)))
          (relRow 24 9 428717762 859207085 3464638772102453535
          (relRow 24 9 233846052 1286153286 146381852531355268
          (relRow 24 9 216130442 1071794405 381924364336707654 .empty .empty)
          (.empty))
          (relRow 24 9 428717762 1500512167 62922875172096756
          (relRow 24 9 428717762 1091281576 1258383087536827992 .empty .empty)
          (.empty))))
        (relRow 24 10 16505633837 7073843073 6983159209783793111556
          (relRow 24 9 857435524 1071794405 1605138149626285335
          (relRow 24 9 643076643 1286153286 361512847370128978
          (relRow 24 9 643076643 876922695 4876337203248905094 .empty .empty)
          (.empty))
          (relRow 24 9 1286153286 643076643 13368231958904801630
          (relRow 24 9 1071794405 857435524 5380656095014637226 .empty .empty)
          (.empty)))
          (relRow 25 6 0 966306 2370
          (relRow 25 6 0 658845 720
          (relRow 25 6 0 484484 12 .empty .empty)
          (.empty))
          (relRow 25 6 161051 497794 8
          (relRow 25 6 14641 644204 1 .empty .empty)
          (.empty))))))

private def chunk63 : Table :=
  relRow 26 8 38974342 116923026 1512941660401240
    (relRow 25 9 0 1929229929 8776427822636655
      (relRow 25 8 0 118694587 5234123156299250
        (relRow 25 7 1771561 10629366 30777542450
          (relRow 25 7 0 12400927 74808824094
          (relRow 25 7 0 7100885 82094091807
          (relRow 25 6 322102 644204 1 .empty .empty)
          (relRow 25 7 0 9018856 247820286936 .empty .empty))
          (relRow 25 7 1771561 7247295 64024426666
          (relRow 25 7 161051 8857805 7156729547 .empty .empty)
          (.empty)))
          (relRow 25 7 7086244 5314683 302242392
          (relRow 25 7 5314683 7086244 1950165477
          (relRow 25 7 3543122 8857805 9108235653 .empty .empty)
          (.empty))
          (relRow 25 8 0 97596906 7194834715907691
          (relRow 25 7 8857805 3543122 33662904 .empty .empty)
          (.empty))))
        (relRow 25 8 77948684 77948684 1306756699232596
          (relRow 25 8 19487171 136410197 843266163229300
          (relRow 25 8 1771561 116923026 752640612064248
          (relRow 25 8 0 155897368 395527983575475 .empty .empty)
          (relRow 25 8 19487171 99207416 7397450955215424 .empty .empty))
          (relRow 25 8 58461513 97435855 1512356443547682
          (relRow 25 8 38974342 116923026 1312557684533784 .empty .empty)
          (.empty)))
          (relRow 25 9 0 1110768747 2711866005635559540
          (relRow 25 9 0 1071955456 3336138603002469360
          (relRow 25 8 97435855 58461513 852868288134531 .empty .empty)
          (.empty))
          (relRow 25 9 0 1519999338 285994209223768230
          (relRow 25 9 0 1287924847 1069325480139319785 .empty .empty)
          (.empty)))))
      (relRow 26 6 0 658845 10
        (relRow 25 9 428717762 1091281576 6301056656354999140
          (relRow 25 9 214358881 1305640457 1553369335249995860
          (relRow 25 9 19487171 1500512167 147456315392265220
          (relRow 25 9 1771561 1286153286 390130069650807150 .empty .empty)
          (relRow 25 9 214358881 1073565966 4614335556699786855 .empty .empty))
          (relRow 25 9 233846052 1286153286 712782976361275755
          (relRow 25 9 214358881 1714871048 63057183029710500 .empty .empty)
          (.empty)))
          (relRow 25 9 857435524 1071794405 5530111989631884120
          (relRow 25 9 643076643 1286153286 1624179352796033265
          (relRow 25 9 428717762 1500512167 363378366198189880 .empty .empty)
          (.empty))
          (relRow 25 10 14147686146 9431790764 8090529860029580928480
          (relRow 25 9 1071794405 857435524 14247845981019956837 .empty .empty)
          (.empty))))
        (relRow 26 7 3543122 8857805 1950179847
          (relRow 26 7 0 9018856 78337885760
          (relRow 26 6 161051 805255 1
          (relRow 26 6 0 966306 75 .empty .empty)
          (.empty))
          (relRow 26 7 1771561 10629366 9108238023
          (relRow 26 7 0 12400927 30777542450 .empty .empty)
          (.empty)))
          (relRow 26 8 0 118694587 8902732179343920
          (relRow 26 7 7086244 5314683 33719188
          (relRow 26 7 5314683 7086244 302280510 .empty .empty)
          (.empty))
          (relRow 26 8 19487171 136410197 1312632493357878
          (relRow 26 8 0 155897368 843266163229300 .empty .empty)
          (.empty))))))
    (relRow 27 9 428717762 1500512167 5582672676258562728
      (relRow 27 6 0 966306 1
        (relRow 26 9 214358881 1305640457 7731856732233849900
          (relRow 26 9 0 1519999338 1848281966034526300
          (relRow 26 8 77948684 77948684 860850977814428
          (relRow 26 8 58461513 97435855 1309404645583501 .empty .empty)
          (relRow 26 9 0 1287924847 5784725765652208305 .empty .empty))
          (relRow 26 9 19487171 1500512167 715947200229879555
          (relRow 26 9 0 1929229929 63057183029710500 .empty .empty)
          (.empty)))
          (relRow 26 9 643076643 1286153286 5573301281966012572
          (relRow 26 9 428717762 1500512167 1629030108991095665
          (relRow 26 9 214358881 1714871048 363773894181765355 .empty .empty)
          (.empty))
          (relRow 26 10 11789738455 11789738455 8654592439658148052925
          (relRow 26 9 857435524 1071794405 14537704997893889054 .empty .empty)
          (.empty))))
        (relRow 27 8 19487171 136410197 1512972437943690
          (relRow 27 7 3543122 8857805 302280962
          (relRow 27 7 1771561 10629366 1950179922
          (relRow 27 7 0 12400927 9108238023 .empty .empty)
          (.empty))
          (relRow 27 8 0 155897368 1312632493357878
          (relRow 27 7 5314683 7086244 33720348 .empty .empty)
          (.empty)))
          (relRow 27 9 0 1519999338 9163751132693609010
          (relRow 27 8 58461513 97435855 861823780801353
          (relRow 27 8 38974342 116923026 1309638304856697 .empty .empty)
          (.empty))
          (relRow 27 9 214358881 1714871048 1629873375154324965
          (relRow 27 9 0 1929229929 363773894181765355 .empty .empty)
          (.empty)))))
      (relRow 29 7 0 12400927 302280963
        (relRow 28 8 19487171 136410197 1309647413094720
          (relRow 28 7 1771561 10629366 302280963
          (relRow 27 10 9431790764 14147686146 8896429367565802315218
          (relRow 27 9 643076643 1286153286 14611226022164716452 .empty .empty)
          (relRow 28 7 0 12400927 1950179922 .empty .empty))
          (relRow 28 8 0 155897368 1512972437943690
          (relRow 28 7 3543122 8857805 33720354 .empty .empty)
          (.empty)))
          (relRow 28 9 214358881 1714871048 5583985308751920606
          (relRow 28 9 0 1929229929 1629873375154324965
          (relRow 28 8 38974342 116923026 861891438827358 .empty .empty)
          (.empty))
          (relRow 28 10 7073843073 16505633837 8983717709054212573362
          (relRow 28 9 428717762 1500512167 14624753026987466856 .empty .empty)
          (.empty))))
        (relRow 29 10 4715895382 18863581528 9009554540048105339259
          (relRow 29 8 19487171 136410197 861893389007280
          (relRow 29 8 0 155897368 1309647413094720
          (relRow 29 7 1771561 10629366 33720354 .empty .empty)
          (.empty))
          (relRow 29 9 214358881 1714871048 14626265999425410546
          (relRow 29 9 0 1929229929 5583985308751920606 .empty .empty)
          (.empty)))
          (relRow 30 9 0 1929229929 14626265999425410546
          (relRow 30 8 0 155897368 861893389007280
          (relRow 30 7 0 12400927 33720354 .empty .empty)
          (.empty))
          (relRow 31 10 0 23579476910 9015138525356857259865
          (relRow 30 10 2357947691 21221529219 9015138525356857259865 .empty .empty)
          (.empty))))))

private def cert : Table :=
  relRow 16 7 3557763 3543122 18463448712
    (relRow 12 7 5314683 3704173 11024640
      (relRow 10 6 161051 15972 0
        (relRow 8 7 1 0 0
          (relRow 7 3 0 132 36
          (relRow 4 2 0 22 3
          (chunk0)
          (chunk1))
          (relRow 8 4 0 1 552
          (chunk2)
          (chunk3)))
          (relRow 9 7 322102 1932612 0
          (relRow 9 5 2662 14641 7368
          (chunk4)
          (chunk5))
          (relRow 9 8 58622564 1771561 0
          (chunk6)
          (chunk7))))
        (relRow 11 7 1771561 3865224 0
          (relRow 10 8 39135393 21258732 0
          (relRow 10 7 3557763 3543122 0
          (chunk8)
          (chunk9))
          (relRow 11 6 1 0 367640
          (chunk10)
          (chunk11)))
          (relRow 11 9 1500512167 428717762 4989600
          (relRow 11 8 3543122 14641 0
          (chunk12)
          (chunk13))
          (relRow 12 6 351384 0 6590512
          (chunk14)
          (chunk15)))))
      (relRow 14 8 0 19487182 0
        (relRow 13 8 0 162382 0
          (relRow 13 5 121 29282 24204
          (relRow 12 8 19648222 3543122 0
          (chunk16)
          (chunk17))
          (relRow 13 7 0 5316014 0
          (chunk18)
          (chunk19)))
          (relRow 14 5 14641 11 2328
          (relRow 13 8 21258732 97435855 0
          (chunk20)
          (chunk21))
          (relRow 14 7 11 1771561 402679512
          (chunk22)
          (chunk23))))
        (relRow 15 7 10629366 1771561 46239272544
          (relRow 15 5 1 0 1
          (relRow 14 8 21260063 0 1153828676
          (chunk24)
          (chunk25))
          (relRow 15 7 0 2254714 138138000
          (chunk26)
          (chunk27)))
          (relRow 15 9 876922695 233846052 107974688640
          (relRow 15 8 19648222 40745903 2386934550
          (chunk28)
          (chunk29))
          (relRow 16 6 322102 336743 178794432
          (chunk30)
          (chunk31))))))
    (relRow 19 8 21258732 60233074 24515354854936
      (relRow 18 6 0 658845 334237506
        (relRow 17 7 162382 1771561 18632449704
          (relRow 16 8 97435855 58461513 732662926080
          (relRow 16 8 19487171 175692 34488461904
          (chunk32)
          (chunk33))
          (relRow 17 6 0 2662 24393420
          (chunk34)
          (chunk35)))
          (relRow 17 8 38974342 116923026 12514605012
          (relRow 17 8 1331 58461513 163712772972
          (chunk36)
          (chunk37))
          (relRow 17 9 430489323 857435524 322240372272
          (chunk38)
          (chunk39))))
        (relRow 18 9 233846052 1331 52083716911104
          (relRow 18 8 161051 1932612 4305546123672
          (relRow 18 7 1771561 11 58341226284
          (chunk40)
          (chunk41))
          (relRow 18 8 40745903 40745903 14745940052616
          (chunk42)
          (chunk43)))
          (relRow 19 7 0 15972 178078447800
          (relRow 18 9 857435524 430489323 235182862028016
          (chunk44)
          (chunk45))
          (relRow 19 7 7247295 1771561 42915212476
          (chunk46)
          (chunk47)))))
      (relRow 21 6 322223 0 1
        (relRow 20 7 1771561 10629366 73778495220
          (relRow 19 9 428717762 643237694 203260844875392
          (relRow 19 9 19487171 121 429977002846328
          (chunk48)
          (chunk49))
          (relRow 20 6 11 161051 2025
          (chunk50)
          (chunk51)))
          (relRow 20 9 1331 643076643 803002767371776
          (relRow 20 8 19487171 21273373 445572980111216
          (chunk52)
          (chunk53))
          (relRow 20 9 428878813 643076643 3679249070688104
          (chunk54)
          (chunk55))))
        (relRow 22 8 21258732 97435855 194078038992457
          (relRow 21 9 19487171 859207085 2501134984481616
          (relRow 21 8 0 118694587 23897797286580
          (chunk56)
          (chunk57))
          (relRow 22 6 29282 322102 71
          (chunk58)
          (chunk59)))
          (relRow 23 9 216130442 1071794405 72525413470355590
          (relRow 23 6 121 322102 1
          (chunk60)
          (chunk61))
          (relRow 25 6 161051 805255 75
          (chunk62)
          (chunk63))))))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_0 : chunk0.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_1 : chunk1.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_2 : chunk2.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_3 : chunk3.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_4 : chunk4.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_5 : chunk5.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_6 : chunk6.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_7 : chunk7.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_8 : chunk8.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_9 : chunk9.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_10 : chunk10.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_11 : chunk11.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_12 : chunk12.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_13 : chunk13.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_14 : chunk14.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_15 : chunk15.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_16 : chunk16.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_17 : chunk17.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_18 : chunk18.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_19 : chunk19.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_20 : chunk20.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_21 : chunk21.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_22 : chunk22.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_23 : chunk23.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_24 : chunk24.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_25 : chunk25.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_26 : chunk26.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_27 : chunk27.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_28 : chunk28.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_29 : chunk29.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_30 : chunk30.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_31 : chunk31.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_32 : chunk32.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_33 : chunk33.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_34 : chunk34.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_35 : chunk35.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_36 : chunk36.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_37 : chunk37.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_38 : chunk38.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_39 : chunk39.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_40 : chunk40.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_41 : chunk41.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_42 : chunk42.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_43 : chunk43.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_44 : chunk44.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_45 : chunk45.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_46 : chunk46.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_47 : chunk47.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_48 : chunk48.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_49 : chunk49.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_50 : chunk50.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_51 : chunk51.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_52 : chunk52.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_53 : chunk53.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_54 : chunk54.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_55 : chunk55.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_56 : chunk56.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_57 : chunk57.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_58 : chunk58.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_59 : chunk59.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_60 : chunk60.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_61 : chunk61.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_62 : chunk62.checked (read cert) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem checked_63 : chunk63.checked (read cert) = true := by
  decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem cert_checked : cert.checked (read cert) = true := by
  conv_lhs => arg 2; unfold cert
  simp only [relRow, Table.checked, checked_0, checked_1, checked_2, checked_3, checked_4, checked_5, checked_6, checked_7,
    checked_8, checked_9, checked_10, checked_11, checked_12, checked_13, checked_14, checked_15,
    checked_16, checked_17, checked_18, checked_19, checked_20, checked_21, checked_22, checked_23,
    checked_24, checked_25, checked_26, checked_27, checked_28, checked_29, checked_30, checked_31,
    checked_32, checked_33, checked_34, checked_35, checked_36, checked_37, checked_38, checked_39,
    checked_40, checked_41, checked_42, checked_43, checked_44, checked_45, checked_46, checked_47,
    checked_48, checked_49, checked_50, checked_51, checked_52, checked_53, checked_54, checked_55,
    checked_56, checked_57, checked_58, checked_59, checked_60, checked_61, checked_62, checked_63]
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem count8 : a171110 8 = 346860150644700 :=
  checked_read (t := cert) (q := .irr 25 8) cert_checked (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem count9 : a171110 9 = 1301798459308709880 :=
  checked_read (t := cert) (q := .irr 28 9) cert_checked (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem count10 : a171110 10 = 6383405726993645784000 :=
  checked_read (t := cert) (q := .irr 31 10) cert_checked (by decide +kernel)

end OMA.P_oeis_a171110

theorem OMA.solution : type_of% @OMA.S_oeis_a171110.main :=
  ⟨OMA.P_oeis_a171110.count8, OMA.P_oeis_a171110.count9, OMA.P_oeis_a171110.count10⟩
