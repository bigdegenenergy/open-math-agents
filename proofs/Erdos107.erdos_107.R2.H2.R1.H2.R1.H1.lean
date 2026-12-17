import OMAReductions.R_Erdos107_erdos_107_R2_H2_R1_H2_R1

-- The checker below is the one of the parent reduction, made generic in the clause lists.

namespace Cert_E107_R2_H2_R1_H2_R1_H1

private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv

private def checkAll (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m (L ++ C)) with
  | none => false
  | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

theorem refute (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat)) (chunks : List Nat)
    (h : checkAll depth bits mask perChunkM1 steps fuel m L C chunks = true) (a : Nat → Bool)
    (hL : ∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false))
    (hC : ∀ cl ∈ C, cl.1 &&& cl.2 = 0 ∧ ∃ v, (cl.1.testBit v = true ∧ a v = true) ∨ (cl.2.testBit v = true ∧ a v = false)) :
    False := by
  have hAll : ∀ cl ∈ filterMask m (L ++ C), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h1 | h2
    · exact hL cl h1
    · exact hC cl h2
  unfold checkAll at h
  cases hload : loadTree depth (filterMask m (L ++ C)) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ fuel (loadTree_all hAll hload) h




abbrev T3 := Fin 8 × Fin 8 × Fin 8

def tris : List T3 :=
  (List.finRange 8).flatMap fun i => (List.finRange 8).flatMap fun j =>
    (List.finRange 8).filterMap fun k => if i < j ∧ j < k then some (i, j, k) else none

def quads : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun a => (List.finRange 8).flatMap fun b =>
    (List.finRange 8).flatMap fun c => (List.finRange 8).filterMap fun d =>
      if a < b ∧ b < c ∧ c < d then some (a, b, c, d) else none

def fives : List (Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  (List.finRange 8).flatMap fun a => (List.finRange 8).flatMap fun b =>
    (List.finRange 8).flatMap fun c => (List.finRange 8).flatMap fun d =>
      (List.finRange 8).filterMap fun e =>
        if a < b ∧ b < c ∧ c < d ∧ d < e then some (a, b, c, d, e) else none

def vid (t : T3) : Nat := tris.idxOf t + 1

def mkCl (lits : List (Nat × Bool)) : Nat × Nat :=
  lits.foldr (fun l acc => if l.2 then (acc.1 ||| bit l.1, acc.2) else (acc.1, acc.2 ||| bit l.1)) (0, 0)

def okPat (x1 x2 x3 x4 : Bool) : Bool :=
  decide ((x1 = x2 ∧ x2 = x3) ∨ (x1 = x2 ∧ x3 = x4) ∨ (x2 = x3 ∧ x3 = x4))

def pats : List (Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun x1 => [false, true].flatMap fun x2 =>
    [false, true].flatMap fun x3 => [false, true].map fun x4 => (x1, x2, x3, x4)

def quadCls : Fin 8 × Fin 8 × Fin 8 × Fin 8 → List (Nat × Nat)
  | (a, b, c, d) =>
    (pats.filterMap fun p => if okPat p.1 p.2.1 p.2.2.1 p.2.2.2 then none else
      some (mkCl [(vid (a, b, c), !p.1), (vid (a, b, d), !p.2.1), (vid (a, c, d), !p.2.2.1),
        (vid (b, c, d), !p.2.2.2)])) ++
    [mkCl [(vid (a, b, c), true), (vid (a, b, d), true), (vid (a, c, d), true), (vid (b, c, d), true)]]

def elems5 : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8 → List (Fin 8)
  | (a, b, c, d, e) => [a, b, c, d, e]

def trisOf (S : List (Fin 8)) : List T3 :=
  S.flatMap fun i => S.flatMap fun j => S.filterMap fun k =>
    if i < j ∧ j < k then some (i, j, k) else none

def midTris (S : List (Fin 8)) (j : Fin 8) : List T3 :=
  S.flatMap fun i => S.filterMap fun k => if i < j ∧ j < k then some (i, j, k) else none

def yv (s p : Nat) : Nat := 57 + 3 * s + p

def fiveCls : (Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) × Nat → List (Nat × Nat)
  | (S, s) =>
    [mkCl ((trisOf (elems5 S)).map fun t => (vid t, false))] ++
    ([0, 1, 2].flatMap fun p =>
      let j := (elems5 S).getD (p + 1) 0
      [mkCl ((yv s p, false) :: (midTris (elems5 S) j).map fun t => (vid t, false)),
       mkCl ((yv s p, false) :: (midTris (elems5 S) j).map fun t => (vid t, true))]) ++
    [mkCl [(yv s 0, true), (yv s 1, true), (yv s 2, true)]]

def L : List (Nat × Nat) := quads.flatMap quadCls ++ fives.zipIdx.flatMap fiveCls


set_option maxRecDepth 100000 in
private def cert0 : List Nat := [
  0x6526b6758a0018a619860019b9ad94001916499100197671920019a9a991001946498f0018f64588001a269d300012b4c12b0018861d870026d639930018e64d8e001a06958b0018b625890019065590,
  0x180001ec7d15c0015c50140009464f94d214e24c5b0001b8767dd6700085231fd214002208f249fd220004fd4b939210008823e0126c002609b26000475214740059d6c28c00284a3284005e57c5e400,
  0x220007d869214005a9681f4005695d1ec00669a861d885e6515f8a35a97393e534855c5b071285f97fca526099279f87f9fa80167220851f1f5140697d872000571807a140621c4001c4721880018062,
  0x5c16058001144110400409002940044c300c83e094f140e4a0d4000c0350c0002a8b0264006017d2600028d755f488001876226d6a19a1c87b220a35bd786064f9452194c72001711f56593e5148653,
  0x14054184650d4f685e1a2ac090740505c180001806c0e0000903809000d0850ab00107430660006519865000d335caa0010f450a9000992a499000ab2a4a90001711417000c030c4500067309bc05c00,
  0x2818000521440a0000a020080001d069da184002645002417150002617f340c906c350023e3781b000453081d0141705c004fc99114a9308aa498181b4501947a1c09e060004fc9911466860c22a46e,
  0x621cc0c018aa075c901c00354d601800018040100000807008001887319c52148007cc561480006051060005154a144004fc992625d5fc889714b97a5b114a9308aa4986647c1815c7c0d45402017,
  0x9441000731f0664044110c4e1dc2f0c4000c42f0bc007842c1dc001886e1b8001dc6d1b8001b86d1b4002617f15c6f1d094298697ec77000741dc74000732ac73000fe3fcab0010942c7c000fd41073,
  0x770a42b000290ac290004913034000600100e190a98ca348c41d094320c1e6094000c8340c800718410f81f094000941f07c003da1610c00018350d400180500c0167bc0e010d0716157221a70e16,
  0x570541cc7c2a4370c4307d48a011e97b1ea06a1d85a2086a1c855d90800007c20068000681906400026181cc7c2a6331995c1807a190507b89e7c1f2038048561a10c25404db8ac1d0d02b0bc1f0f825,
  0x1b97f520731f22c2a466475268b51f87a2f0d40908065010250701e0001c0781c000e38ac250006e024731f1482615c8b17f19a2d8be182a470094571d06c250a67adfb0644e080390ac200000906457,
  0x743404dd40e400234890dc00360dc0d4000740e15c197643100066078a92964a0940051d4c080006659e07800690881b8985fd87620185701e969381c45018063194677d41800098621870615c69088,
  0x830ca840498480900008024080008f0dc37000c13084c0004c0dc8b0dc000788c29e05130001f0a509503094003c60f12400390e2104000e4410e400364df104000d4da0e4000e412050000501204800,
  0x54d511dc001f04c199548a4710004c2a47b572301c00012de219c000ac380ac00264b44fe4d1900001005180000e4204fd4926425024080480404db3015b16ddb60dc5700037124370008e2404900099,
  0x181f4180007d28d6f1f40069187061631c4775517b28d73060000e5381e89909437025b60201204c04181b36c5b71c400079a461d8893c180e4579487394c641c47a06000535461e8001c4771c400,
  0x16d104e32a814020ca8f0b0000140701400165588ab000c7314a30008e5d8aa3a4d18f49e000c432c94000b72d490001745dc8e001505388d0014f5548b0013552e4d228006466a660890007206072,
  0x998c32509e984070040200002004010000100c010000702c070000b0340b0017f5916d97cc3000c030cc000106434c30014b294b740e2630800398e8304004210530000294b6892238a0b7000c9320b5,
  0x986660347a4d4c056cbe116168922c8761a8a22f8821989e2e87e4b314006418963c1e66d8500c7a4d4c0105524292256510892168a21a89e1992cc40017f9880d000ab59003002640e4515fd48988b6,
  0xc401888e92ac7a28d604d614830af3160e31212844c4000e9070310c4006418f0799b625852ad691e935580c0008a331ce988a148aa1b830af838c584a11314005655631c006418963c1e66d8500e64,
  0x83a12830010480b0301c0740e75813711cb6fdca6f81973dd5735c113dc3739d3761cc701c8749d7829c73140048123310006418f0799b62585300e9008c43797f06d31008000799b3019063d8961402,
  0xec000480b030130f0a00009c254a025c9600095258950013528e113b20e84a0c0041202c0c0701d03813711bf6f834065c113dc3701c82709771c3f320008289725c002ad350e4a34c4c4844ec47917,
  0x83a12830010480b0301c0740e758136fdcb72861065db711d56f9cd775c3761c1731dc721d77009771c02001324b4c8000ab0e4c5320c5000c84883c320000f0c90f0004651a3240092d1b0f0000f03b,
  0x3049839c392ac7a320a34d52f312113b20e84a0c0041202c0c038136fc1973dbe739c174dc07489607402000a42981d0019063c1e66d89614c000898238392ad7b1e97228d35314c84bcc445e113b11e,
  0x9980633e61018003111e4bd2725c9a2749a000e13809d000393aa6430c0d25266018cf9849a000ec36cab1e8a3845c04d60e84a0c0041202c0c04dbf6f9c125c002749a184006418f0799b6258530002,
  0x37498144c3036642f4949980101d7698442000c84883c0f0000746101834128620d4420d00012042108001841d2617f30c0d1d075992661e06b1886d98462000c44789a4c52825c392749830c0d99094,
  0x57878000bd2ec6d0007d6418f078c066d8d122101286223976990c79826698c4138cc842814440012f46b000392d563145484f4b683a0d848620004a1884a000fc3e462000fb3e84a000f23b44800035,
  0x1acde1e8a62393d304a40c4081ac001213b280a42980082c9a004a4000ce334a0000781f59063c1e3019b634488404a188db1ac6d0049a2746b000cc3489d0001204ca002c0c6f49a000c71e07800157,
  0x13112c467a046001861c8720007d9b1900798f3018d66c488404a188781acbb2d8a622c6b0008d22c8b00048298a44f4a6000dd0d4bb000082808e304312d8001e07d6418f078c066d8d1221012862,
  0x500201204c50000c01221022c9a0060c848501700a12c5e6cdb56dc500008b3020e2bc5c0019d66c4700046110460004411c440005c074a711846000c84bc5c000296c850000500280a0005d1704b,
  0x2603994850174460223a8d88d8ec5d000c0120a0305753a4312a926022372d6361423b11a3a378aa000a02f4a0001705ccbd001785c4a0000d18dc8d000503004822c12268a093e53190041805e6c05d,
  0x7464074001d474190002617f0747629c64074007ec791900015464154004952a19000499241540014c5514c002340893c8b300399485094c641b53f0284b178606c050000d033c8d000c0120a011caa,
  0x2661585a1a08400154a011cc01f58861c488405d23450220511b86d2661514e188681f10c290681f0001d11c511b4990208b3004636e0d84a0e6d0640681f0001f068210680022cc06c42c6ddb519000,
  0x1ac001ed5c1c045114004fe16190002b4ae14400154f628218264014fe161ee1a5d407854c10c4500002162c729b592084000844608400699a4118001f46b1c8a01541f6384a635961e0f6176181b48d,
  0x1ac004d5361ac002805586192669a13d8501448d8521a190451ad581dc701c850001344e872000f61b8701c0001c1031c0003d9793057e52ce94ad2e1ad3a1b8701ac008fc481c0003c4ef1b8002c0b5,
  0x85e1486875000be2e84f0004d13c4d000320c0751d0771d000244921dc002a5111d4000c83024d13139e61d000295030a4321102c0c1e0110001c8741c8003b8ec1d0003acf31c800304310c4001c86b,
  0x860500687211074900751e64290e410d53f264909388824435000c628c91000392525193e532200013c6d0d4bb264b8934350011746c79000bb0d4949464f94c350000e065b96e1bb1dc002344f4fcb9,
  0x43910248000d92b4b836001334b036000a10bc2f000a22a02f0002f0b82e0002e0d82e00091248910019867c9200192668910009d2fc512b0723e24e22079000bb36c7500021280559b5936859266988,
  0x1786812c001a4681a000264081b1ac21093178001c8990207e20c801684b1a1ac168001785a168001d49d52cbf1e4512b0f41ca4e220790006e24c7e20c001f8831f80021c86218006b4236bda924c00,
  0x16800168270b40009c2d09c002e0b11a8001b4bc1a4001a4260a0000a0260980052cb6020740c82a641ce63dd312c690008e5717663e55178002306d1d4942744b1d9f41786a1bc8512c002509d12dd0,
  0x4e48a5025094c2a000360bc912d89d239791d5d18986c1a94b0a0b70a0002d89d1d4941b099168721a94b0202d230260a0330a9ce74c4b1d828000f53d8760006d1a4791b0002402d2645a0b4005b184,
  0x1c8271f83208c4d138400fde7040000400f03c000540f03c0004410040002388d3049e0b4009454b0a82d2389e3042a000030b42d0002d0cc2d0013c4ec33001409353994e500b40052e512346d00c99,
  0xcd4022c2f1248c23e0678e0779086825e56b5ef82067044536adaf6a8150540005416054000f83d058004a040059ed7c9f179c150005b16011001281c8101242623c3221838134231003f79c1000128,
  0x580049d290f40003023005aa6adaf0e0000b4331c84f8594022c910c4c1004e9116146411286a19040440547e6b4166a9af098536ac270005f16426001280583f1344e27de705800244446412b0042d,
  0x3c0524c05000af2ec6903c2e02c046ac5624c150003e0b4334dc101b410000720b4335003e22c9113e1609c7b6421486a190f41644810110600547e099ad14c38040001a83e0f8002c8b40f8000583d,
  0x1e0110146b50415110741ba258a02703c266b8162088c255fc00c002ee2209c0002c0c6a5ab6bc260007f204160001a0b8703dc1500015014050001109811000af0b40314c566adad0e016326388ee36,
  0x9b190078021e18f624c011c6d6143400496018c80f092108970e4980366430e662502d01e61008000843500c10001a300c0300003014030017901405001815e805000280b4030d82f246398982a0f810,
  0x441000144508110009083810000c40f00d000022ad6022c111ea6a0826e01d896126801c001ac534fa6950c5201c002617f0341d990c39980603c75104e33201b01800048940b407984060002104130,
  0x30136fdbe705c00400600096184100000d018ab0e4a38301001c901206b1ca1183a1201c00034062ad600418963048640111cc335066704000008ab0e4a3831601ac7284612170101ea6a0826e4fa69,
  0x440062539044b05b8110003e264985fc1d01c310496d04d896301b04c009514306c00034723c0c20401300185608100000d0400d0011646010001154700d0016157c07000060e4ab28c0d01c010480b,
  0x1f02b044000181118010625901d004034c46324748a46920c860c250dc76914161301c05c136b8262d89d3506d3965795a5896416000af2b0130000d1c8103c04709410000990f8130e4b30441011c25,
  0x58080040f0b49004c0901d6601c000180d310106258c91d2291a481849c80a038109b044080040f0b4172406e04c0901d66044001f2440ac1a05c00018106258c1849c80a038109b034c40446005873,
  0xa42c024240edde0440008c220240000806118101281a6407401d8a9ba6802407000f83d009000290b07c124660ac8f01c000180d31122041896324691e480443b0e8071f0299101a01800018101cc6e,
  0x6403d4a01601c00925130580001c061180d1f4108418318816268122d89d0748e5da609926698c1405000050410500038c14050000361060c62020010b41658c7a058000442e144690b4a42994105800,
  0x5fc1d971632da5d978121a09004c041b65b1506501000264bf178120000730006118101f4080042d241631c411000061181001c7360cc00347d268122d89d0745703400018460400d01c110b81463cf7,
  0x109101800010a04c07d118100181f639961740723404000044c07d118100181f63996174a01561812876144998546486807000044c18606006000061f446040071ccc01b9830781a1d011034392d498,
  0x1bc197080b000070140652c4f242210580001412040070448d2d4ca8d4140001201406944130000400da16a012000031541100003280100000462c0300c0001c0501a260340001005014000103601c00,
  0x1177c2406800128729a019000062944f89418000171d0090304a1ca6802400010030507d068171e18e1418805c0001812040110680b0048d1140c056131ac17000036219603000044102340b0380c,
  0x4a3250090018d61c0800007020070016e5ac0800005048109896d99a6001c00004080080002c0103c010001001c0d048040081102c010507d2342705a2822c899b81805c091d0320303f0c01906801,
  0xd8e004000040c0040000403620020000400c120240204c06014100040e0c66501c081681593c990287794d2113c636e801001870218602000004060400502412046181b2152661a4fc5a10c7200400,
  0x402]

private def cert : List Nat := cert0


def tget (v : Nat) : T3 := tris.getD (v - 1) (0, 0, 0)

def asg (o : Fin 8 → Fin 8 → Fin 8 → Bool) (v : Nat) : Bool :=
  if v ≤ 56 then o (tget v).1 (tget v).2.1 (tget v).2.2
  else
    let S := elems5 (fives.getD ((v - 57) / 3) (0, 0, 0, 0, 0))
    let j := S.getD ((v - 57) % 3 + 1) 0
    (midTris S j).any (fun t => !o t.1 t.2.1 t.2.2) && (midTris S j).any (fun t => o t.1 t.2.1 t.2.2)

theorem vid_ok : ∀ i j k : Fin 8, i < j → j < k → vid (i, j, k) ≤ 56 ∧ tget (vid (i, j, k)) = (i, j, k) := by
  decide +kernel

theorem asg_vid (o : Fin 8 → Fin 8 → Fin 8 → Bool) {i j k : Fin 8} (hij : i < j) (hjk : j < k) :
    asg o (vid (i, j, k)) = o i j k := by
  obtain ⟨h1, h2⟩ := vid_ok i j k hij hjk
  unfold asg
  rw [if_pos h1, h2]

theorem disj_ok : L.all (fun cl => cl.1 &&& cl.2 == 0) = true := by decide +kernel

theorem mkCl_pos : ∀ (lits : List (Nat × Bool)) (l : Nat × Bool), l ∈ lits → l.2 = true →
    (mkCl lits).1.testBit l.1 = true
  | [], _, h, _ => by simp at h
  | x :: xs, l, h, hl => by
    have ih := mkCl_pos xs l
    simp only [mkCl, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h'
    · rw [if_pos hl]; simp only [bit]; rw [Nat.testBit_or]
      simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · by_cases hx : x.2 = true
      · rw [if_pos hx]; simp only; rw [Nat.testBit_or, ih h' hl, Bool.true_or]
      · rw [if_neg hx]; exact ih h' hl

theorem mkCl_neg : ∀ (lits : List (Nat × Bool)) (l : Nat × Bool), l ∈ lits → l.2 = false →
    (mkCl lits).2.testBit l.1 = true
  | [], _, h, _ => by simp at h
  | x :: xs, l, h, hl => by
    have ih := mkCl_neg xs l
    simp only [mkCl, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h'
    · rw [if_neg (by simp [hl])]; simp only [bit]; rw [Nat.testBit_or]
      simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
    · by_cases hx : x.2 = true
      · rw [if_pos hx]; exact ih h' hl
      · rw [if_neg hx]; simp only; rw [Nat.testBit_or, ih h' hl, Bool.true_or]

theorem mkCl_sat (a : Nat → Bool) (lits : List (Nat × Bool)) (h : ∃ l ∈ lits, a l.1 = l.2) :
    sat a (mkCl lits).1 (mkCl lits).2 := by
  obtain ⟨l, hl, ha⟩ := h
  refine ⟨l.1, ?_⟩
  cases hb : l.2
  · right; exact ⟨mkCl_neg lits l hl hb, by rw [ha, hb]⟩
  · left; exact ⟨mkCl_pos lits l hl hb, by rw [ha, hb]⟩


theorem quads_sorted_b : quads.all (fun q => decide (q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2)) = true := by
  decide +kernel

theorem quads_sorted : ∀ q ∈ quads, q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2 := by
  intro q hq
  have := List.all_eq_true.1 quads_sorted_b q hq
  simpa using this

theorem fives_ok_b : fives.zipIdx.all (fun x => decide (fives.getD x.2 (0, 0, 0, 0, 0) = x.1 ∧
    x.1.1 < x.1.2.1 ∧ x.1.2.1 < x.1.2.2.1 ∧ x.1.2.2.1 < x.1.2.2.2.1 ∧ x.1.2.2.2.1 < x.1.2.2.2.2 ∧ (elems5 x.1).Nodup)) = true := by
  decide +kernel

theorem fives_ok : ∀ x ∈ fives.zipIdx, fives.getD x.2 (0, 0, 0, 0, 0) = x.1 ∧
    x.1.1 < x.1.2.1 ∧ x.1.2.1 < x.1.2.2.1 ∧ x.1.2.2.1 < x.1.2.2.2.1 ∧ x.1.2.2.2.1 < x.1.2.2.2.2 ∧ (elems5 x.1).Nodup := by
  intro x hx
  have := List.all_eq_true.1 fives_ok_b x hx
  simpa using this

theorem bool_ne_not {x y : Bool} (h : x ≠ !y) : x = y := by
  revert h; cases x <;> cases y <;> simp

theorem quadA (o : Fin 8 → Fin 8 → Fin 8 → Bool)
    (hsig : ∀ a b c d : Fin 8, a < b → b < c → c < d →
      (o a b c = o a b d ∧ o a b d = o a c d) ∨
      (o a b c = o a b d ∧ o a c d = o b c d) ∨
      (o a b d = o a c d ∧ o a c d = o b c d))
    (hcap : ¬ ∃ D : Finset (Fin 8), D.card = 4 ∧
      ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → o i j k = false)
    (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) (hq : q ∈ quads) :
    ∀ cl ∈ quadCls q, sat (asg o) cl.1 cl.2 := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨hab, hbc, hcd⟩ := quads_sorted _ hq
  have hac := hab.trans hbc
  have hbd := hbc.trans hcd
  have e1 := asg_vid o hab hbc
  have e2 := asg_vid o hab hbd
  have e3 := asg_vid o hac hcd
  have e4 := asg_vid o hbc hcd
  intro cl hcl
  simp only [quadCls, List.mem_append, List.mem_filterMap, List.mem_singleton] at hcl
  rcases hcl with ⟨⟨x1, x2, x3, x4⟩, -, hp⟩ | rfl
  · by_cases hok : okPat x1 x2 x3 x4 = true
    · simp only [hok, if_true] at hp; cases hp
    · simp only [hok, Bool.false_eq_true, if_false, Option.some.injEq] at hp
      subst hp
      apply mkCl_sat
      by_contra hall
      push_neg at hall
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
        e1, e2, e3, e4] at hall
      obtain ⟨g1, g2, g3, g4⟩ := hall
      apply hok
      rw [← bool_ne_not g1, ← bool_ne_not g2, ← bool_ne_not g3, ← bool_ne_not g4]
      simp only [okPat, decide_eq_true_eq]
      exact hsig a b c d hab hbc hcd
  · apply mkCl_sat
    by_contra hall
    push_neg at hall
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
      e1, e2, e3, e4, ne_eq, Bool.not_eq_true] at hall
    obtain ⟨g1, g2, g3, g4⟩ := hall
    apply hcap
    refine ⟨{a, b, c, d}, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcd.ne]
      · simp [hbc.ne, hbd.ne]
      · simp [hab.ne, hac.ne, (hab.trans hbd).ne]
    · intro i hi j hj k hk hij hjk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
      rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
        rcases hk with rfl | rfl | rfl | rfl <;>
        first
        | assumption
        | (exfalso; simp only [Fin.lt_iff_val_lt_val] at *; omega)

theorem mem_trisOf {S : List (Fin 8)} {t : T3} :
    t ∈ trisOf S ↔ t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2 ∈ S ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  obtain ⟨i, j, k⟩ := t
  simp only [trisOf, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, h⟩
    split_ifs at h with h1
    · cases h; exact ⟨ha, hb, hc, h1⟩
  · rintro ⟨ha, hb, hc, h1, h2⟩
    exact ⟨i, ha, j, hb, k, hc, by rw [if_pos ⟨h1, h2⟩]⟩

theorem mem_midTris {S : List (Fin 8)} {j : Fin 8} {t : T3} :
    t ∈ midTris S j ↔ t.1 ∈ S ∧ t.2.1 = j ∧ t.2.2 ∈ S ∧ t.1 < j ∧ j < t.2.2 := by
  obtain ⟨i, j', k⟩ := t
  simp only [midTris, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, c, hc, h⟩
    split_ifs at h with h1
    · cases h; exact ⟨ha, rfl, hc, h1⟩
  · rintro ⟨ha, rfl, hc, h1, h2⟩
    exact ⟨i, ha, k, hc, by rw [if_pos ⟨h1, h2⟩]⟩

theorem asg_yv (o : Fin 8 → Fin 8 → Fin 8 → Bool) (S : Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8)
    (s p : Nat) (hS : fives.getD s (0, 0, 0, 0, 0) = S) (hp : p < 3) :
    asg o (yv s p) =
      ((midTris (elems5 S) ((elems5 S).getD (p + 1) 0)).any (fun t => !o t.1 t.2.1 t.2.2) &&
       (midTris (elems5 S) ((elems5 S).getD (p + 1) 0)).any (fun t => o t.1 t.2.1 t.2.2)) := by
  have h1 : ¬ (yv s p ≤ 56) := by unfold yv; omega
  have h2 : (yv s p - 57) / 3 = s := by unfold yv; omega
  have h3 : (yv s p - 57) % 3 = p := by unfold yv; omega
  unfold asg
  rw [if_neg h1, h2, h3, hS]

theorem fiveA (o : Fin 8 → Fin 8 → Fin 8 → Bool)
    (hcup : ¬ ∃ C : Finset (Fin 8), C.card = 5 ∧
      ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → o i j k = true)
    (hne : ∀ S : Finset (Fin 8), S.card = 5 → ∃ j ∈ S,
      (∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ o i j k = false) ∧
      (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧ o a j c = true))
    (x : (Fin 8 × Fin 8 × Fin 8 × Fin 8 × Fin 8) × Nat) (hx : x ∈ fives.zipIdx) :
    ∀ cl ∈ fiveCls x, sat (asg o) cl.1 cl.2 := by
  obtain ⟨⟨s0, s1, s2, s3, s4⟩, s⟩ := x
  obtain ⟨hS, h01, h12, h23, h34, hnd⟩ := fives_ok _ hx
  dsimp only at hS h01 h12 h23 h34 hnd
  have hvt : ∀ t ∈ trisOf (elems5 (s0, s1, s2, s3, s4)), asg o (vid t) = o t.1 t.2.1 t.2.2 := by
    intro t ht
    obtain ⟨-, -, -, h1, h2⟩ := mem_trisOf.1 ht
    exact asg_vid o h1 h2
  have hvm : ∀ j, ∀ t ∈ midTris (elems5 (s0, s1, s2, s3, s4)) j,
      asg o (vid t) = o t.1 t.2.1 t.2.2 := by
    intro j t ht
    obtain ⟨-, hj, -, h1, h2⟩ := mem_midTris.1 ht
    rw [← hj] at h1 h2
    exact asg_vid o h1 h2
  have hC : ((elems5 (s0, s1, s2, s3, s4)).toFinset).card = 5 := by
    rw [List.toFinset_card_of_nodup hnd]; rfl
  intro cl hcl
  simp only [fiveCls, List.mem_append, List.mem_singleton, List.mem_flatMap] at hcl
  rcases hcl with (rfl | ⟨p, hp, hcl⟩) | rfl
  · apply mkCl_sat
    by_contra hall
    push_neg at hall
    apply hcup
    refine ⟨_, hC, ?_⟩
    intro i hi j hj k hk hij hjk
    rw [List.mem_toFinset] at hi hj hk
    have ht : (i, j, k) ∈ trisOf (elems5 (s0, s1, s2, s3, s4)) :=
      mem_trisOf.2 ⟨hi, hj, hk, hij, hjk⟩
    have := hall (vid (i, j, k), false) (List.mem_map.2 ⟨_, ht, rfl⟩)
    rw [hvt _ ht] at this
    simpa using this
  · have hp3 : p < 3 := by simp at hp; omega
    have hy := asg_yv o _ s p hS hp3
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl
    · apply mkCl_sat
      cases hb : asg o (yv s p)
      · exact ⟨(yv s p, false), by simp, hb⟩
      · rw [hy] at hb
        simp only [Bool.and_eq_true, List.any_eq_true] at hb
        obtain ⟨⟨t, ht, hot⟩, -⟩ := hb
        refine ⟨(vid t, false), List.mem_cons_of_mem _ (List.mem_map.2 ⟨t, ht, rfl⟩), ?_⟩
        rw [hvm _ t ht]; simpa using hot
    · apply mkCl_sat
      cases hb : asg o (yv s p)
      · exact ⟨(yv s p, false), by simp, hb⟩
      · rw [hy] at hb
        simp only [Bool.and_eq_true, List.any_eq_true] at hb
        obtain ⟨-, ⟨t, ht, hot⟩⟩ := hb
        refine ⟨(vid t, true), List.mem_cons_of_mem _ (List.mem_map.2 ⟨t, ht, rfl⟩), ?_⟩
        rw [hvm _ t ht]; simpa using hot
  · apply mkCl_sat
    obtain ⟨j, hj, ⟨i, hi, k, hk, hij, hjk, hf⟩, ⟨a, ha, c, hc, haj, hjc, ht⟩⟩ := hne _ hC
    rw [List.mem_toFinset] at hj hi hk ha hc
    have key : ∃ p < 3, (elems5 (s0, s1, s2, s3, s4)).getD (p + 1) 0 = j := by
      have hj' := hj
      simp only [elems5, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj' hi hk
      rcases hj' with rfl | rfl | rfl | rfl | rfl
      · exfalso
        rcases hi with rfl | rfl | rfl | rfl | rfl <;>
          simp only [Fin.lt_def] at hij h01 h12 h23 h34 <;> omega
      · exact ⟨0, by norm_num, rfl⟩
      · exact ⟨1, by norm_num, rfl⟩
      · exact ⟨2, by norm_num, rfl⟩
      · exfalso
        rcases hk with rfl | rfl | rfl | rfl | rfl <;>
          simp only [Fin.lt_def] at hjk h01 h12 h23 h34 <;> omega
    obtain ⟨p, hp3, hpj⟩ := key
    refine ⟨(yv s p, true), ?_, ?_⟩
    · interval_cases p <;> simp
    · rw [asg_yv o _ s p hS hp3, hpj]
      simp only [Bool.and_eq_true, List.any_eq_true]
      exact ⟨⟨(i, j, k), mem_midTris.2 ⟨hi, rfl, hk, hij, hjk⟩, by simp [hf]⟩,
             ⟨(a, j, c), mem_midTris.2 ⟨ha, rfl, hc, haj, hjc⟩, by simp [ht]⟩⟩

theorem disj_all : ∀ cl ∈ L, cl.1 &&& cl.2 = 0 := by
  intro cl hcl
  have := List.all_eq_true.1 disj_ok cl hcl
  simpa using this

theorem hL_all (o : Fin 8 → Fin 8 → Fin 8 → Bool)
    (hsig : ∀ a b c d : Fin 8, a < b → b < c → c < d →
      (o a b c = o a b d ∧ o a b d = o a c d) ∨
      (o a b c = o a b d ∧ o a c d = o b c d) ∨
      (o a b d = o a c d ∧ o a c d = o b c d))
    (hcap : ¬ ∃ D : Finset (Fin 8), D.card = 4 ∧
      ∀ i ∈ D, ∀ j ∈ D, ∀ k ∈ D, i < j → j < k → o i j k = false)
    (hcup : ¬ ∃ C : Finset (Fin 8), C.card = 5 ∧
      ∀ i ∈ C, ∀ j ∈ C, ∀ k ∈ C, i < j → j < k → o i j k = true)
    (hne : ∀ S : Finset (Fin 8), S.card = 5 → ∃ j ∈ S,
      (∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ o i j k = false) ∧
      (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧ o a j c = true)) :
    ∀ cl ∈ L, cl.1 &&& cl.2 = 0 ∧ sat (asg o) cl.1 cl.2 := by
  intro cl hcl
  refine ⟨disj_all cl hcl, ?_⟩
  have h := hcl
  simp only [L, List.mem_append, List.mem_flatMap] at h
  rcases h with ⟨q, hq, hc⟩ | ⟨x, hx, hc⟩
  · exact quadA o hsig hcap q hq cl hc
  · exact fiveA o hcup hne x hx cl hc

theorem cert_ok : checkAll 10 10 1023 63 461 58 0x3fffeb6b407fc040406bab4040407eeb7bfffbbfffc072c02b2b4040002b404000407bab00404000006b4040004072f2feb2fef2c06abfffbfffffffeec5ffffffffbfffdffda1deedfffb6fdefbf7fffb85f47fff86b7edb9dbefbc3eddffdfed90f96c341a0dc25123e2d422351a8d4e8351e1dffdb41a9fb4034128c4fffefb6d07b76fb7db L [] cert = true := by decide +kernel

end Cert_E107_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R2_H2_R1_H2_R1.H1 := by
  intro o hsig hcap hcup
  by_contra hne'
  have hne : ∀ S : Finset (Fin 8), S.card = 5 → ∃ j ∈ S,
      (∃ i ∈ S, ∃ k ∈ S, i < j ∧ j < k ∧ o i j k = false) ∧
      (∃ a ∈ S, ∃ c ∈ S, a < j ∧ j < c ∧ o a j c = true) := by
    intro S hS
    by_contra h
    exact hne' ⟨S, hS, fun j hj hjj => h ⟨j, hj, hjj⟩⟩
  exact Cert_E107_R2_H2_R1_H2_R1_H1.refute _ _ _ _ _ _ _ _ [] _
    Cert_E107_R2_H2_R1_H2_R1_H1.cert_ok (Cert_E107_R2_H2_R1_H2_R1_H1.asg o)
    (Cert_E107_R2_H2_R1_H2_R1_H1.hL_all o hsig hcap hcup hne) (by simp)
