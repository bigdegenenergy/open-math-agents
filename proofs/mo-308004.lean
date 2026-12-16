import OMAStatements.S_mo_308004

open OMA.S_mo_308004
open Encodable
open Nat.Partrec (Code)

namespace OMA.P_mo_308004

noncomputable section

-- Each row is computable, and every total computable function occurs as a row.
def family (n : ℕ) : ℕ → ℕ := by
  classical
  exact if h : ∃ g : ℕ → ℕ, ∀ x, g x ∈ (Denumerable.ofNat Code n).eval x
    then h.choose else fun _ => 0

lemma family_computable (n : ℕ) : Computable (family n) := by
  unfold family
  split
  · rename_i h
    exact (Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨_, rfl⟩)).of_eq_tot h.choose_spec
  · exact Computable.const 0

lemma family_covers {g : ℕ → ℕ} (h : Computable g) : ∃ n, family n = g := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
  refine ⟨encode c, ?_⟩
  unfold family
  have he : ∀ x, g x ∈ (Denumerable.ofNat Code (encode c)).eval x := by simp [Denumerable.ofNat_encode, hc]
  rw [dif_pos ⟨g, he⟩]
  funext x
  exact Part.mem_unique ((Exists.choose_spec (show ∃ g' : ℕ → ℕ,
    ∀ x, g' x ∈ (Denumerable.ofNat Code (encode c)).eval x from ⟨g, he⟩)) x) (he x)

def aTable : Table := fun i => family i.unpair.1

-- A component is either a numbered function row or a row with every label.
-- Label zero in the latter rows serves as the marker.
def bColors (r s : ℕ) : ℕ :=
  if r % 2 = 0 then s.unpair.1
  else Nat.pair s.unpair.1 (family (r / 2) s.unpair.1) + 1

-- Node (r, 0) is the root of component r. Each other node has one
-- color on its diagonal and an edge to its root.
def matrix (colors : Table) (u v : ℕ) : ℕ :=
  if u.unpair.2 = 0 then 0
  else if u = v then colors u.unpair.1 (u.unpair.2 - 1) + 1
  else if v.unpair.2 = 0 ∧ v.unpair.1 = u.unpair.1 then 1 else 0

def bTable : Table := matrix bColors

def coreColors : Table := fun _ s => s.unpair.1

def core : Table := matrix coreColors

lemma matrix_computable {col : Table} (hc : Primrec₂ col) :
    Primrec₂ (matrix col) := by
  let u : ℕ × ℕ → ℕ × ℕ := fun p => p.1.unpair
  let v : ℕ × ℕ → ℕ × ℕ := fun p => p.2.unpair
  have hu : Primrec u := Primrec.unpair.comp Primrec.fst
  have hv : Primrec v := Primrec.unpair.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp hu) (Primrec.const 0))
    (Primrec.const 0) (Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd)
      (Primrec.succ.comp (hc.comp (Primrec.fst.comp hu)
        (Primrec.nat_sub.comp (Primrec.snd.comp hu) (Primrec.const 1))))
      (Primrec.ite ((Primrec.eq.comp (Primrec.snd.comp hv) (Primrec.const 0)).and
        (Primrec.eq.comp (Primrec.fst.comp hv) (Primrec.fst.comp hu)))
        (Primrec.const 1) (Primrec.const 0)))

lemma core_computable : Primrec₂ core :=
  matrix_computable (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))

structure TableEmbedding (B C : Table) where
  map : ℕ → ℕ
  inj : Function.Injective map
  preserve : ∀ u v, C (map u) (map v) = B u v

def mapNodes (row : ℕ → ℕ) (slot : Table) (u : ℕ) : ℕ :=
  Nat.pair (row u.unpair.1) (slot u.unpair.1 u.unpair.2)

def matrixEmbedding {d e : Table} (row : ℕ → ℕ) (slot : Table)
    (hr : Function.Injective row) (hs : ∀ r, Function.Injective (slot r))
    (hz : ∀ r s, slot r s = 0 ↔ s = 0)
    (hc : ∀ r s, s ≠ 0 → e (row r) (slot r s - 1) = d r (s - 1)) :
    TableEmbedding (matrix d) (matrix e) := by
  have hi : Function.Injective (mapNodes row slot) := by
    intro u v huv
    have h := congrArg Nat.unpair huv
    simp only [mapNodes, Nat.unpair_pair, Prod.mk.injEq] at h
    have h₁ := hr h.1
    have h₂ := hs _ (by simpa only [h₁] using h.2)
    simpa only [Nat.pair_unpair] using congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) (Prod.ext h₁ h₂)
  refine ⟨mapNodes row slot, hi, ?_⟩
  intro u v
  simp only [matrix, mapNodes, Nat.unpair_pair, hz, hr.eq_iff]
  change (if u.unpair.2 = 0 then 0 else if mapNodes row slot u = mapNodes row slot v
    then _ else _) = _
  simp only [hi.eq_iff]
  split
  · rfl
  · rename_i h
    rw [hc _ _ h]

def coreInB : TableEmbedding core bTable :=
  matrixEmbedding (fun r => 2 * r) (fun _ s => s)
    (by intro a b h; dsimp at h; omega) (fun _ => Function.injective_id)
    (fun _ _ => Iff.rfl) (by intros; simp [bColors, coreColors])

def targetRow (cutoff r : ℕ) : ℕ :=
  if r % 2 = 0 ∧ r / 2 < cutoff then r / 2 else cutoff + r

def targetSlot (r s : ℕ) : ℕ :=
  if r % 2 = 0 ∨ s = 0 then s
  else Nat.pair (bColors r (s - 1)) (s - 1) + 1

def bInCore (cutoff : ℕ) : TableEmbedding bTable core :=
  matrixEmbedding (targetRow cutoff) targetSlot (by
    intro u v h
    unfold targetRow at h
    split at h <;> split at h <;> omega) (by
    intro r u v h
    by_cases hr : r % 2 = 0
    · simpa [targetSlot, hr] using h
    · simp only [targetSlot, hr, false_or] at h
      split at h <;> split at h
      · omega
      · omega
      · omega
      · have hp := Nat.pair_eq_pair.mp (Nat.succ.inj h)
        omega) (by
    intro r s
    unfold targetSlot
    split <;> simp_all) (by
    intro r s hs
    by_cases hr : r % 2 = 0 <;> simp [coreColors, targetSlot, bColors, hr, hs])

lemma fix_core (n u : ℕ) (h : u.unpair.1 < n) :
    (bInCore n).map (coreInB.map u) = u := by
  change mapNodes (targetRow n) targetSlot (mapNodes (fun r => 2 * r) (fun _ s => s) u) = u
  have hd : (2 * u.unpair.1) / 2 = u.unpair.1 := by omega
  simp [mapNodes, targetRow, targetSlot, hd, h]

lemma diagram_map {B C : Table} (e : TableEmbedding B C) (l : List ℕ) :
    diagram C (l.map e.map) = diagram B l := by
  simp only [diagram, List.map_map, Function.comp_def, e.inj.eq_iff, e.preserve]

lemma holds_map {B C : Table} (e : TableEmbedding B C) {c k l}
    (h : Holds c B k l) : Holds c C k (l.map e.map) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.map e.map, by rw [← List.map_append, diagram_map]; exact hw⟩

-- A finite tuple of the computable substructure has the same existential
-- diagram there as in the full structure.
lemma core_holds_iff {c k l} :
    Holds c core k l ↔ Holds c bTable k (l.map coreInB.map) := by
  refine ⟨holds_map coreInB, ?_⟩
  intro h
  let n := l.sum + 1
  have hfix : (l.map coreInB.map).map (bInCore n).map = l := by
    rw [List.map_map]
    suffices List.map ((bInCore n).map ∘ coreInB.map) l = List.map id l by simpa using this
    apply List.map_congr_left
    intro u hu
    exact fix_core n u (by
      have h₁ := Nat.unpair_left_le u
      have h₂ : u ≤ l.sum := List.le_sum_of_mem hu
      dsimp [n]; omega)
  simpa only [hfix] using holds_map (bInCore n) h

lemma core_diagram_primrec : Primrec (diagram core) := by
  unfold diagram
  apply Primrec.list_map Primrec.id
  apply Primrec.list_map Primrec.fst
  exact (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide.pair
    (core_computable.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

abbrev ScanInput := (List ℕ × ℕ) × (List ℕ × ℕ × ℕ)

def scan (c : Code) (z : ScanInput) : Option ℕ :=
  let ((l, x), (w, y, t)) := z
  let d := diagram core (l ++ w)
  if c.evaln t (encode ([1, l.length], d)) = some 0 then some 0
  else if c.evaln t (encode ([3, l.length, x, y, 0], d)) = some 0 then some y else none

lemma scan_primrec (c : Code) : Primrec (scan c) := by
  let l : ScanInput → List ℕ := fun z => z.1.1
  let x : ScanInput → ℕ := fun z => z.1.2
  let w : ScanInput → List ℕ := fun z => z.2.1
  let y : ScanInput → ℕ := fun z => z.2.2.1
  let t : ScanInput → ℕ := fun z => z.2.2.2
  have hl : Primrec l := Primrec.fst.comp Primrec.fst
  have hx : Primrec x := Primrec.snd.comp Primrec.fst
  have hw : Primrec w := Primrec.fst.comp Primrec.snd
  have hy : Primrec y := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ht : Primrec t := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hd : Primrec fun z => diagram core (l z ++ w z) :=
    core_diagram_primrec.comp (Primrec.list_append.comp hl hw)
  have hlen := Primrec.list_length.comp hl
  have test {key : ScanInput → List ℕ} (hk : Primrec key) :
      PrimrecPred (fun z => c.evaln (t z) (encode (key z, diagram core (l z ++ w z))) = some 0) :=
    Primrec.eq.comp (Code.primrec_evaln.comp ((ht.pair (Primrec.const c)).pair
      (Primrec.encode.comp (hk.pair hd)))) (Primrec.const (some 0))
  apply Primrec.ite (test (Primrec.list_cons.comp (Primrec.const 1)
    (Primrec.list_cons.comp hlen (Primrec.const [])))) (Primrec.const (some 0))
  exact Primrec.ite (test (Primrec.list_cons.comp (Primrec.const 3)
    (Primrec.list_cons.comp hlen (Primrec.list_cons.comp hx
      (Primrec.list_cons.comp hy (Primrec.const [0])))))) (Primrec.option_some.comp hy)
    (Primrec.const none)

def scanCode (n : ℕ) : List ℕ × ℕ × ℕ :=
  (decode n).getD ([], 0, 0)

lemma scanCode_primrec : Primrec scanCode :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const _)

def searchCore (c : Code) (p : List ℕ × ℕ) : Part ℕ :=
  Nat.rfindOpt fun n => scan c (p, scanCode n)

lemma searchCore_partrec (c : Code) : Partrec (searchCore c) :=
  Partrec.rfindOpt ((scan_primrec c).comp (Primrec.fst.pair
    (scanCode_primrec.comp Primrec.snd))).to_comp.to₂

-- Any proposed interpretation would let the computable substructure
-- supply a computable list of all total computable functions.
lemma no_interpretation : ¬ EffectivelyInterpretable aTable bTable := by
  rintro ⟨c, realize, hneg, hsurj, _, hgraph⟩
  have coreDom (l : List ℕ) : dom c core l ↔ dom c bTable (l.map coreInB.map) := by
    simpa [dom] using (core_holds_iff (c := c) (k := [0, l.length]) (l := l))
  have coreOutside (l : List ℕ) : outside c core l ↔ outside c bTable (l.map coreInB.map) := by
    simpa [outside] using (core_holds_iff (c := c) (k := [1, l.length]) (l := l))
  have coreGraph (l : List ℕ) (x y : ℕ) :
      graph c core l x y false ↔ graph c bTable (l.map coreInB.map) x y false := by
    simpa [graph] using (core_holds_iff (c := c) (k := [3, l.length, x, y, 0]) (l := l))
  have htotal (p : List ℕ × ℕ) : (searchCore c p).Dom := by
    obtain ⟨l, x⟩ := p
    apply Nat.rfindOpt_dom.mpr
    by_cases hl : dom c core l
    · let y := aTable (realize (l.map coreInB.map)) x
      have hg := (coreGraph l x y).mpr (((hgraph _ ((coreDom l).mp hl) x y).1).mpr rfl)
      obtain ⟨w, hw⟩ := hg
      obtain ⟨t, ht⟩ := Code.evaln_complete.mp hw
      have hn : c.evaln t (encode ([1, l.length], diagram core (l ++ w))) ≠ some 0 := by
        intro h
        have ho : outside c core l := ⟨w, Code.evaln_sound (by simpa using h)⟩
        exact ((hneg _).mp ((coreOutside l).mp ho)) ((coreDom l).mp hl)
      refine ⟨encode (w, y, t), y, ?_⟩
      simp only [scanCode, encodek, Option.getD_some, scan, hn, if_false]
      change c.evaln t (encode ([3, l.length, x, y, 0], diagram core (l ++ w))) = some 0 at ht
      rw [ht, if_pos rfl]
      rfl
    · have ho := (coreOutside l).mpr ((hneg _).mpr (fun h => hl ((coreDom l).mpr h)))
      obtain ⟨w, hw⟩ := ho
      obtain ⟨t, ht⟩ := Code.evaln_complete.mp hw
      refine ⟨encode (w, (0 : ℕ), t), 0, ?_⟩
      change c.evaln t (encode ([1, l.length], diagram core (l ++ w))) = some 0 at ht
      simp only [scanCode, encodek, Option.getD_some, scan, ht, if_true, Option.mem_some_iff]
  let result (p : List ℕ × ℕ) := (searchCore c p).get (htotal p)
  have hresult : Computable result :=
    (searchCore_partrec c).of_eq_tot (fun p => Part.get_mem (htotal p))
  have result_spec (l : List ℕ) (hl : dom c core l) (x : ℕ) :
      result (l, x) = aTable (realize (l.map coreInB.map)) x := by
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec
      (show result (l, x) ∈ searchCore c (l, x) from Part.get_mem (htotal _))
    change result (l, x) ∈ scan c ((l, x), scanCode n) at hn
    generalize scanCode n = data at hn
    obtain ⟨w, y, t⟩ := data
    unfold scan at hn
    dsimp only at hn
    split at hn
    · rename_i h
      have ho : outside c core l := ⟨w, Code.evaln_sound (by simpa using h)⟩
      exact ((hneg _).mp ((coreOutside l).mp ho) ((coreDom l).mp hl)).elim
    · split at hn
      · rename_i h
        have hg : graph c core l x y false := ⟨w, Code.evaln_sound (by simpa using h)⟩
        have hv := (hgraph _ ((coreDom l).mp hl) x y).1.mp ((coreGraph l x y).mp hg)
        simpa only [hv] using (Option.mem_some_iff.mp hn).symm
      · simp at hn
  let enumerate (n : ℕ) := ((decode n : Option (List ℕ)).getD [], n)
  have hen : Computable enumerate :=
    ((Primrec.option_getD.comp Primrec.decode (Primrec.const [])).pair Primrec.id).to_comp
  let diagonal (n : ℕ) := result (enumerate n) + 1
  have hd : Computable diagonal := Computable.succ.comp (hresult.comp hen)
  obtain ⟨i, hi⟩ := family_covers hd
  let j := Nat.pair i 0
  have hj : aTable j = diagonal := by simpa [aTable, j] using hi
  obtain ⟨l, hl, hlval⟩ := hsurj j
  let k := l.map (bInCore 0).map
  have hk : dom c core k := by
    simpa [dom, k] using (holds_map (bInCore 0) (show Holds c bTable [0, l.length] l from hl))
  let n := encode k
  have hkn : enumerate n = (k, n) := by simp [enumerate, n]
  have hrow : aTable (realize (k.map coreInB.map)) n = diagonal n := by
    have hg := (hgraph l hl n (diagonal n)).1.mpr (by rw [hlval, hj])
    have hg' : graph c core k n (diagonal n) false := by
      simpa [graph, k] using (holds_map (bInCore 0)
        (show Holds c bTable [3, l.length, n, diagonal n, 0] l from hg))
    exact (hgraph _ ((coreDom k).mp hk) n (diagonal n)).1.mp
      ((coreGraph k n (diagonal n)).mp hg')
  have hdiag : diagonal n = diagonal n + 1 := by
    conv_lhs => rw [show diagonal n = result (enumerate n) + 1 by rfl]
    rw [hkn, result_spec k hk n, hrow]
  omega

def Uniform (f : (ℕ → ℕ) → ℕ →. ℕ) : Prop :=
  ∃ c : OracleCode, ∀ O n, c.eval O n = f O n

lemma uniform_pure {f : ℕ → ℕ} (hf : Computable f) :
    Uniform (fun _ n => Part.some (f n)) := by
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hf.partrec)
  exact ⟨.ordinary c, fun _ n => congrFun hc n⟩

lemma uniform_comp {f g : (ℕ → ℕ) → ℕ →. ℕ} (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun O n => g O n >>= f O) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨.comp a b, ?_⟩
  intro O n
  change (b.eval O n >>= a.eval O) = (g O n >>= f O)
  rw [hb O n, funext (ha O)]

lemma uniform_pair {f g : (ℕ → ℕ) → ℕ →. ℕ} (hf : Uniform f) (hg : Uniform g) :
    Uniform (fun O n => Nat.pair <$> f O n <*> g O n) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨.pair a b, by intro O n; simp [OracleCode.eval, ha, hb]⟩

lemma uniform_eq {f g : (ℕ → ℕ) → ℕ →. ℕ} (hf : Uniform f)
    (h : ∀ O n, f O n = g O n) : Uniform g := by
  obtain ⟨c, hc⟩ := hf
  exact ⟨c, fun O n => (hc O n).trans (h O n)⟩

def UniformTotal (f : (ℕ → ℕ) → ℕ → ℕ) : Prop :=
  Uniform (fun O n => Part.some (f O n))

lemma total_pure {f : ℕ → ℕ} (hf : Primrec f) : UniformTotal (fun _ => f) :=
  uniform_pure hf.to_comp

lemma total_pair {f g} (hf : UniformTotal f) (hg : UniformTotal g) :
    UniformTotal (fun O n => Nat.pair (f O n) (g O n)) :=
  uniform_eq (uniform_pair hf hg) (by
    intro O n
    change (Part.some (f O n)).map Nat.pair <*> Part.some (g O n) = _
    rw [Part.map_some]
    exact pure_seq _ _)

lemma total_comp {f g} (hf : UniformTotal f) (hg : UniformTotal g) :
    UniformTotal (fun O n => f O (g O n)) :=
  uniform_eq (uniform_comp hf hg) (by intro; simp)

lemma total_query : UniformTotal (fun O => O) := ⟨.query, fun _ _ => rfl⟩

def stageValue (x t row label edge : ℕ) : ℕ :=
  if row ≠ 0 then 1
  else if edge = 1 then
    if label = 1 then 1
    else if 2 ≤ label ∧ x ≤ t ∧ (label - 2).unpair.1 = x
      then (label - 2).unpair.2 + 1 else 0
  else 0

def rowIndex (n : ℕ) : ℕ := n.unpair.1.unpair.1

def witnessIndex (n : ℕ) : ℕ := n.unpair.2.unpair.1

def wires (O : ℕ → ℕ) (n : ℕ) : ℕ :=
  let r := rowIndex n
  let w := witnessIndex n
  Nat.pair n (Nat.pair (O (Nat.pair r r)) (Nat.pair (O (Nat.pair w w)) (O (Nat.pair w r))))

def response (n : ℕ) : ℕ :=
  let (p, q) := n.unpair
  stageValue p.unpair.1.unpair.2 p.unpair.2 q.unpair.1
    q.unpair.2.unpair.1 q.unpair.2.unpair.2

lemma wires_total : UniformTotal wires := by
  have hr : UniformTotal (fun _ => rowIndex) :=
    total_pure (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
  have hw : UniformTotal (fun _ => witnessIndex) :=
    total_pure (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  exact total_pair (total_pure Primrec.id)
    (total_pair (total_comp total_query (total_pair hr hr))
      (total_pair (total_comp total_query (total_pair hw hw))
        (total_comp total_query (total_pair hw hr))))

lemma response_primrec : Primrec response := by
  have hl := Primrec.fst.comp Primrec.unpair
  have hr := Primrec.snd.comp Primrec.unpair
  have hx := hr.comp (hl.comp hl)
  have ht := hr.comp hl
  have hrow := hl.comp hr
  have hlabel := hl.comp (hr.comp hr)
  have hedge := hr.comp (hr.comp hr)
  have hpair := Primrec.nat_sub.comp hlabel (Primrec.const 2)
  exact Primrec.ite ((Primrec.eq.comp hrow (Primrec.const 0)).not) (Primrec.const 1)
    (Primrec.ite (Primrec.eq.comp hedge (Primrec.const 1))
      (Primrec.ite (Primrec.eq.comp hlabel (Primrec.const 1)) (Primrec.const 1)
        (Primrec.ite ((Primrec.nat_le.comp (Primrec.const 2) hlabel).and
          ((Primrec.nat_le.comp hx ht).and (Primrec.eq.comp (hl.comp hpair) hx)))
          (Primrec.succ.comp (hr.comp hpair)) (Primrec.const 0))) (Primrec.const 0))

def stageNat (O : ℕ → ℕ) (n : ℕ) : ℕ := response (wires O n)

lemma stage_total : UniformTotal stageNat := by
  exact total_comp (f := fun _ => response) (g := wires) (total_pure response_primrec) wires_total

def findStage (O : ℕ → ℕ) (n : ℕ) : Part ℕ :=
  Nat.rfind fun t => Part.some (decide (stageNat O (Nat.pair n t) ≠ 0))

lemma uniform_min {f : (ℕ → ℕ) → ℕ → ℕ} (hf : UniformTotal f) :
    Uniform (fun O n => Nat.rfind fun t => Part.some (decide (f O (Nat.pair n t) ≠ 0))) := by
  let ready (z : ℕ) := if z = 0 then 1 else 0
  have hready : Primrec ready :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0)
  obtain ⟨c, hc⟩ := total_comp (f := fun _ => ready) (g := f) (total_pure hready) hf
  refine ⟨.search c, ?_⟩
  intro O n
  change (Nat.rfind fun t => (fun v => decide (v = 0)) <$> c.eval O (Nat.pair n t)) = _
  apply congrArg Nat.rfind
  funext t
  rw [hc]
  by_cases h : f O (Nat.pair n t) = 0 <;> simp [ready, h]

lemma uniform_findStage : Uniform findStage := uniform_min stage_total

def program (O : ℕ → ℕ) (n : ℕ) : Part ℕ :=
  (findStage O (Nat.pair n.unpair.1.unpair.1 n.unpair.2)).map (fun t =>
    stageNat O (Nat.pair (Nat.pair n.unpair.1.unpair.1 n.unpair.2) t) - 1)

set_option maxHeartbeats 1000000 in
lemma uniform_program : Uniform program := by
  have harg : Primrec fun (n : ℕ) => Nat.pair n.unpair.1.unpair.1 n.unpair.2 :=
    Primrec₂.natPair.comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.snd.comp Primrec.unpair)
  have hval : UniformTotal (fun O n => stageNat O n - 1) :=
    total_comp (f := fun _ n => n - 1) (g := stageNat)
      (total_pure (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))) stage_total
  have hr : Uniform (fun O n =>
      Nat.pair <$> Part.some n <*> findStage O n) :=
    uniform_pair (total_pure Primrec.id) uniform_findStage
  apply uniform_eq (uniform_comp (uniform_comp hval hr) (total_pure harg))
  intro O n
  have hmap (a : ℕ) : Nat.pair <$> Part.some a <*> findStage O a =
      (findStage O a).map (Nat.pair a) := by
    change (Part.some a).map Nat.pair <*> findStage O a = _
    rw [Part.map_some]
    exact pure_seq _ _
  simp only [Part.bind_eq_bind, Part.bind_some, hmap, Part.bind_some_eq_map,
    Part.map_map, Function.comp_def, program]

def copyTable (p : Equiv.Perm ℕ) : Table := fun i j => bTable (p i) (p j)

def oracle (p : Equiv.Perm ℕ) (n : ℕ) : ℕ := copyTable p n.unpair.1 n.unpair.2

lemma stage_eq (p : Equiv.Perm ℕ) (r x t : ℕ) :
    stageNat (oracle p) (Nat.pair (Nat.pair r x) t) =
      stageValue x t (copyTable p r r) (copyTable p t.unpair.1 t.unpair.1)
        (copyTable p t.unpair.1 r) := by
  simp [stageNat, response, wires, oracle, rowIndex, witnessIndex]

lemma diag_zero (p : Equiv.Perm ℕ) (r : ℕ) :
    copyTable p r r = 0 ↔ (p r).unpair.2 = 0 := by
  by_cases h : (p r).unpair.2 = 0 <;> simp [copyTable, bTable, matrix, h]

lemma edge_iff (p : Equiv.Perm ℕ) {r w : ℕ} (hr : (p r).unpair.2 = 0) :
    copyTable p w r = 1 ↔ (p w).unpair.2 ≠ 0 ∧ (p w).unpair.1 = (p r).unpair.1 := by
  by_cases hw : (p w).unpair.2 = 0
  · simp [copyTable, bTable, matrix, hw]
  have hn : p w ≠ p r := fun h => hw (h ▸ hr)
  simp [copyTable, bTable, matrix, hw, hn, hr, eq_comm]

lemma diag_label (p : Equiv.Perm ℕ) {w : ℕ} (hw : (p w).unpair.2 ≠ 0) :
    copyTable p w w = bColors (p w).unpair.1 ((p w).unpair.2 - 1) + 1 := by
  simp [copyTable, bTable, matrix, hw]

lemma witness_at (p : Equiv.Perm ℕ) {r : ℕ} (hr : (p r).unpair.2 = 0) (s : ℕ) :
    ∃ w, copyTable p w r = 1 ∧
      copyTable p w w = bColors (p r).unpair.1 s + 1 := by
  let w := p.symm (Nat.pair (p r).unpair.1 (s + 1))
  have hw : p w = Nat.pair (p r).unpair.1 (s + 1) := by simp [w]
  have hw' : (p w).unpair.2 ≠ 0 := by simp [hw]
  exact ⟨w, (edge_iff p hr).mpr ⟨hw', by simp [hw]⟩, by rw [diag_label p hw', hw]; simp⟩

lemma stage_value_function (x y t : ℕ) (ht : x ≤ t) :
    stageValue x t 0 (Nat.pair x y + 2) 1 = y + 1 := by
  simp [stageValue, ht, show Nat.pair x y + 2 ≠ 1 by omega]

lemma marker_exists (p : Equiv.Perm ℕ) (r : ℕ) (hr : (p r).unpair.2 = 0)
    (he : (p r).unpair.1 % 2 = 0) :
    ∃ t, ∀ x, stageNat (oracle p) (Nat.pair (Nat.pair r x) t) = 1 := by
  obtain ⟨w, hw, hl⟩ := witness_at p hr 0
  have hl' : copyTable p w w = 1 := by simpa [bColors, he] using hl
  refine ⟨Nat.pair w 0, fun x => ?_⟩
  rw [stage_eq]
  simp [stageValue, (diag_zero p r).mpr hr, hw, hl']

lemma stage_exists (p : Equiv.Perm ℕ) (r x : ℕ) :
    ∃ t, stageNat (oracle p) (Nat.pair (Nat.pair r x) t) ≠ 0 := by
  by_cases hr : (p r).unpair.2 = 0
  · by_cases he : (p r).unpair.1 % 2 = 0
    · obtain ⟨t, ht⟩ := marker_exists p r hr he
      exact ⟨t, by simp [ht]⟩
    · let y := family ((p r).unpair.1 / 2) x
      obtain ⟨w, hw, hl⟩ := witness_at p hr (Nat.pair x 0)
      have hl' : copyTable p w w = Nat.pair x y + 2 := by
        simpa [bColors, he, y, Nat.add_assoc] using hl
      refine ⟨Nat.pair w x, ?_⟩
      rw [stage_eq, Nat.unpair_pair, (diag_zero p r).mpr hr, hw, hl',
        stage_value_function x y _ (Nat.right_le_pair w x)]
      omega
  · have hd : copyTable p r r ≠ 0 := fun h => hr ((diag_zero p r).mp h)
    exact ⟨0, by simp [stage_eq, stageValue, hd]⟩

lemma findStage_dom (p : Equiv.Perm ℕ) (r x : ℕ) :
    (findStage (oracle p) (Nat.pair r x)).Dom := by
  obtain ⟨t, ht⟩ := stage_exists p r x
  exact Nat.rfind_dom.mpr ⟨t, by simpa using ht, fun {_} _ => Part.some_dom _⟩

def found (p : Equiv.Perm ℕ) (r x : ℕ) : ℕ :=
  (findStage (oracle p) (Nat.pair r x)).get (findStage_dom p r x)

def outputRow (p : Equiv.Perm ℕ) (r x : ℕ) : ℕ :=
  stageNat (oracle p) (Nat.pair (Nat.pair r x) (found p r x)) - 1

lemma found_nonzero (p : Equiv.Perm ℕ) (r x : ℕ) :
    stageNat (oracle p) (Nat.pair (Nat.pair r x) (found p r x)) ≠ 0 := by
  exact (by
    simpa [findStage] using Nat.rfind_spec
      (show found p r x ∈ findStage (oracle p) (Nat.pair r x) from Part.get_mem _))

lemma found_le (p : Equiv.Perm ℕ) (r x t : ℕ)
    (h : stageNat (oracle p) (Nat.pair (Nat.pair r x) t) ≠ 0) :
    found p r x ≤ t := by
  apply Nat.le_of_not_gt
  intro ht
  have hm := Nat.rfind_min (p := fun a =>
    Part.some (decide (stageNat (oracle p) (Nat.pair (Nat.pair r x) a) ≠ 0)))
    (show found p r x ∈ findStage (oracle p) (Nat.pair r x) from Part.get_mem _) ht
  simp [h] at hm

lemma outputRow_function (p : Equiv.Perm ℕ) (r : ℕ)
    (hr : (p r).unpair.2 = 0) (he : (p r).unpair.1 % 2 ≠ 0) :
    outputRow p r = family ((p r).unpair.1 / 2) := by
  funext x
  let t := found p r x
  let w := t.unpair.1
  have ht : stageValue x t (copyTable p r r) (copyTable p w w) (copyTable p w r) ≠ 0 := by
    simpa only [stage_eq] using found_nonzero p r x
  rw [(diag_zero p r).mpr hr] at ht
  have hl : copyTable p w r = 1 := by
    by_contra h
    simp [stageValue, h] at ht
  obtain ⟨hn, hrow⟩ := (edge_iff p hr).mp hl
  let a := ((p w).unpair.2 - 1).unpair.1
  let y := family ((p r).unpair.1 / 2) a
  have hc : copyTable p w w = Nat.pair a y + 2 := by
    rw [diag_label p hn, hrow]
    simp [bColors, he, a, y, Nat.add_assoc]
  have hac : a = x ∧ x ≤ t := by
    rw [hc, hl] at ht
    by_contra h
    simp [stageValue, show Nat.pair a y + 2 ≠ 1 by omega] at ht
    exact h ⟨ht.2, ht.1⟩
  change stageNat (oracle p) (Nat.pair (Nat.pair r x) t) - 1 = _
  rw [stage_eq]
  change stageValue x t (copyTable p r r) (copyTable p w w) (copyTable p w r) - 1 = _
  rw [(diag_zero p r).mpr hr, hc, hl]
  have hy : y = family ((p r).unpair.1 / 2) x := congrArg _ hac.1
  simp [hac.1, hy, stage_value_function x _ t hac.2]

lemma cutoff_primrec (f : ℕ → ℕ) (k : ℕ) :
    Primrec fun x => if x ≤ k then f x else 0 := by
  induction k with
  | zero =>
    exact (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
      (Primrec.const (f 0)) (Primrec.const 0)).of_eq (by intro x; split <;> simp_all)
  | succ k ih =>
    apply (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const (k + 1)))
      (Primrec.const (f (k + 1))) ih).of_eq
    intro x
    by_cases hx : x = k + 1
    · simp [hx]
    · have he : x ≤ k + 1 ↔ x ≤ k := by omega
      simp [hx, he]

-- On a component with the marker, all inputs past the marker stage return zero.
lemma outputRow_computable (p : Equiv.Perm ℕ) (r : ℕ) : Computable (outputRow p r) := by
  by_cases hr : (p r).unpair.2 = 0
  · by_cases he : (p r).unpair.1 % 2 = 0
    · obtain ⟨m, hm⟩ := marker_exists p r hr he
      apply (cutoff_primrec (outputRow p r) m).to_comp.of_eq
      intro x
      by_cases hx : x ≤ m
      · simp [hx]
      · let t := found p r x
        have ht : t ≤ m := found_le p r x m (by rw [hm]; decide)
        have hxt : ¬ x ≤ t := by omega
        have hn : stageValue x t (copyTable p r r) (copyTable p t.unpair.1 t.unpair.1)
            (copyTable p t.unpair.1 r) ≠ 0 := by
          simpa only [stage_eq] using found_nonzero p r x
        have h1 : outputRow p r x = 0 := by
          unfold outputRow
          rw [stage_eq]
          change stageValue x t (copyTable p r r) (copyTable p t.unpair.1 t.unpair.1)
            (copyTable p t.unpair.1 r) - 1 = 0
          rw [(diag_zero p r).mpr hr] at hn ⊢
          by_cases h : copyTable p t.unpair.1 r = 1 <;>
            by_cases h' : copyTable p t.unpair.1 t.unpair.1 = 1 <;>
            simp_all [stageValue]
        simp [hx, h1]
    · rw [outputRow_function p r hr he]
      exact family_computable _
  · apply (Computable.const 0).of_eq
    intro x
    have h : copyTable p r r ≠ 0 := fun h => hr ((diag_zero p r).mp h)
    simp [outputRow, stage_eq, stageValue, h]

lemma outputRow_range (p : Equiv.Perm ℕ) : Set.range (outputRow p) = Set.range family := by
  ext g
  constructor
  · rintro ⟨r, rfl⟩
    exact family_covers (outputRow_computable p r)
  · rintro ⟨i, rfl⟩
    let r := p.symm (Nat.pair (2 * i + 1) 0)
    have hp : p r = Nat.pair (2 * i + 1) 0 := by simp [r]
    have he : (2 * i + 1) % 2 ≠ 0 := by omega
    have hd : (2 * i + 1) / 2 = i := by omega
    exact ⟨r, by simpa [hp, hd] using outputRow_function p r (by simp [hp]) (by simpa [hp] using he)⟩

def repeatRows (f : Table) : Table := fun n => f n.unpair.1

lemma repeatRows_infinite (f : Table) {g : ℕ → ℕ} (hg : g ∈ Set.range f) :
    Infinite {i // repeatRows f i = g} := by
  obtain ⟨i, hi⟩ := hg
  let ins (n : ℕ) : {i // repeatRows f i = g} :=
    ⟨Nat.pair i n, by simpa [repeatRows] using hi⟩
  apply Infinite.of_injective ins
  intro m n h
  have he := congrArg Subtype.val h
  exact (Nat.pair_eq_pair.mp he).2

-- Repeating the rows makes every nonempty fiber countably infinite.
lemma repeatRows_equiv (f g : Table) (h : Set.range f = Set.range g) :
    ∃ e : Equiv.Perm ℕ, ∀ i, repeatRows g (e i) = repeatRows f i := by
  classical
  let Common := Set.range f
  let e₁ : (Σ y : Common, {i // repeatRows f i = y}) ≃ ℕ :=
    Equiv.sigmaSubtypeFiberEquiv _ _ (fun i => ⟨i.unpair.1, rfl⟩)
  let e₂ : (Σ y : Common, {i // repeatRows g i = y}) ≃ ℕ :=
    Equiv.sigmaSubtypeFiberEquiv _ _ (fun i => by change repeatRows g i ∈ Set.range f; rw [h]; exact ⟨i.unpair.1, rfl⟩)
  let fiber (y : Common) : {i // repeatRows f i = y} ≃ {i // repeatRows g i = y} := by
    letI := repeatRows_infinite f y.property
    have hy : (y : ℕ → ℕ) ∈ Set.range g := by rw [← h]; exact y.property
    letI := repeatRows_infinite g hy
    letI := Denumerable.ofEncodableOfInfinite {i // repeatRows f i = y}
    letI := Denumerable.ofEncodableOfInfinite {i // repeatRows g i = y}
    exact (Denumerable.eqv _).trans (Denumerable.eqv _).symm
  refine ⟨e₁.symm.trans ((Equiv.sigmaCongrRight fiber).trans e₂), ?_⟩
  intro i
  let s := e₁.symm i
  have hi : e₁ s = i := e₁.apply_symm_apply i
  change s.2.val = i at hi
  change repeatRows g (fiber s.1 s.2).val = repeatRows f i
  exact (fiber s.1 s.2).property.trans (hi ▸ s.2.property).symm

lemma strong_reduction : StronglyReducible aTable bTable := by
  obtain ⟨c, hc⟩ := uniform_program
  refine ⟨c, ?_⟩
  intro p
  obtain ⟨e, he⟩ := repeatRows_equiv (outputRow p) family (outputRow_range p)
  refine ⟨e, ?_⟩
  intro i x
  change repeatRows family (e i) x ∈ c.eval (oracle p) (Nat.pair i x)
  rw [he, hc]
  simp only [program, Nat.unpair_pair]
  exact (Part.mem_map_iff _).mpr ⟨found p i.unpair.1 x, Part.get_mem _, rfl⟩

end

end OMA.P_mo_308004

theorem OMA.solution : type_of% @OMA.S_mo_308004.main := by
  exact ⟨OMA.P_mo_308004.aTable, OMA.P_mo_308004.bTable,
    OMA.P_mo_308004.strong_reduction, OMA.P_mo_308004.no_interpretation⟩
