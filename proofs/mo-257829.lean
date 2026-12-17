import OMAStatements.S_mo_257829
import Mathlib

open OMA.S_mo_257829

namespace OMA.P_mo_257829

lemma tri_ge (n : Nat) : n ≤ tri n := by
  induction n with
  | zero => simp [tri]
  | succ k ih => show k + 1 ≤ tri k + (k + 1); omega

lemma tri_mono (a d : Nat) : tri a ≤ tri (a + d) := by
  induction d with
  | zero => simp
  | succ d ih => show tri a ≤ tri (a + d) + (a + d + 1); omega

lemma unpairStep_spec (z t : Nat) (h1 : tri t ≤ z) (h2 : z < tri (t + 1)) :
    ∀ d, unpairStep z (t + 1 + d) = (t - (z - tri t), z - tri t) := by
  intro d
  induction d with
  | zero =>
    show unpairStep z (t + 1) = _
    simp only [unpairStep]
    rw [if_pos ⟨h1, h2⟩]
  | succ d ih =>
    rw [show t + 1 + (d + 1) = (t + 1 + d) + 1 by omega]
    simp only [unpairStep]
    rw [if_neg, ih]
    intro h
    have := tri_mono (t + 1) d
    omega

lemma unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold unpair pair
  have hg := tri_ge (a + b)
  rw [show tri (a + b) + b + 1 = (a + b) + 1 + (tri (a + b) + b - (a + b)) by omega]
  rw [unpairStep_spec (tri (a + b) + b) (a + b) (by omega)
    (by show _ < tri (a + b) + (a + b + 1); omega)]
  simp only [Prod.mk.injEq]
  omega

lemma decAux (u : List Nat) : ∀ fuel, codeSeq u ≤ fuel → decodeSeqAux fuel (codeSeq u) = u := by
  induction u with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons x xs ih =>
    intro fuel h
    cases fuel with
    | zero => simp [codeSeq] at h
    | succ f =>
      have hp : codeSeq xs ≤ pair x (codeSeq xs) := by unfold pair; omega
      simp only [codeSeq] at h ⊢
      simp only [decodeSeqAux, unpair_pair]
      rw [ih f (by omega)]

lemma decode_code (u : List Nat) : decodeSeq (codeSeq u) = u := decAux u _ le_rfl

lemma prefixList_eq (α : Baire) (k : Nat) : prefixList α k = (List.range k).map α := by
  induction k with
  | zero => rfl
  | succ k ih => simp [prefixList, ih, List.range_succ]

lemma prefixList_length (α : Baire) (k : Nat) : (prefixList α k).length = k := by
  simp [prefixList_eq]

lemma PE (α β : Baire) (k : Nat) : prefixList α k = prefixList β k ↔ EqOnPrefix α β k := by
  rw [prefixList_eq, prefixList_eq, List.map_inj_left]
  simp [EqOnPrefix]

lemma EqOn_mono {α β : Baire} {m k : Nat} (h : EqOnPrefix α β m) (hk : k ≤ m) :
    EqOnPrefix α β k :=
  fun i hi => h i (by omega)

lemma U (f : Nat → Nat) {k k' a b : Nat} (h1 : f k = a + 1) (h2 : ∀ j, j < k → f j = 0)
    (h1' : f k' = b + 1) (h2' : ∀ j, j < k' → f j = 0) : a = b := by
  rcases Nat.lt_trichotomy k k' with h | h | h
  · have := h2' k h; omega
  · subst h; omega
  · have := h2 k' h; omega

lemma CL {e α β : Baire} (h : KleeneApplies e α β) (n : Nat) :
    ∃ k, ∀ α' β', EqOnPrefix α α' k → KleeneApplies e α' β' → β' n = β n := by
  obtain ⟨k, h1, h2⟩ := h n
  refine ⟨k, fun α' β' hE h' => ?_⟩
  obtain ⟨k', h1', h2'⟩ := h' n
  have hpre : ∀ j, j ≤ k → prefixList α' j = prefixList α j := fun j hj =>
    ((PE α α' j).2 (EqOn_mono hE hj)).symm
  exact (U (fun j => e (codeSeq (n :: prefixList α' j))) (k := k) (a := β n)
    (by show e (codeSeq (n :: prefixList α' k)) = β n + 1; rw [hpre k le_rfl]; exact h1)
    (fun j hj => by
      show e (codeSeq (n :: prefixList α' j)) = 0
      rw [hpre j (by omega)]; exact h2 j hj) h1' h2').symm

lemma CLbound {e α β : Baire} (h : KleeneApplies e α β) (m : Nat) :
    ∃ J, ∀ α' β', EqOnPrefix α α' J → KleeneApplies e α' β' → ∀ i, i < m → β' i = β i := by
  induction m with
  | zero => exact ⟨0, fun _ _ _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨J, hJ⟩ := ih
    obtain ⟨k, hk⟩ := CL h m
    refine ⟨max J k, fun α' β' hE h' i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact hJ α' β' (EqOn_mono hE (le_max_left _ _)) h' i hi
    · subst hi; exact hk α' β' (EqOn_mono hE (le_max_right _ _)) h'

def Det (Spec : Baire → Baire → Prop) (n : Nat) (l : List Nat) (y : Nat) : Prop :=
  ∀ α β, prefixList α l.length = l → Spec α β → β n = y

open Classical in
noncomputable def mk (Spec : Baire → Baire → Prop) : Baire := fun c =>
  match decodeSeq c with
  | [] => 0
  | n :: l => if h : ∃ y, Det Spec n l y then Classical.choose h + 1 else 0

open Classical in
lemma mk_apply (Spec : Baire → Baire → Prop) (n : Nat) (l : List Nat) :
    mk Spec (codeSeq (n :: l)) =
      if h : ∃ y, Det Spec n l y then Classical.choose h + 1 else 0 := by
  simp only [mk, decode_code]

open Classical in
lemma G (Spec : Baire → Baire → Prop) {α β : Baire} (hs : Spec α β)
    (hmod : ∀ n, ∃ j, ∀ α' β', EqOnPrefix α α' j → Spec α' β' → β' n = β n) :
    KleeneApplies (mk Spec) α β := by
  intro n
  obtain ⟨j, hj⟩ := hmod n
  have hex : ∃ j, ∃ y, Det Spec n (prefixList α j) y := by
    refine ⟨j, β n, fun α' β' hp hs' => hj α' β' ?_ hs'⟩
    rw [prefixList_length] at hp
    exact (PE α α' j).1 hp.symm
  refine ⟨Nat.find hex, ?_, ?_⟩
  · rw [mk_apply, dif_pos (Nat.find_spec hex)]
    have hc := Classical.choose_spec (Nat.find_spec hex)
    have := hc α β (by rw [prefixList_length]) hs
    omega
  · intro i hi
    rw [mk_apply, dif_neg (Nat.find_min hex hi)]

lemma Gf (F : Baire → Baire) (α : Baire)
    (hmod : ∀ n, ∃ j, ∀ α', EqOnPrefix α α' j → F α' n = F α n) :
    KleeneApplies (mk (fun a b => b = F a)) α (F α) :=
  G _ rfl (fun n => by
    obtain ⟨j, hj⟩ := hmod n
    exact ⟨j, fun α' β' hE hs => by rw [hs]; exact hj α' hE⟩)

lemma pB_even (β s : Baire) (m : Nat) : pairBaire β s (2 * m) = β m := by
  unfold pairBaire; rw [if_pos (by omega)]; congr 1; omega

lemma pB_odd (β s : Baire) (m : Nat) : pairBaire β s (2 * m + 1) = s m := by
  unfold pairBaire; rw [if_neg (by omega)]; congr 1; omega

lemma h0 (b : Nat) (s : Baire) : pairBaire (fun _ => b) s 0 = b := by
  simp [pairBaire]

def fidx (c : Nat) : Nat :=
  match decodeSeq c with
  | [] => 0
  | m :: l => codeSeq (2 * m :: l)

def gidx (c : Nat) : Nat :=
  match decodeSeq c with
  | [] => 0
  | m :: l => codeSeq ((2 * m + 1) :: l)

lemma fidx_code (m : Nat) (l : List Nat) : fidx (codeSeq (m :: l)) = codeSeq (2 * m :: l) := by
  simp only [fidx, decode_code]

lemma gidx_code (m : Nat) (l : List Nat) :
    gidx (codeSeq (m :: l)) = codeSeq ((2 * m + 1) :: l) := by
  simp only [gidx, decode_code]

def AF (e : Baire) : Baire := fun c => e (fidx c)
def AG (e : Baire) : Baire := fun c => e (gidx c)
def AOut (e : Baire) : Baire := pairBaire (AF e) (AG e)

def ind (k : Nat) : Baire := fun i => if i = k then 1 else 0

lemma ind_eq (k : Nat) : EqOnPrefix (fun _ => 0) (ind k) k := fun i hi => by
  simp [ind, show i ≠ k by omega]

lemma notWC : ¬ WC_N := by
  intro h
  obtain ⟨n, m, H⟩ := h (fun α n => (n = 0 ↔ ∀ i, α i = 0))
    (fun α => by
      by_cases hα : ∀ i, α i = 0
      · exact ⟨0, by simp [hα]⟩
      · exact ⟨1, by simp [hα]⟩) (fun _ => 0)
  have h0 := (H (fun _ => 0) (fun _ _ => rfl)).2 (fun _ => rfl)
  have h1 := (H (ind m) (ind_eq m)).1 h0 m
  simp [ind] at h1

lemma notAC10 : ¬ AC_10_cont := by
  intro h
  obtain ⟨e, he⟩ := h (fun α n => (n = 0 ↔ ∀ i, α i = 0))
    (fun α => by
      by_cases hα : ∀ i, α i = 0
      · exact ⟨0, by simp [hα]⟩
      · exact ⟨1, by simp [hα]⟩)
  obtain ⟨n, ⟨k, h1, h2⟩, hR⟩ := he (fun _ => 0)
  have hn : n = 0 := hR.2 (fun _ => rfl)
  obtain ⟨n', ⟨k', h1', h2'⟩, hR'⟩ := he (ind k)
  have hpre : ∀ j, j ≤ k → prefixList (ind k) j = prefixList (fun _ => 0) j := fun j hj =>
    ((PE _ _ j).2 (EqOn_mono (ind_eq k) hj)).symm
  have := U (fun j => e (codeSeq (prefixList (ind k) j))) (k := k) (a := n)
    (by show e (codeSeq (prefixList (ind k) k)) = n + 1; rw [hpre k le_rfl]; exact h1)
    (fun j hj => by
      show e (codeSeq (prefixList (ind k) j)) = 0
      rw [hpre j (by omega)]; exact h2 j hj) h1' h2'
  have := hR'.1 (by omega) k
  simp [ind] at this

lemma notAC11 : ¬ AC_11_cont := by
  intro h
  obtain ⟨e, he⟩ := h (fun α β => (β 0 = 0 ↔ ∀ i, α i = 0))
    (fun α => by
      by_cases hα : ∀ i, α i = 0
      · exact ⟨fun _ => 0, by simp [hα]⟩
      · exact ⟨fun _ => 1, by simp [hα]⟩)
  obtain ⟨β, hK, hR⟩ := he (fun _ => 0)
  obtain ⟨k, hk⟩ := CL hK 0
  obtain ⟨γ, hK', hR'⟩ := he (ind k)
  have h1 := hk (ind k) γ (ind_eq k) hK'
  have h2 := hR'.1 (by rw [h1]; exact hR.2 (fun _ => rfl)) k
  simp [ind] at h2

lemma notLPO (e : Baire) : ¬ RealizesLPO e := by
  intro h
  obtain ⟨b, s, hK, hR⟩ := h (fun _ => 0)
  obtain ⟨k, hk⟩ := CL hK 0
  obtain ⟨b', s', hK', hR'⟩ := h (ind k)
  have h1 := hk (ind k) _ (ind_eq k) hK'
  rw [h0, h0] at h1
  have hb : b ≠ 0 := by
    rcases hR with ⟨_, n, hn⟩ | ⟨hb, _⟩
    · exact (hn rfl).elim
    · exact hb
  rcases hR' with ⟨hb', _⟩ | ⟨_, hall⟩
  · omega
  · have := hall k; simp [ind] at this

lemma mem_prefix {α : Baire} {n x : Nat} (h : x ∈ prefixList α n) : ∃ a, a < n ∧ α a = x := by
  rw [prefixList_eq] at h
  obtain ⟨a, ha, hx⟩ := List.mem_map.1 h
  exact ⟨a, List.mem_range.1 ha, hx⟩

lemma prefix_mem (α : Baire) {a n : Nat} (h : a < n) : α a ∈ prefixList α n := by
  rw [prefixList_eq]
  exact List.mem_map.2 ⟨a, List.mem_range.2 h, rfl⟩

lemma prefix_succ_eq {α : Baire} {n : Nat} {u : List Nat} {x : Nat}
    (h : prefixList α (n + 1) = u ++ [x]) : prefixList α n = u ∧ α n = x := by
  have := List.append_inj' (show prefixList α n ++ [α n] = u ++ [x] from h) rfl
  exact ⟨this.1, by simpa using this.2⟩

lemma FT (hBI : BI_D) : FT_D := by
  intro P hP
  let P' : List Nat → Bool := fun u => P u || u.any (fun x => decide (1 < x))
  have hbar : IsDecBar P' := by
    intro α
    by_cases hb : IsBinSeq α
    · obtain ⟨n, hn⟩ := hP α hb
      exact ⟨n, by simp [P', hn]⟩
    · simp only [IsBinSeq, not_forall] at hb
      obtain ⟨i, hi⟩ := hb
      refine ⟨i + 1, ?_⟩
      have : (prefixList α (i+1)).any (fun x => decide (1 < x)) = true :=
        List.any_eq_true.2 ⟨α i, prefix_mem α (by omega), by simp; omega⟩
      simp [P', this]
  have := hBI P' (fun u => ∃ N, ∀ α, IsBinSeq α → prefixList α u.length = u →
      ∃ k, k ≤ N ∧ P (prefixList α k) = true) hbar ?_ ?_
  · obtain ⟨N, hN⟩ := this
    exact ⟨N, fun α hα => hN α hα rfl⟩
  · intro u hu
    simp only [P', Bool.or_eq_true] at hu
    rcases hu with hu | hu
    · exact ⟨u.length, fun α _ hpre => ⟨u.length, le_rfl, by rw [hpre]; exact hu⟩⟩
    · refine ⟨0, fun α hα hpre => ?_⟩
      obtain ⟨x, hx, hx1⟩ := List.any_eq_true.1 hu
      rw [← hpre] at hx
      obtain ⟨a, _, rfl⟩ := mem_prefix hx
      rcases hα a with h | h <;> simp [h] at hx1
  · intro u hu
    obtain ⟨N0, h0⟩ := hu 0
    obtain ⟨N1, h1⟩ := hu 1
    refine ⟨max N0 N1, fun α hα hpre => ?_⟩
    have hs : prefixList α (u ++ [α u.length]).length = u ++ [α u.length] := by
      simp only [List.length_append, List.length_singleton]
      show prefixList α u.length ++ [α u.length] = _
      rw [hpre]
    rcases hα u.length with h | h
    · rw [h] at hs
      obtain ⟨k, hk, hP⟩ := h0 α hα hs
      exact ⟨k, le_trans hk (le_max_left _ _), hP⟩
    · rw [h] at hs
      obtain ⟨k, hk, hP⟩ := h1 α hα hs
      exact ⟨k, le_trans hk (le_max_right _ _), hP⟩

lemma ext_prefix (u : List Nat) : prefixList (fun i => u.getD i 0) u.length = u := by
  rw [prefixList_eq]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [h2]

lemma boundedBI (P : List Nat → Bool) (Q : List Nat → Prop) (hb : IsBoundedDecBar P)
    (hbase : ∀ u, P u = true → Q u) (hh : IsHereditary Q) : Q [] := by
  obtain ⟨N, hN⟩ := hb
  have key : ∀ d u, N < u.length + d → (∀ α, prefixList α u.length = u →
      ∃ k, u.length ≤ k ∧ k ≤ N ∧ P (prefixList α k) = true) → Q u := by
    intro d
    induction d with
    | zero =>
      intro u hu hS
      obtain ⟨k, hk1, hk2, _⟩ := hS _ (ext_prefix u)
      omega
    | succ d ih =>
      intro u hu hS
      by_cases hPu : P u = true
      · exact hbase u hPu
      · apply hh u
        intro x
        apply ih (u ++ [x]) (by simp; omega)
        intro α hα
        simp only [List.length_append, List.length_singleton] at hα ⊢
        obtain ⟨hα1, _⟩ := prefix_succ_eq hα
        obtain ⟨k, hk1, hk2, hk3⟩ := hS α hα1
        refine ⟨k, ?_, hk2, hk3⟩
        rcases Nat.eq_or_lt_of_le hk1 with h | h
        · subst h; rw [hα1] at hk3; exact absurd hk3 hPu
        · omega
  exact key (N + 1) [] (by simp) (fun α _ => by
    obtain ⟨k, hk, hP⟩ := hN α
    exact ⟨k, Nat.zero_le _, hk, hP⟩)

end OMA.P_mo_257829

open OMA.P_mo_257829

theorem OMA.solution : type_of% @OMA.S_mo_257829.main := by
  refine ⟨⟨decode_code, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, fun e h => h⟩,
    ⟨fun h => (notAC11 h).elim, fun h => (notAC10 h).elim, fun h => (notWC h).elim,
      fun h => (notAC11 h).elim⟩, ⟨FT, boundedBI, ?_⟩, notLPO⟩
  · exact fun α β => ⟨funext fun n => pB_even α β n, funext fun n => pB_odd α β n⟩
  · rintro e α y₁ y₂ ⟨k, h1, h2⟩ ⟨k', h1', h2'⟩
    exact U (fun j => e (codeSeq (prefixList α j))) h1 h2 h1' h2'
  · intro e α β₁ β₂ h1 h2
    funext n
    obtain ⟨k, a1, a2⟩ := h1 n
    obtain ⟨k', b1, b2⟩ := h2 n
    exact U (fun j => e (codeSeq (n :: prefixList α j))) a1 a2 b1 b2
  · exact ⟨mk (fun a b => b = (fun x => x) a), fun α =>
      Gf (fun x => x) α (fun n => ⟨n + 1, fun α' hE => (hE n (by omega)).symm⟩)⟩
  · intro β₀
    exact ⟨mk (fun a b => b = (fun _ => β₀) a), fun α =>
      Gf (fun _ => β₀) α (fun n => ⟨0, fun _ _ => rfl⟩)⟩
  · refine ⟨mk (fun a b => b = fstBaire a), mk (fun a b => b = sndBaire a), ?_, ?_⟩
    · intro α β
      have := Gf fstBaire (pairBaire α β)
        (fun n => ⟨2 * n + 1, fun α' hE => (hE (2 * n) (by omega)).symm⟩)
      rwa [show fstBaire (pairBaire α β) = α from funext fun n => pB_even α β n] at this
    · intro α β
      have := Gf sndBaire (pairBaire α β)
        (fun n => ⟨2 * n + 2, fun α' hE => (hE (2 * n + 1) (by omega)).symm⟩)
      rwa [show sndBaire (pairBaire α β) = β from funext fun n => pB_odd α β n] at this
  · intro e₁ e₂
    refine ⟨mk (fun α β => ∃ β1 β2, KleeneApplies e₁ α β1 ∧ KleeneApplies e₂ α β2 ∧
      β = pairBaire β1 β2), fun α β₁ β₂ h1 h2 => G _ ⟨β₁, β₂, h1, h2, rfl⟩ (fun n => ?_)⟩
    obtain ⟨k1, hk1⟩ := CL h1 (n / 2)
    obtain ⟨k2, hk2⟩ := CL h2 (n / 2)
    refine ⟨max k1 k2, ?_⟩
    rintro α' β' hE ⟨β1', β2', h1', h2', rfl⟩
    unfold pairBaire
    split_ifs
    · exact hk1 α' β1' (EqOn_mono hE (le_max_left _ _)) h1'
    · exact hk2 α' β2' (EqOn_mono hE (le_max_right _ _)) h2'
  · intro e₁ e₂
    refine ⟨mk (fun α γ => ∃ β, KleeneApplies e₂ α β ∧ KleeneApplies e₁ β γ),
      fun α β γ h2 h1 => G _ ⟨β, h2, h1⟩ (fun n => ?_)⟩
    obtain ⟨k1, hk1⟩ := CL h1 n
    obtain ⟨J, hJ⟩ := CLbound h2 k1
    refine ⟨J, ?_⟩
    rintro α' γ' hE ⟨β', h2', h1'⟩
    exact hk1 β' γ' (fun i hi => (hJ α' β' hE h2' i hi).symm) h1'
  · refine ⟨mk (fun a b => b = AOut a), fun R e hR => ⟨AOut e, ?_, AF e, AG e, rfl, ?_⟩⟩
    · refine Gf AOut e (fun n => ⟨max (fidx (n / 2)) (gidx (n / 2)) + 1, fun e' hE => ?_⟩)
      unfold AOut pairBaire AF AG
      split_ifs
      · exact (hE _ (by omega)).symm
      · exact (hE _ (by omega)).symm
    · intro α
      obtain ⟨β, s, hK, hR'⟩ := hR α
      refine ⟨β, s, fun m => ?_, fun m => ?_, hR'⟩
      · obtain ⟨k, a1, a2⟩ := hK (2 * m)
        refine ⟨k, ?_, fun j hj => ?_⟩
        · show e (fidx (codeSeq (m :: prefixList α k))) = _
          rw [fidx_code, a1, pB_even]
        · show e (fidx (codeSeq (m :: prefixList α j))) = _
          rw [fidx_code]; exact a2 j hj
      · obtain ⟨k, a1, a2⟩ := hK (2 * m + 1)
        refine ⟨k, ?_, fun j hj => ?_⟩
        · show e (gidx (codeSeq (m :: prefixList α k))) = _
          rw [gidx_code, a1, pB_odd]
        · show e (gidx (codeSeq (m :: prefixList α j))) = _
          rw [gidx_code]; exact a2 j hj
  · intro R e hR α
    obtain ⟨n, s, hK, -⟩ := hR α
    obtain ⟨k, hk⟩ := CL hK 0
    refine ⟨n, k, fun β hE => ?_⟩
    obtain ⟨n', s', hK', hR'⟩ := hR β
    have := hk β _ hE hK'
    rw [h0, h0] at this
    subst this
    exact ⟨s', hK', hR'⟩
  · intro hBI P e_bar Q hbar hb hh
    refine hBI P (fun u => ∃ r, Q r u) (fun α => ?_) hb hh
    obtain ⟨n, _, hn⟩ := hbar α
    exact ⟨n, hn⟩
