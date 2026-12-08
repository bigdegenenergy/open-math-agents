import OMAStatements.S_mo_322983
import Mathlib.Combinatorics.Hindman
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.Finset.Max

open OMA.S_mo_322983
open Filter

namespace OMA.P_mo_322983

instance : AddSemigroup (Ultrafilter ℕ+) := Ultrafilter.addSemigroup

lemma idemEq (p q : Ultrafilter ℕ+) : uadd p q = p + q := rfl

lemma tailIdem (x : Stream' ℕ+) :
    ∃ p : Ultrafilter ℕ+, p + p = p ∧ ∀ k, Hindman.FS (x.drop k) ∈ p := by
  let S : Set (Ultrafilter ℕ+) := ⋂ n, { U | ∀ᶠ m in U, m ∈ Hindman.FS (x.drop n) }
  have h := exists_idempotent_in_compact_add_subsemigroup ?_ S ?_ ?_ ?_
  · rcases h with ⟨U, hU, U_idem⟩
    exact ⟨U, U_idem, Set.mem_iInter.mp hU⟩
  · exact Ultrafilter.continuous_add_left
  · apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    · intro n U hU
      filter_upwards [hU]
      rw [← Stream'.drop_drop, ← Stream'.tail_eq_drop]
      exact Hindman.FS.tail _
    · intro n
      exact ⟨pure _, mem_pure.mpr <| Hindman.FS.head _⟩
    · exact (ultrafilter_isClosed_basic _).isCompact
    · intro n
      apply ultrafilter_isClosed_basic
  · exact IsClosed.isCompact (isClosed_iInter fun i => ultrafilter_isClosed_basic _)
  · intro U hU V hV
    rw [Set.mem_iInter] at *
    intro n
    rw [Set.mem_ofPred_eq, Ultrafilter.eventually_add]
    filter_upwards [hU n] with m hm
    obtain ⟨n', hn⟩ := Hindman.FS.add hm
    filter_upwards [hV (n' + n)] with m' hm'
    apply hn
    simpa only [Stream'.drop_drop, add_comm] using hm'

lemma intAdd (m n : ℕ+) : ((m+n : ℕ+) : ℤ) = (m : ℤ) + (n : ℤ) := rfl

lemma repr (x a : Stream' ℕ+) (m : ℕ+) (hm : m ∈ Hindman.FS a) :
    ∀ k, a = x.drop k → ∃ F : Finset ℕ, F.Nonempty ∧
      (∀ i ∈ F, k ≤ i) ∧ (m : ℤ) = ∑ i ∈ F, (x.get i : ℤ) := by
  induction hm with
  | head' a =>
    intro k h
    subst a
    exact ⟨{k}, by simp, by simp, by simp [Stream'.head_drop]⟩
  | tail' a m hm ih =>
    intro k h
    obtain ⟨F, hF, hb, he⟩ := ih (k+1) (by rw [h, Stream'.tail_drop'])
    exact ⟨F, hF, fun i hi => Nat.le_trans (Nat.le_succ _) (hb i hi), he⟩
  | cons' a m hm ih =>
    intro k h
    obtain ⟨F, hF, hb, he⟩ := ih (k+1) (by rw [h, Stream'.tail_drop'])
    have hk : k ∉ F := fun hk => Nat.not_succ_le_self k (hb k hk)
    refine ⟨insert k F, by simp, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact le_rfl
      · exact Nat.le_trans (Nat.le_succ _) (hb i hi)
    · rw [intAdd, he, Finset.sum_insert hk, h, Stream'.head_drop]

def B (A : Set ℕ+) (a : ℕ+) (b : ℤ) : Set ℕ+ :=
  {n | ∃ m ∈ A, (a : ℤ) * (n : ℤ) + b = (m : ℤ)}

lemma diagonal (p : Ultrafilter ℕ+) (hp : p + p = p)
    (C : ℕ → Set ℕ+) (hC : ∀ k, C k ∈ p) :
    ∃ x : ℕ → ℕ+, ∀ k F, F.Nonempty → (∀ i ∈ F, k ≤ i) →
      ∃ m ∈ C k, (m : ℤ) = ∑ i ∈ F, (x i : ℤ) := by
  classical
  have pick : ∀ s : {s : Set ℕ+ // s ∈ p},
      ∃ n ∈ s.val, {m | n + m ∈ s.val} ∈ p := by
    intro s
    have h : s.val ∈ p + p := by rw [hp]; exact s.property
    have h' : {n | {m | n + m ∈ s.val} ∈ p} ∈ p :=
      (Ultrafilter.eventually_add p p (· ∈ s.val)).mp h
    exact Ultrafilter.nonempty_of_mem (inter_mem s.property h')
  let elem (s : {s : Set ℕ+ // s ∈ p}) := (pick s).choose
  let next (k : ℕ) (s : {s : Set ℕ+ // s ∈ p}) : {s : Set ℕ+ // s ∈ p} :=
    ⟨(s.val ∩ {m | elem s + m ∈ s.val}) ∩ C (k+1),
      inter_mem (inter_mem s.property (pick s).choose_spec.2) (hC _)⟩
  let T : ℕ → {s : Set ℕ+ // s ∈ p} := Nat.rec ⟨C 0, hC 0⟩ next
  let x : ℕ → ℕ+ := fun k => elem (T k)
  have step (k : ℕ) : (T (k+1)).val = ((T k).val ∩ {m | x k + m ∈ (T k).val}) ∩ C (k+1) := rfl
  have mono : Antitone (fun k => (T k).val) :=
    antitone_nat_of_succ_le (fun k => by rw [step]; exact fun _ h => h.1.1)
  have subC (k : ℕ) : (T k).val ⊆ C k := by
    cases k with
    | zero => exact fun _ h => h
    | succ k => rw [step]; exact fun _ h => h.2
  have xT (k : ℕ) : x k ∈ (T k).val := (pick (T k)).choose_spec.1
  refine ⟨x, ?_⟩
  intro k F hn hb
  suffices ∀ (F : Finset ℕ), ∀ k, F.Nonempty → (∀ i ∈ F, k ≤ i) →
      ∃ m ∈ (T k).val, (m : ℤ) = ∑ i ∈ F, (x i : ℤ) by
    obtain ⟨m, hm, he⟩ := this F k hn hb
    exact ⟨m, subC k hm, he⟩
  intro G
  induction G using Finset.induction_on_min with
  | empty => simp
  | insert a G ha ih =>
    intro k hn hb
    have ka := hb a (Finset.mem_insert_self _ _)
    have na : a ∉ G := fun h => (lt_irrefl a) (ha a h)
    rw [Finset.sum_insert na]
    rcases G.eq_empty_or_nonempty with rfl | hg
    · exact ⟨x a, mono ka (xT a), by simp⟩
    · obtain ⟨m, hm, he⟩ := ih (a+1) hg (fun i hi => ha i hi)
      rw [step] at hm
      exact ⟨x a + m, mono ka hm.1.2, by rw [intAdd, he]⟩

end OMA.P_mo_322983

open OMA.P_mo_322983

theorem OMA.solution : type_of% @OMA.S_mo_322983.main := by
  classical
  intro A
  constructor
  · intro h x
    let s : Stream' ℕ+ := x
    obtain ⟨p, hp, htail⟩ := tailIdem s
    obtain ⟨A', hA', a, b, hab⟩ := h p ((idemEq p p).trans hp)
    refine ⟨a, b, fun k => ?_⟩
    obtain ⟨n, hn, hfs⟩ := Ultrafilter.nonempty_of_mem (inter_mem hA' (htail k))
    obtain ⟨F, hF, hK, he⟩ := repr s _ n hfs k rfl
    obtain ⟨m, hm, hEq⟩ := hab n hn
    change (n : ℤ) = ∑ i ∈ F, (x i : ℤ) at he
    exact ⟨F, hF, hK, m, hm, by rw [← he]; exact hEq⟩
  · intro h p hp
    by_contra! hh
    have hB (a : ℕ+) (b : ℤ) : B A a b ∉ p := by
      intro hb
      obtain ⟨n, hn, hne⟩ := hh (B A a b) hb a b
      obtain ⟨m, hm, he⟩ := hn
      exact hne m hm he
    let C (k : ℕ) : Set ℕ+ :=
      match Encodable.decode (α := ℕ+ × ℤ) k with
      | some (a,b) => (B A a b)ᶜ
      | none => Set.univ
    have hC (k : ℕ) : C k ∈ p := by
      unfold C
      split
      · exact Ultrafilter.compl_mem_iff_notMem.mpr (hB _ _)
      · exact univ_mem
    obtain ⟨x, hx⟩ := diagonal p ((idemEq p p).symm.trans hp) C hC
    obtain ⟨a, b, hab⟩ := h x
    let k := Encodable.encode (a,b)
    obtain ⟨F, hF, hK, m, hm, he⟩ := hab k
    obtain ⟨n, hn, hnEq⟩ := hx k F hF hK
    have hn' : n ∈ (B A a b)ᶜ := by
      simpa only [C, k, Encodable.encodek] using hn
    exact hn' ⟨m, hm, by rw [hnEq]; exact he⟩
