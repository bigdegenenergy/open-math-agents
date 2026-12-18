import OMAStatements.S_mo_437082
import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Data.List.OfFn

open OMA.S_mo_437082
namespace OMA.P_mo_437082

def agr (n : Nat) (x y : Cantor) : Prop := ∀ i < n, x i = y i
def nd (A : Cantor → Prop) : Prop :=
  ∀ n x, ∃ m y, n ≤ m ∧ agr n x y ∧ ∀ z, agr m y z → ¬ A z

lemma list_nd {A : Cantor → Prop} (h : IsNowhereDense A) : nd A := by
  intro n x
  let s := List.ofFn (fun i : Fin n => x i)
  obtain ⟨t, ht⟩ := h s
  let l := s ++ t
  let y : Cantor := fun i => l[i]?.getD false
  have hl : n ≤ l.length := by simp [l, s]
  have hy : cyl l y := by
    intro i hi
    simp [y, List.getElem?_eq_getElem hi]
  refine ⟨l.length, y, hl, ?_, ?_⟩
  · intro i hi
    rw [hy i (lt_of_lt_of_le hi hl), List.getElem_append_left (by simpa [s] using hi)]
    simp [s]
  · exact fun z hz => ht z (fun i hi => (hz i hi).symm.trans (hy i hi))

def patch (n : Nat) (a x : Cantor) : Cantor := fun i => if i < n then a i else x i

lemma nd_patch {A : Cantor → Prop} (h : nd A) (n : Nat) (a : Cantor) :
    nd (fun x => A (patch n a x)) := by
  intro k x
  obtain ⟨m, y, hm, hy, hav⟩ := h (max k n) (patch n a x)
  refine ⟨m, patch n x y, le_trans (le_max_left ..) hm, ?_, ?_⟩
  · intro i hi
    have hh := hy i (lt_of_lt_of_le hi (le_max_left k n))
    by_cases hn : i < n <;> simp_all [patch]
  · intro z hz
    apply hav
    intro i hi
    have hh := hz i hi
    by_cases hn : i < n
    · have hy' := hy i (lt_of_lt_of_le hn (le_max_right k n))
      simpa [patch, hn] using hy'.symm
    · simpa [patch, hn] using hh

lemma avoid (F : Nat → Cantor → Prop) (hF : ∀ j, nd (F j)) :
    ∃ x, ∀ j, ¬ F j x := by
  classical
  let step (j : Nat) (p : Nat × Cantor) :=
    Classical.choose (hF j (max (j + 1) p.1) p.2)
  let pt (j : Nat) (p : Nat × Cantor) :=
    Classical.choose (Classical.choose_spec (hF j (max (j + 1) p.1) p.2))
  let f : Nat → Nat × Cantor := Nat.rec (0, fun _ => false) (fun j p => (step j p, pt j p))
  have hf (j : Nat) : max (j + 1) (f j).1 ≤ (f (j + 1)).1 ∧
      agr (max (j + 1) (f j).1) (f j).2 (f (j + 1)).2 ∧
      ∀ z, agr (f (j + 1)).1 (f (j + 1)).2 z → ¬ F j z :=
    Classical.choose_spec (Classical.choose_spec (hF j _ (f j).2))
  have stable (i j : Nat) (hi : i < (f j).1) (k : Nat) (hk : j ≤ k) :
      (f j).2 i = (f k).2 i := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hc : Monotone (fun t => (f t).1) :=
        monotone_nat_of_le_succ (fun t => le_trans (le_max_right ..) (hf t).1)
      exact ih.trans ((hf k).2.1 i (lt_of_lt_of_le hi (le_trans (hc hk) (le_max_right ..))))
  refine ⟨fun i => (f (i + 1)).2 i, fun j => (hf j).2.2 _ ?_⟩
  intro i hi
  have hi' : i < (f (i + 1)).1 := lt_of_lt_of_le (Nat.lt_succ_self i)
    (le_trans (le_max_left ..) (hf i).1)
  rcases le_total (j + 1) (i + 1) with hl | hl
  · exact stable i (j + 1) hi _ hl
  · exact (stable i (i + 1) hi' _ hl).symm

lemma constant_off {g : Cantor → Bool} (hg : ∀ x y, E0 x y → g x = g y)
    (h : HasBaireProperty (fun x => g x = true)) :
    ∃ b : Bool, ∃ F : Nat → Cantor → Prop, (∀ j, nd (F j)) ∧
      ∀ x, g x ≠ b → ∃ j, F j x := by
  classical
  obtain ⟨U, ho, F, hF, hcover⟩ := h
  by_cases hu : ∃ a, U a
  · obtain ⟨a, ha⟩ := hu
    obtain ⟨s, hs, hU⟩ := ho a ha
    refine ⟨true, fun j x => F j (patch s.length a x),
      fun j => nd_patch (list_nd (hF j)) _ _, ?_⟩
    intro x hx
    apply hcover
    right
    refine ⟨hU _ (fun i hi => by simpa [patch, hi] using hs i hi), ?_⟩
    change g (patch s.length a x) ≠ true
    rwa [hg (patch s.length a x) x ⟨s.length, fun i hi => if_neg (Nat.not_lt.mpr hi)⟩]
  · refine ⟨false, F, fun j => list_nd (hF j), ?_⟩
    intro x hx
    exact hcover x (Or.inl ⟨by cases h : g x <;> simp_all, fun h => hu ⟨x, h⟩⟩)

lemma e0_equiv : IsEquivRel E0 :=
  ⟨fun _ => ⟨0, fun _ _ => rfl⟩,
    fun ⟨n, h⟩ => ⟨n, fun i hi => (h i hi).symm⟩,
    fun ⟨n, h⟩ ⟨m, h'⟩ => ⟨max n m, fun i hi =>
      (h i (le_trans (le_max_left ..) hi)).trans (h' i (le_trans (le_max_right ..) hi))⟩⟩

lemma no_inj (bp : AllBaireProperty) : ¬ ∃ f : Quot E0 → Cantor, Function.Injective f := by
  classical
  rintro ⟨f, hf⟩
  let g (i : Nat) (x : Cantor) := f (Quot.mk E0 x) i
  have hg (i : Nat) := constant_off (g := g i) (fun x y h =>
    congrArg (fun q => f q i) (Quot.sound h)) (bp _)
  choose b F hF hcover using hg
  let G (j : Nat) := F (Nat.unpair j).1 (Nat.unpair j).2
  obtain ⟨x, hx⟩ := avoid G (fun j => hF _ _)
  let T (k : Nat) (y : Cantor) := ∀ i ≥ k, x i = y i
  have hT (k : Nat) : nd (T k) := by
    intro n z
    let i := max n k
    let y : Cantor := fun j => if j = i then !x j else z j
    refine ⟨i + 1, y, by dsimp [i]; omega, ?_, ?_⟩
    · intro j hj
      have hji : j ≠ i := by dsimp [i]; omega
      simp [y, hji]
    · intro w hw ht
      have he := hw i (Nat.lt_succ_self i)
      have he' := ht i (le_max_right n k)
      simp [y, ← he'] at he
  obtain ⟨y, hy⟩ := avoid (fun j => Nat.casesOn (Nat.unpair j).1
      (G (Nat.unpair j).2) (fun _ => T (Nat.unpair j).2)) (fun j => by
    cases (Nat.unpair j).1 with
    | zero => exact hF _ _
    | succ _ => exact hT _)
  have heq : f (Quot.mk E0 x) = f (Quot.mk E0 y) := by
    funext i
    change g i x = g i y
    have hxb : g i x = b i := by
      by_contra hn
      obtain ⟨j, hj⟩ := hcover i x hn
      exact hx (Nat.pair i j) (by simpa [G, Nat.unpair_pair] using hj)
    rw [hxb]
    symm
    by_contra hn
    obtain ⟨j, hj⟩ := hcover i y hn
    exact hy (Nat.pair 0 (Nat.pair i j)) (by simpa [G, Nat.unpair_pair] using hj)
  letI : Setoid Cantor := ⟨E0, e0_equiv.1, e0_equiv.2.1, e0_equiv.2.2⟩
  have he : E0 x y := Quotient.exact (hf heq)
  obtain ⟨k, hk⟩ := he
  exact hy (Nat.pair 1 k) (by simpa [Nat.unpair_pair] using hk)

end OMA.P_mo_437082

open OMA.P_mo_437082

theorem OMA.solution : type_of% @OMA.S_mo_437082.main := by
  classical
  letI : Setoid Cantor := ⟨E0, e0_equiv.1, e0_equiv.2.1, e0_equiv.2.2⟩
  let enc (x : Cantor) : Cantor := fun i => x (Nat.unpair i).1
  let e (x : Cantor) := Quot.mk E0 (enc x)
  have he : Function.Injective e := by
    intro x y h
    have h' : E0 (enc x) (enc y) := Quotient.exact h
    obtain ⟨n, hn⟩ := h'
    funext i
    simpa [enc, Nat.unpair_pair] using hn (Nat.pair i n) (Nat.right_le_pair i n)
  refine ⟨?_, ⟨e, he⟩, ?_, ?_⟩
  · rintro _ _ X _ ⟨R, _, _, hn⟩
    exact hn ⟨Quot.out, fun _ _ h => by simpa only [Quot.out_eq] using congrArg (Quot.mk R) h⟩
  · intro _ _
    exact Function.Embedding.schroeder_bernstein
      (f := fun (A : Cantor → Prop) q => ∃ x, e x = q ∧ A x)
      (g := fun (B : Quot E0 → Prop) x => B (Quot.mk E0 x))
      (fun A B h => funext fun x => propext (by
        have h' := congrFun h (e x)
        simpa only [he.eq_iff, exists_eq_left] using iff_of_eq h'))
      (fun A B h => funext fun q => Quot.inductionOn q (congrFun h))
  · exact fun _ _ bp => ⟨no_inj bp, ⟨E0, e0_equiv, ⟨e, he⟩, no_inj bp⟩⟩
