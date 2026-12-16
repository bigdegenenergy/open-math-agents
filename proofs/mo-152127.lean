import OMAStatements.S_mo_152127

open OMA.S_mo_152127

namespace OMA.P_mo_152127

theorem dvd_bound {p n : Nat} (hpos : 0 < n) (hlt : n < p) :
    ¬ (p ∣ n) :=
  fun hd => Nat.not_le_of_gt hlt (Nat.le_of_dvd hpos hd)

theorem small_fiber {p : Nat} (hp : 5 ≤ p) (f : KodairaFiber)
    (hf : ¬ isSplitMult f) : ¬ (p ∣ tamagawaOf f) := by
  apply dvd_bound
  all_goals
    cases f <;> simp only [isSplitMult, tamagawaOf] at hf ⊢ <;>
      first | exact False.elim (hf trivial) | omega | (split <;> omega)

theorem product_test (p : Nat) (hp : IsPrime p) (hp5 : 5 ≤ p)
    (fs : List KodairaFiber) :
    ¬ (p ∣ tamagawaProd fs) ↔ ∀ f, InList f fs → ¬ (p ∣ tamagawaOf f) := by
  induction fs with
  | nil =>
    exact ⟨fun _ _ h => False.elim h, fun _ => dvd_bound (n := 1) (by omega) (by omega)⟩
  | cons a as ih =>
    constructor
    · intro hn f hf hd
      change f = a ∨ InList f as at hf
      rcases hf with rfl | hf
      · exact hn (Nat.dvd_mul_right_of_dvd hd (tamagawaProd as))
      · exact ih.mp (fun h => hn (Nat.dvd_mul_left_of_dvd h (tamagawaOf a))) f hf hd
    · intro hn hd
      rcases hp.2 _ _ hd with h | h
      · exact hn a (Or.inl rfl) h
      · exact ih.mpr (fun f hf => hn f (Or.inr hf)) h

end OMA.P_mo_152127

open OMA.P_mo_152127

theorem OMA.solution : type_of% @OMA.S_mo_152127.main := by
  intro p fibers hp hp5
  have ht := product_test p hp hp5 fibers
  have hs : (¬ (p ∣ tamagawaProd fibers)) ↔
      ∀ (n : Nat) (hn : 1 ≤ n), InList (.multSplit n hn) fibers → ¬ (p ∣ n) := by
    constructor
    · intro h n hn hm
      exact ht.mp h (.multSplit n hn) hm
    · intro h
      apply ht.mpr
      intro f hf
      cases f <;> first | exact h _ _ hf | exact small_fiber hp5 _ (by simp [isSplitMult])
  refine ⟨hs, ?_, ?_⟩
  · intro h
    exact hs.mpr (fun n hn hm => dvd_bound hn (h n hn hm))
  · intro h
    exact ht.mpr (fun f hf => small_fiber hp5 f (h f hf))
