import OMAStatements.S_mo_311019

open OMA.S_mo_311019

namespace OMA.P_mo_311019

theorem part1a {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ) (H : ℙ.P → Prop)
    (hH : IsGeneric ℙ H) : IsGeneric ℚ (projFilter π H) := by
  obtain ⟨⟨hT, hU, hD⟩, hGen⟩ := hH
  refine ⟨⟨⟨ℙ.top, hT, by rw [π.map_top]; exact ℚ.le_refl _⟩, ?_, ?_⟩, ?_⟩
  · intro p q ⟨p', hp', hle⟩ hpq
    exact ⟨p', hp', ℚ.le_trans hle hpq⟩
  · intro p q ⟨p1, h1, l1⟩ ⟨p2, h2, l2⟩
    obtain ⟨r, hr, r1, r2⟩ := hD h1 h2
    exact ⟨π.proj r, ⟨r, hr, ℚ.le_refl _⟩, ℚ.le_trans (π.mono r1) l1,
      ℚ.le_trans (π.mono r2) l2⟩
  · intro q D ⟨p0, hp0, hle⟩ hDense
    have hD' : IsDenseBelow ℙ p0 (fun r => ∃ d, D d ∧ ℚ.le (π.proj r) d) := by
      intro p hp
      obtain ⟨d, hd, hDd⟩ := hDense (π.proj p) (ℚ.le_trans (π.mono hp) hle)
      obtain ⟨r, hr, hrd⟩ := π.lift p d hd
      exact ⟨r, hr, d, hDd, hrd⟩
    obtain ⟨r, hr, d, hDd, hrd⟩ := hGen p0 _ hp0 hD'
    exact ⟨d, ⟨r, hr, hrd⟩, hDd⟩

theorem part1b {ℙ ℚ : ForcingPoset} (π : ForcingProjection ℙ ℚ) (G : ℚ.P → Prop)
    (hG : IsGeneric ℚ G) (H : (QuotientPoset π G hG.1.1).P → Prop)
    (hH : IsGeneric (QuotientPoset π G hG.1.1) H) :
    IsGeneric ℙ (liftFilter π G hG.1.1 H) := by
  obtain ⟨⟨hT, hU, hD⟩, hGen⟩ := hH
  refine ⟨⟨⟨_, hT⟩, ?_, ?_⟩, ?_⟩
  · intro p q ⟨hp, hHp⟩ hpq
    have hq : G (π.proj q) := hG.1.2.1 hp (π.mono hpq)
    exact ⟨hq, hU (q := ⟨q, hq⟩) hHp hpq⟩
  · intro p q ⟨hp, hHp⟩ ⟨hq, hHq⟩
    obtain ⟨r, hr, r1, r2⟩ := hD hHp hHq
    exact ⟨r.1, ⟨r.2, hr⟩, r1, r2⟩
  · intro p0 D ⟨hp0, hHp0⟩ hDense
    have hD' : IsDenseBelow (QuotientPoset π G hG.1.1) ⟨p0, hp0⟩ (fun y => D y.1) := by
      intro x hx
      have hE : IsDenseBelow ℚ (π.proj x.1)
          (fun s => ∃ d, D d ∧ ℙ.le d x.1 ∧ ℚ.le s (π.proj d)) := by
        intro s hs
        obtain ⟨r, hr, hrs⟩ := π.lift x.1 s hs
        obtain ⟨d, hd, hDd⟩ := hDense r (ℙ.le_trans hr hx)
        exact ⟨π.proj d, ℚ.le_trans (π.mono hd) hrs, d, hDd, ℙ.le_trans hd hr, ℚ.le_refl _⟩
      obtain ⟨s, hs, d, hDd, hdx, hsd⟩ := hG.2 _ _ x.2 hE
      exact ⟨⟨d, hG.1.2.1 hs hsd⟩, hdx, hDd⟩
    obtain ⟨y, hy, hDy⟩ := hGen _ _ hHp0 hD'
    exact ⟨y.1, ⟨y.2, hy⟩, hDy⟩

theorem part2a (a b : Nat) (hab : a ≤ b) (Q : Fin b → ForcingPoset) :
    ∃ π : ForcingProjection (finProdPoset b Q)
        (finProdPoset a (fun i => Q ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩)),
      ∀ p i, π.proj p i = p ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩ := by
  refine ⟨⟨fun p i => p ⟨i.1, Nat.lt_of_lt_of_le i.2 hab⟩, ?_, rfl, ?_⟩, fun _ _ => rfl⟩
  · intro p1 p2 h i
    exact h _
  · intro p q hq
    refine ⟨fun i => if h : i.1 < a then q ⟨i.1, h⟩ else p i, ?_, ?_⟩
    · intro i
      show (Q i).le (if h : i.1 < a then q ⟨i.1, h⟩ else p i) (p i)
      by_cases h : i.1 < a
      · rw [dif_pos h]
        exact hq ⟨i.1, h⟩
      · rw [dif_neg h]
        exact (Q i).le_refl _
    · intro i
      show (Q _).le (if h : i.1 < a then q ⟨i.1, h⟩ else p _) (q i)
      rw [dif_pos i.2]
      exact (Q _).le_refl _

theorem part2b (ℙ : ForcingPoset) (k : Nat) (I : Type) (τ : Fin k → I → ℙ.P → Prop)
    (hτ : IsNameForFunc ℙ τ) :
    IsDense ℙ (fun p => ∃ g : Fin k → I, ∀ a : Fin k, τ a (g a) p) := by
  have key : ∀ n, ∀ p, ∃ q, ℙ.le q p ∧ ∀ a : Fin k, a.1 < n → ∃ i, τ a i q := by
    intro n
    induction n with
    | zero => exact fun p => ⟨p, ℙ.le_refl p, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
    | succ n ih =>
      intro p
      obtain ⟨q, hq, hdec⟩ := ih p
      by_cases hn : n < k
      · obtain ⟨q', hq', i', hi'⟩ := (hτ ⟨n, hn⟩).1.1 q
        refine ⟨q', ℙ.le_trans hq' hq, fun a ha => ?_⟩
        by_cases han : a.1 < n
        · obtain ⟨i, hi⟩ := hdec a han
          exact ⟨i, (hτ a).2 hq' hi⟩
        · have : a = ⟨n, hn⟩ := Fin.ext (show a.1 = n by omega)
          subst this
          exact ⟨i', hi'⟩
      · exact ⟨q, hq, fun a _ => hdec a (by omega)⟩
  intro p
  obtain ⟨q, hq, h⟩ := key k p
  exact ⟨q, hq, fun a => Classical.choose (h a a.2), fun a => Classical.choose_spec (h a a.2)⟩

theorem closed_dist (ℙ : ForcingPoset) (hC : IsCountablyClosed ℙ) :
    IsCountablyDistributive ℙ := by
  intro D hD p
  let step : Nat → ℙ.P → ℙ.P := fun n x => Classical.choose ((hD n).1 x)
  have hstep : ∀ n x, ℙ.le (step n x) x ∧ D n (step n x) :=
    fun n x => Classical.choose_spec ((hD n).1 x)
  let f : Nat → ℙ.P := fun n => Nat.rec (step 0 p) (fun m y => step (m + 1) y) n
  have hf0 : f 0 = step 0 p := rfl
  have hfs : ∀ n, f (n + 1) = step (n + 1) (f n) := fun n => rfl
  obtain ⟨q, hq⟩ := hC f (fun n => by rw [hfs]; exact (hstep _ _).1)
  refine ⟨q, ℙ.le_trans (hq 0) (by rw [hf0]; exact (hstep 0 p).1), fun n => ?_⟩
  have hfD : D n (f n) := by
    cases n with
    | zero => rw [hf0]; exact (hstep 0 p).2
    | succ m => rw [hfs]; exact (hstep _ _).2
  exact (hD n).2 (hq n) hfD

theorem part3 (ℙ : ForcingPoset) (hC : IsCountablyClosed ℙ) :
    IsCountablyDistributive ℙ ∧
      ∀ (I : Type) (τ : Nat → I → ℙ.P → Prop),
        IsNameForFunc ℙ τ →
        IsDense ℙ (fun p => ∃ g : Nat → I, ∀ n : Nat, τ n (g n) p) := by
  refine ⟨closed_dist ℙ hC, fun I τ hτ p => ?_⟩
  obtain ⟨q, hq, h⟩ := closed_dist ℙ hC (fun n p => ∃ i, τ n i p) (fun n => (hτ n).1) p
  exact ⟨q, hq, fun n => Classical.choose (h n), fun n => Classical.choose_spec (h n)⟩

theorem dense_aux (g : Nat → (Nat → Bool)) (p : List (Nat → Bool)) :
    ∃ q : List (Nat → Bool), (∃ r : List (Nat → Bool), p ++ r = q) ∧
      ∃ k : Nat, ∃ x : Nat → Bool, q[k]? = some x ∧ ∀ m : Nat, g m ≠ x := by
  refine ⟨p ++ [fun n => !(g n n)], ⟨[fun n => !(g n n)], rfl⟩, p.length,
    fun n => !(g n n), List.getElem?_concat_length, fun m hm => ?_⟩
  have := congrFun hm m
  cases h : g m m <;> simp [h] at this

theorem open_aux (p q r : List (Nat → Bool)) (hr : p ++ r = q) (k : Nat) (x : Nat → Bool)
    (hk : p[k]? = some x) : q[k]? = some x := by
  have hlt : k < p.length := by
    by_cases hc : k < p.length
    · exact hc
    · rw [List.getElem?_eq_none (by omega)] at hk
      exact absurd hk (by simp)
  rw [← hr, List.getElem?_append_left hlt]
  exact hk

theorem part4a (g : Nat → (Nat → Bool)) :
    IsDenseOpen (colPoset (Nat → Bool))
      (fun (p : List (Nat → Bool)) =>
        ∃ k : Nat, ∃ x : Nat → Bool, p[k]? = some x ∧ ∀ m : Nat, g m ≠ x) := by
  refine ⟨fun p => dense_aux g p, ?_⟩
  intro p q ⟨r, hr⟩ ⟨k, x, hk, hx⟩
  exact ⟨k, x, open_aux p q r hr k x hk, hx⟩

theorem len_dense (n : Nat) (p : List (Nat → Bool)) :
    ∃ q : List (Nat → Bool), (∃ r : List (Nat → Bool), p ++ r = q) ∧ n < q.length :=
  ⟨p ++ List.replicate (n + 1) (fun _ => true), ⟨_, rfl⟩, by simp; omega⟩

theorem len_open (n : Nat) (p q r : List (Nat → Bool)) (hr : p ++ r = q)
    (hp : n < p.length) : n < q.length := by
  rw [← hr, List.length_append]
  omega

theorem len_final (q : List (Nat → Bool)) (h : ∀ n, n < q.length) : False :=
  Nat.lt_irrefl _ (h q.length)

theorem part4b : ¬ IsCountablyDistributive (colPoset (Nat → Bool)) := by
  intro h
  have hD : ∀ n, IsDenseOpen (colPoset (Nat → Bool))
      (fun (p : List (Nat → Bool)) => n < p.length) := by
    intro n
    refine ⟨fun p => len_dense n p, ?_⟩
    intro p q ⟨r, hr⟩ hp
    exact len_open n p q r hr hp
  obtain ⟨q, _, hq⟩ := h _ hD []
  exact len_final q hq

end OMA.P_mo_311019

theorem OMA.solution : type_of% @OMA.S_mo_311019.main := by
  refine ⟨fun π => ⟨fun H hH => ⟨OMA.P_mo_311019.part1a π H hH, fun hTop => ?_⟩,
      fun G hG H hH => OMA.P_mo_311019.part1b π G hG H hH⟩,
    ⟨OMA.P_mo_311019.part2a, OMA.P_mo_311019.part2b⟩,
    OMA.P_mo_311019.part3,
    ⟨OMA.P_mo_311019.part4a, OMA.P_mo_311019.part4b,
      fun hC => OMA.P_mo_311019.part4b (OMA.P_mo_311019.closed_dist _ hC)⟩⟩
  obtain ⟨⟨hT, hU, hD⟩, _⟩ := hH
  refine ⟨hT, fun hp hpq => hU hp hpq, fun {p q} hp hq => ?_⟩
  obtain ⟨r, hr, r1, r2⟩ := hD hp hq
  exact ⟨⟨r, r, hr, ForcingPoset.le_refl _ _⟩, hr, r1, r2⟩
