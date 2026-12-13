import OMAStatements.S_mo_416415
import Mathlib.Analysis.Normed.Module.Connected

open OMA.S_mo_416415
open Set

namespace OMA.P_mo_416415

lemma exterior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) (h : 1 < Module.rank ℝ E) :
    IsPathConnected {x : E | R < ‖x‖} := by
  let f : ℝ × E → E := fun p => p.1 • p.2
  have hc := ((convex_Ioi R).isPathConnected (nonempty_Ioi (a := R))).prod
    (isPathConnected_sphere h (0 : E) (r := 1) zero_le_one)
  have he : f '' (Ioi R ×ˢ Metric.sphere (0 : E) 1) = {x | R < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
      have hr' : R < r := hr
      have hy' : ‖y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
      simpa [f, norm_smul, abs_of_pos (hR.trans hr'), hy'] using hr'
    · intro hx
      have hx' : 0 < ‖x‖ := hR.trans hx
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · simp [Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hx', hx'.ne']
      · simp [f, smul_smul, hx'.ne']
  rw [← he]
  exact hc.image (continuous_fst.smul continuous_snd)

def word {A B : Type*} (a : A) : List B → List (A ⊕ B)
  | [] => [Sum.inl a]
  | b :: bs => Sum.inl a :: Sum.inr b :: word a bs

lemma word_length {A B : Type*} (a : A) (bs : List B) :
    (word a bs).length = 2 * bs.length + 1 := by
  induction bs <;> simp [word, *] <;> omega

lemma word_injective {A B : Type*} (a : A) : Function.Injective (word a : List B → _) := by
  intro xs
  induction xs with
  | nil => intro ys; cases ys <;> simp [word]
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp [word] at h
    | cons y ys =>
      simp only [word, List.cons.injEq, Sum.inr.injEq, true_and] at h
      simp [h.1, ih h.2]

lemma word_snoc {A B : Type*} (a : A) (bs : List B) (b : B) :
    word a (bs ++ [b]) = word a bs ++ [Sum.inr b, Sum.inl a] := by
  induction bs <;> simp [word, *]

def alt {A B : Type*} : A ⊕ B → A ⊕ B → Prop
  | .inl _, .inr _ | .inr _, .inl _ => True
  | _, _ => False

def reduced {A B : Type*} [One A] [One B] (w : List (A ⊕ B)) : Prop :=
  (∀ x ∈ w, match x with | .inl g => g ≠ 1 | .inr h => h ≠ 1) ∧ w.IsChain alt

lemma word_reduced {A B : Type*} [One A] [One B] {a : A} (ha : a ≠ 1)
    (bs : List B) (hb : ∀ b ∈ bs, b ≠ 1) : reduced (word a bs) := by
  induction bs with
  | nil => simp [reduced, word, ha]
  | cons b bs ih =>
    have h := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have hb' := hb b (by simp)
    refine ⟨by simpa [word, ha, hb'] using h.1, ?_⟩
    have hh : (word a bs).head? = some (.inl a) := by cases bs <;> rfl
    simpa [word, List.isChain_cons, hh, alt] using h.2

def edge {T : Type*} (u v : List T) : Prop :=
  u.dropLast = v ∨ v.dropLast = u ∨ (u.length = v.length ∧ u.dropLast = v.dropLast)

lemma prefix_edge {T : Type*} {u v : List T} {k : ℕ}
    (hu : k < u.length) (hv : k < v.length) (h : edge u v) : u.take k = v.take k := by
  have takeDrop (l : List T) (hl : k < l.length) : l.dropLast.take k = l.take k := by
    rw [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
  rcases h with h | h | ⟨_, h⟩
  · rw [← takeDrop u hu, h]
  · rw [← takeDrop v hv, h]
  · rw [← takeDrop u hu, ← takeDrop v hv, h]

lemma prefix_path {T : Type*} {k : ℕ} {u v : List T} (p : List (List T))
    (hh : p.head? = some u) (hl : p.getLast? = some v) (hc : p.IsChain edge)
    (hb : ∀ x ∈ p, k < x.length) : u.take k = v.take k := by
  induction p generalizing u with
  | nil => simp at hh
  | cons x xs ih =>
    have hx : x = u := by simpa using hh
    subst u
    cases xs with
    | nil => simpa using congrArg (Option.map (List.take k)) hl
    | cons y ys =>
      exact (prefix_edge (hb x (by simp)) (hb y (by simp)) hc.rel).trans
        (ih rfl (by simpa using hl) hc.tail (fun z hz => hb z (List.mem_cons_of_mem _ hz)))

lemma extend_path {A B : Type*} (a : A) (b : B) (xs : List B) {k : ℕ}
    (hk : k < (word a xs).length) (n : ℕ) :
    ∃ p : List (List (A ⊕ B)), p.head? = some (word a xs) ∧
      p.getLast? = some (word a (xs ++ List.replicate n b)) ∧ p.IsChain edge ∧
      ∀ u ∈ p, k < u.length := by
  induction n with
  | zero => exact ⟨[word a xs], rfl, by simp, by simp, by simpa⟩
  | succ n ih =>
    obtain ⟨p, hh, hl, hc, hb⟩ := ih
    let v := word a (xs ++ List.replicate n b)
    let y := v ++ [Sum.inr b]
    let z := v ++ [Sum.inr b, Sum.inl a]
    have hz : word a (xs ++ List.replicate (n + 1) b) = z := by
      rw [List.replicate_succ', ← List.append_assoc, word_snoc]
    have hy : edge v y := by
      exact Or.inr (Or.inl (by simp [y, List.dropLast_append_cons]))
    have hz' : edge y z := by
      exact Or.inr (Or.inl (by simp [y, z, List.dropLast_append_cons]))
    have hv : k < v.length := by
      have h := word_length a xs
      simp [v, word_length]
      omega
    refine ⟨p ++ [y, z], by simp [hh], by simp [hz], ?_, ?_⟩
    · exact hc.append (by simpa using hz') (by simpa [hl] using hy)
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hb u hu
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl <;> simp [y, z] <;> omega

end OMA.P_mo_416415

open OMA.P_mo_416415

theorem OMA.solution : type_of% @OMA.S_mo_416415.main := by
  constructor
  · intro d F _ _ hF C hC
    let E := EuclideanSpace ℝ (Fin d)
    obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1
      (hC.image continuous_fst).isBounded
    let R := max r 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨R, hR, fun p hp => ?_, ?_, ?_, ?_⟩
    · exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hr ⟨p, hp, rfl⟩ : ‖p.1‖ ≤ r).trans (le_max_left _ _)
    · rintro rfl
      ext p
      have h : p.1 = 0 := by ext i; exact Fin.elim0 i
      simp [h, not_lt_of_ge hR.le]
    · rintro rfl
      let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
      let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun r => r • e
      have hf : Continuous f := continuous_id.smul continuous_const
      refine ⟨(f '' Ioi R) ×ˢ univ, (f '' Iio (-R)) ×ˢ univ,
        (((convex_Ioi R).isPathConnected nonempty_Ioi).image hf).prod hF,
        (((convex_Iio (-R)).isPathConnected nonempty_Iio).image hf).prod hF, ?_⟩
      ext ⟨x, y⟩
      have hx : f (x 0) = x := by ext i; fin_cases i; simp [f, e]
      have hn (r : ℝ) : ‖f r‖ = |r| := by simp [f, norm_smul, he]
      constructor
      · intro h
        have hh : R < |x 0| := by simpa [← hn, hx] using h
        rcases lt_abs.mp hh with hl | hl
        · exact Or.inl ⟨⟨x 0, hl, hx⟩, trivial⟩
        · exact Or.inr ⟨⟨x 0, by change x 0 < -R; linarith, hx⟩, trivial⟩
      · rintro (⟨⟨t, ht, htx⟩, _⟩ | ⟨⟨t, ht, htx⟩, _⟩)
        · change R < ‖x‖
          change f t = x at htx
          rw [← htx, hn, abs_of_pos (hR.trans ht)]
          exact ht
        · change R < ‖x‖
          have ht' : t < -R := ht
          change f t = x at htx
          rw [← htx, hn, abs_of_neg (by linarith)]
          linarith
    · intro hd
      have hd' : 1 < Module.rank ℝ E := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (show 1 < d by omega)
      have hu : {p : E × F | R < ‖p.1‖} = {x : E | R < ‖x‖} ×ˢ (univ : Set F) := by
        ext p
        simp
      change IsPathConnected {p : E × F | R < ‖p.1‖}
      rw [hu]
      exact (exterior hR hd').prod hF
  · intro A B _ _ a ha b₁ b₂ hb₁ hb₂ hne
    dsimp only
    intro N
    classical
    let xs (i : Fin N) := List.replicate i.val b₁ ++ List.replicate (N - i.val) b₂
    have hlen (i : Fin N) : (xs i).length = N := by simp [xs]
    have hinj : Function.Injective xs := by
      intro i j h
      apply Fin.ext
      have hcount (i : Fin N) : (xs i).count b₁ = i.val := by
        simp [xs, List.count_replicate, Ne.symm hne]
      simpa only [hcount] using congrArg (List.count b₁) h
    have hletters (i : Fin N) (b : B) (hb : b ∈ xs i) : b ≠ 1 := by
      rcases List.mem_append.mp hb with h | h
      · exact (List.eq_of_mem_replicate h) ▸ hb₁
      · exact (List.eq_of_mem_replicate h) ▸ hb₂
    let w (i : Fin N) := word a (xs i ++ [b₁])
    have hw (i : Fin N) : (w i).length = 2 * N + 3 := by simp [w, word_length, hlen] <;> omega
    have htake (i : Fin N) : (w i).take (2 * N + 1) = word a (xs i) := by
      dsimp only [w]
      rw [word_snoc, List.take_append_of_le_length (by simp [word_length, hlen])]
      exact List.take_of_length_le (by simp [word_length, hlen])
    refine ⟨2 * N, w, ?_, ?_, ?_⟩
    · intro i
      refine ⟨word_reduced ha _ ?_, by rw [hw]; omega⟩
      intro b hb
      rcases List.mem_append.mp hb with h | h
      · exact hletters i b h
      · simpa using (by simpa using h : b = b₁) ▸ hb₁
    · intro i j hij p _ hh hl hc
      by_contra! hb
      exact hij (hinj (word_injective a (by simpa only [htake] using prefix_path p hh hl hc hb)))
    · intro i
      let f (n : ℕ) := word a ((xs i ++ [b₁]) ++ List.replicate n b₁)
      apply Set.infinite_of_injective_forall_mem (f := f)
      · intro m n h
        have hh := congrArg List.length (word_injective a h)
        simp at hh
        omega
      · intro n
        refine ⟨word_reduced ha _ ?_, extend_path a b₁ _ (by change 2 * N + 1 < (w i).length; rw [hw]; omega) n⟩
        intro b hb
        rcases List.mem_append.mp hb with h | h
        · rcases List.mem_append.mp h with h | h
          · exact hletters i b h
          · exact (by simpa using h : b = b₁) ▸ hb₁
        · exact (List.eq_of_mem_replicate h) ▸ hb₁
