import OMAStatements.S_mo_512887

open OMA.S_mo_512887

namespace OMA.P_mo_512887

def ones (n : ℕ) : List Bool := List.replicate n true

def germAct : Bool × Bool → List Bool → List Bool
  | (false, false), w => w
  | (true, true), w => act .b w
  | (true, false), w => act .c w
  | (false, true), w => act .d w

def germOf : Gen → Bool × Bool
  | .a => (false, false)
  | .b => (true, true)
  | .c => (true, false)
  | .d => (false, true)

def germElt : Bool × Bool → grigorchuk
  | (false, false) => 1
  | (true, true) => genElt .b
  | (true, false) => genElt .c
  | (false, true) => genElt .d

def xorPair (e₁ e₂ : Bool × Bool) : Bool × Bool :=
  (xor e₁.1 e₂.1, xor e₁.2 e₂.2)

lemma gen_apply (s : Gen) (w : List Bool) : gen s w = act s w := rfl

lemma act_invol (s : Gen) (w : List Bool) : act s (act s w) = w := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons x w ih => cases s <;> cases x <;> simp [act, ih]

lemma gen_mul_self (s : Gen) : gen s * gen s = 1 :=
  Equiv.ext fun w => act_invol s w

lemma gen_inv (s : Gen) : (gen s)⁻¹ = gen s := by
  apply inv_eq_of_mul_eq_one_right
  exact gen_mul_self s

lemma genElt_mul_self (s : Gen) : genElt s * genElt s = 1 :=
  Subtype.ext (gen_mul_self s)

lemma act_length (s : Gen) (w : List Bool) : (act s w).length = w.length := by
  induction w generalizing s with
  | nil => cases s <;> rfl
  | cons x w ih => cases s <;> cases x <;> simp [act, ih]

lemma act_a_append_ne_nil (p : List Bool) (hp : p ≠ []) (u : List Bool) :
    act .a (p ++ u) = act .a p ++ u := by
  cases p with
  | nil => contradiction
  | cons x p' => simp [act]

lemma act_append_of_mem_false (s : Gen) (p : List Bool) (hp : false ∈ p) (x : Bool)
    (u : List Bool) : act s (p ++ x :: u) = act s (p ++ [x]) ++ u := by
  induction p generalizing s with
  | nil => simp at hp
  | cons y p' ih =>
    cases y with
    | false =>
      cases s with
      | a => simp [act]
      | b =>
        simp only [List.cons_append, act, List.cons.injEq, true_and]
        have h1 : p' ++ x :: u = (p' ++ [x]) ++ u := by simp
        rw [h1, act_a_append_ne_nil _ (by simp)]
      | c =>
        simp only [List.cons_append, act, List.cons.injEq, true_and]
        have h1 : p' ++ x :: u = (p' ++ [x]) ++ u := by simp
        rw [h1, act_a_append_ne_nil _ (by simp)]
      | d => simp [act]
    | true =>
      have hp' : false ∈ p' := by simpa using hp
      cases s with
      | a => simp [act]
      | b => simp only [List.cons_append, act, ih .c hp']
      | c => simp only [List.cons_append, act, ih .d hp']
      | d => simp only [List.cons_append, act, ih .b hp']

lemma ones_add (m n : ℕ) : ones (m + n) = ones m ++ ones n :=
  List.replicate_add m n true

lemma ones_succ (n : ℕ) : ones (n + 1) = true :: ones n :=
  List.replicate_succ

lemma act_ones_three (s : Gen) (hs : s ≠ .a) (w : List Bool) :
    act s (ones 3 ++ w) = ones 3 ++ act s w := by
  cases s with
  | a => exact (hs rfl).elim
  | b => simp [ones, act]
  | c => simp [ones, act]
  | d => simp [ones, act]

lemma act_ones_three_mul (s : Gen) (hs : s ≠ .a) (k : ℕ) (w : List Bool) :
    act s (ones (3 * k) ++ w) = ones (3 * k) ++ act s w := by
  induction k with
  | zero => simp [ones]
  | succ k ih =>
    have h : 3 * (k + 1) = 3 + 3 * k := by omega
    rw [h, ones_add, List.append_assoc, act_ones_three s hs, ih, List.append_assoc]

lemma germAct_ones_three_mul (e : Bool × Bool) (k : ℕ) (w : List Bool) :
    germAct e (ones (3 * k) ++ w) = ones (3 * k) ++ germAct e w := by
  rcases e with ⟨e1, e2⟩
  cases e1 <;> cases e2
  · rfl
  · exact act_ones_three_mul .d (by rintro ⟨⟩) k w
  · exact act_ones_three_mul .c (by rintro ⟨⟩) k w
  · exact act_ones_three_mul .b (by rintro ⟨⟩) k w

lemma act_germAct (s : Gen) (hs : s ≠ .a) (e : Bool × Bool) (w : List Bool) :
    act s (germAct e w) = germAct (xorPair (germOf s) e) w := by
  induction w generalizing s e with
  | nil =>
    cases s with
    | a => exact (hs rfl).elim
    | b | c | d =>
      rcases e with ⟨e1, e2⟩
      cases e1 <;> cases e2 <;> rfl
  | cons x w ih =>
    cases s with
    | a => exact (hs rfl).elim
    | b =>
      rcases e with ⟨e1, e2⟩
      cases e1 <;> cases e2 <;> cases x
      · simp [germAct, xorPair, germOf, act]
      · simp [germAct, xorPair, germOf, act]
      · simp [germAct, xorPair, germOf, act]
      · simpa [germAct, xorPair, germOf, act] using ih .c (by rintro ⟨⟩) (true, true)
      · simp [germAct, xorPair, germOf, act, act_invol]
      · simpa [germAct, xorPair, germOf, act] using ih .c (by rintro ⟨⟩) (false, true)
      · simp [germAct, xorPair, germOf, act, act_invol]
      · simpa [germAct, xorPair, germOf, act] using ih .c (by rintro ⟨⟩) (true, false)
    | c =>
      rcases e with ⟨e1, e2⟩
      cases e1 <;> cases e2 <;> cases x
      · simp [germAct, xorPair, germOf, act]
      · simp [germAct, xorPair, germOf, act]
      · simp [germAct, xorPair, germOf, act]
      · simpa [germAct, xorPair, germOf, act] using ih .d (by rintro ⟨⟩) (true, true)
      · simp [germAct, xorPair, germOf, act, act_invol]
      · simpa [germAct, xorPair, germOf, act] using ih .d (by rintro ⟨⟩) (false, true)
      · simp [germAct, xorPair, germOf, act, act_invol]
      · simpa [germAct, xorPair, germOf, act] using ih .d (by rintro ⟨⟩) (true, false)
    | d =>
      rcases e with ⟨e1, e2⟩
      cases e1 <;> cases e2 <;> cases x
      · simp [germAct, xorPair, germOf, act]
      · simp [germAct, xorPair, germOf, act]
      · simp [germAct, xorPair, germOf, act]
      · simpa [germAct, xorPair, germOf, act] using ih .b (by rintro ⟨⟩) (true, true)
      · simp [germAct, xorPair, germOf, act]
      · simpa [germAct, xorPair, germOf, act] using ih .b (by rintro ⟨⟩) (false, true)
      · simp [germAct, xorPair, germOf, act]
      · simpa [germAct, xorPair, germOf, act] using ih .b (by rintro ⟨⟩) (true, false)

lemma germAct_germAct (e : Bool × Bool) (w : List Bool) :
    germAct e (germAct e w) = w := by
  rcases e with ⟨e1, e2⟩
  cases e1 <;> cases e2
  · rfl
  · exact act_invol .d w
  · exact act_invol .c w
  · exact act_invol .b w

lemma germElt_apply (e : Bool × Bool) (w : List Bool) :
    (germElt e).1 w = germAct e w := by
  rcases e with ⟨e1, e2⟩
  cases e1 <;> cases e2 <;> rfl

lemma germAct_inj {e₁ e₂ : Bool × Bool} (h : ∀ w, germAct e₁ w = germAct e₂ w) :
    e₁ = e₂ := by
  have h1 := h [false, false]
  have h2 := h [true, false, false]
  rcases e₁ with ⟨a1, b1⟩
  rcases e₂ with ⟨a2, b2⟩
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp [germAct, act] at h1 h2 ⊢

lemma eq_ones_of_not_mem_false {p : List Bool} {n : ℕ} (hlen : p.length = n)
    (hf : false ∉ p) : p = ones n := by
  induction p generalizing n with
  | nil =>
    subst hlen
    rfl
  | cons x p' ih =>
    cases x with
    | false => exact (hf (by simp)).elim
    | true =>
      cases n with
      | zero => simp at hlen
      | succ n' =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        rw [ones_succ, ih hlen (fun h => hf (by simp [h]))]

def HasGermAt (g : Equiv.Perm (List Bool)) (m : ℕ) (p : List Bool) (e : Bool × Bool) : Prop :=
  p.length = 3 * m ∧ ∀ w : List Bool, g (ones (3 * m) ++ w) = p ++ germAct e w

lemma HasGermAt.bump_add {g : Equiv.Perm (List Bool)} {m : ℕ} {p : List Bool} {e : Bool × Bool}
    (hg : HasGermAt g m p e) (k : ℕ) :
    HasGermAt g (m + k) (p ++ ones (3 * k)) e := by
  refine ⟨by simp [hg.1, ones]; omega, fun w => ?_⟩
  have h1 : ones (3 * (m + k)) ++ w = ones (3 * m) ++ (ones (3 * k) ++ w) := by
    rw [Nat.mul_add, ones_add, List.append_assoc]
  rw [h1, hg.2, germAct_ones_three_mul, List.append_assoc]

lemma HasGermAt.mul_gen_left {g : Equiv.Perm (List Bool)} {m : ℕ} {p : List Bool}
    {e : Bool × Bool} (hg : HasGermAt g m p e) (s : Gen) :
    ∃ m' p' e', HasGermAt (gen s * g) m' p' e' ∧ (p ≠ ones (3 * m) → e' = e) := by
  by_cases hp : p = ones (3 * m)
  · cases s with
    | a =>
      have hg' := hg.bump_add 1
      refine ⟨m + 1, act .a (p ++ ones 3), e, ⟨?_, ?_⟩, fun h => (h hp).elim⟩
      · rw [act_length, hg'.1]
      · intro w
        change act .a (g (ones (3 * (m + 1)) ++ w)) = _
        rw [hg'.2, act_a_append_ne_nil (p ++ ones 3) (by simp [ones])]
    | b =>
      refine ⟨m, p, xorPair (germOf .b) e, ⟨hg.1, fun w => ?_⟩, fun h => (h hp).elim⟩
      change act .b (g (ones (3 * m) ++ w)) = _
      rw [hg.2, hp, act_ones_three_mul .b (by rintro ⟨⟩), act_germAct .b (by rintro ⟨⟩)]
    | c =>
      refine ⟨m, p, xorPair (germOf .c) e, ⟨hg.1, fun w => ?_⟩, fun h => (h hp).elim⟩
      change act .c (g (ones (3 * m) ++ w)) = _
      rw [hg.2, hp, act_ones_three_mul .c (by rintro ⟨⟩), act_germAct .c (by rintro ⟨⟩)]
    | d =>
      refine ⟨m, p, xorPair (germOf .d) e, ⟨hg.1, fun w => ?_⟩, fun h => (h hp).elim⟩
      change act .d (g (ones (3 * m) ++ w)) = _
      rw [hg.2, hp, act_ones_three_mul .d (by rintro ⟨⟩), act_germAct .d (by rintro ⟨⟩)]
  · have hmem : false ∈ p := by
      by_contra hnf
      exact hp (eq_ones_of_not_mem_false hg.1 hnf)
    have hg' := hg.bump_add 1
    refine ⟨m + 1, act s (p ++ ones 3), e, ⟨?_, ?_⟩, fun _ => rfl⟩
    · rw [act_length, hg'.1]
    · intro w
      change act s (g (ones (3 * (m + 1)) ++ w)) = _
      rw [hg'.2]
      have hsplit : p ++ ones 3 = (p ++ [true, true]) ++ [true] := by simp [ones]
      rw [hsplit, List.append_assoc, List.cons_append, List.nil_append]
      exact act_append_of_mem_false s (p ++ [true, true]) (by simp [hmem]) true (germAct e w)

lemma exists_hasGermAt (g : grigorchuk) : ∃ m p e, HasGermAt g.1 m p e := by
  have hmem := g.2
  refine Subgroup.closure_induction_left (s := Set.range gen)
    (p := fun x _ => ∃ m p e, HasGermAt x m p e) ?_ ?_ ?_ hmem
  · exact ⟨0, [], (false, false), ⟨rfl, fun _ => rfl⟩⟩
  · rintro _ ⟨s, rfl⟩ y _ ⟨m, p, e, hg⟩
    obtain ⟨m', p', e', hg', _⟩ := hg.mul_gen_left s
    exact ⟨m', p', e', hg'⟩
  · rintro _ ⟨s, rfl⟩ y _ ⟨m, p, e, hg⟩
    rw [gen_inv]
    obtain ⟨m', p', e', hg', _⟩ := hg.mul_gen_left s
    exact ⟨m', p', e', hg'⟩

lemma HasGermAt.unique {g : Equiv.Perm (List Bool)} {m₁ m₂ : ℕ} {p₁ p₂ : List Bool}
    {e₁ e₂ : Bool × Bool} (h₁ : HasGermAt g m₁ p₁ e₁) (h₂ : HasGermAt g m₂ p₂ e₂) :
    e₁ = e₂ ∧ (p₁ = ones (3 * m₁) ↔ p₂ = ones (3 * m₂)) := by
  set M := max m₁ m₂
  have h₁' := h₁.bump_add (M - m₁)
  have h₂' := h₂.bump_add (M - m₂)
  have hm₁ : m₁ + (M - m₁) = M := Nat.add_sub_cancel' (le_max_left m₁ m₂)
  have hm₂ : m₂ + (M - m₂) = M := Nat.add_sub_cancel' (le_max_right m₁ m₂)
  rw [hm₁] at h₁'
  rw [hm₂] at h₂'
  have hpe : p₁ ++ ones (3 * (M - m₁)) = p₂ ++ ones (3 * (M - m₂)) ∧
      ∀ w, germAct e₁ w = germAct e₂ w := by
    have h0 : ∀ w, (p₁ ++ ones (3 * (M - m₁))) ++ germAct e₁ w =
        (p₂ ++ ones (3 * (M - m₂))) ++ germAct e₂ w := fun w => by
      rw [← h₁'.2 w, ← h₂'.2 w]
    have hlen : (p₁ ++ ones (3 * (M - m₁))).length = (p₂ ++ ones (3 * (M - m₂))).length := by
      rw [h₁'.1, h₂'.1]
    have hp := (List.append_inj (h0 []) hlen).1
    refine ⟨hp, fun w => (List.append_inj (h0 w) hlen).2⟩
  refine ⟨germAct_inj hpe.2, ?_⟩
  constructor
  · intro h
    have heq : ones (3 * M) = p₂ ++ ones (3 * (M - m₂)) := by
      rw [← hpe.1, h, ← ones_add, ← Nat.mul_add, hm₁]
    have hlen2 : p₂.length = 3 * m₂ := h₂.1
    have h3 : ones (3 * m₂) ++ ones (3 * (M - m₂)) = p₂ ++ ones (3 * (M - m₂)) := by
      rw [← ones_add, ← Nat.mul_add, hm₂, heq]
    exact (List.append_inj_left' h3 (by simp [ones, hlen2])).symm
  · intro h
    have heq : p₁ ++ ones (3 * (M - m₁)) = ones (3 * M) := by
      rw [hpe.1, h, ← ones_add, ← Nat.mul_add, hm₂]
    have hlen1 : p₁.length = 3 * m₁ := h₁.1
    have h3 : p₁ ++ ones (3 * (M - m₁)) = ones (3 * m₁) ++ ones (3 * (M - m₁)) := by
      rw [← ones_add, ← Nat.mul_add, hm₁]
      exact heq
    exact List.append_inj_left' h3 (by simp [ones, hlen1])

def H₀ : Subgroup grigorchuk where
  carrier := { g | ∃ N : ℕ, ∀ n ≥ N, ∀ w : List Bool, g.1 (ones n ++ w) = ones n ++ w }
  one_mem' := ⟨0, fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨Ng, hg⟩ ⟨Nh, hh⟩
    refine ⟨max Ng Nh, fun n hn w => ?_⟩
    change g.1 (h.1 (ones n ++ w)) = ones n ++ w
    rw [hh n (le_of_max_le_right hn) w, hg n (le_of_max_le_left hn) w]
  inv_mem' := by
    rintro g ⟨Ng, hg⟩
    refine ⟨Ng, fun n hn w => ?_⟩
    have h1 := hg n hn w
    change g.1.symm (ones n ++ w) = ones n ++ w
    conv_lhs => rw [← h1]
    exact Equiv.symm_apply_apply g.1 _

lemma mem_H₀_iff_of_hasGermAt {g : grigorchuk} {m : ℕ} {p : List Bool} {e : Bool × Bool}
    (hg : HasGermAt g.1 m p e) : g ∈ H₀ ↔ p = ones (3 * m) ∧ e = (false, false) := by
  constructor
  · rintro ⟨N, hN⟩
    have h1 : HasGermAt g.1 N (ones (3 * N)) (false, false) :=
      ⟨by simp [ones], fun w => hN (3 * N) (by omega) w⟩
    have hu := hg.unique h1
    exact ⟨hu.2.2 rfl, hu.1⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨3 * m, fun n hn w => ?_⟩
    have h1 : ones n ++ w = ones (3 * m) ++ (ones (n - 3 * m) ++ w) := by
      rw [← List.append_assoc, ← ones_add, Nat.add_sub_cancel' hn]
    rw [h1, hg.2]
    rfl

lemma HasGermAt.mul_right_mem_H₀ {g h : grigorchuk} {m : ℕ} {p : List Bool} {e : Bool × Bool}
    (hg : HasGermAt g.1 m p e) (hh : h ∈ H₀) :
    ∃ m' p', HasGermAt (g * h).1 m' p' e ∧ (p = ones (3 * m) ↔ p' = ones (3 * m')) := by
  rcases hh with ⟨N, hN⟩
  have hg' := hg.bump_add N
  refine ⟨m + N, p ++ ones (3 * N), ⟨hg'.1, fun w => ?_⟩, ?_⟩
  · change g.1 (h.1 (ones (3 * (m + N)) ++ w)) = _
    rw [hN (3 * (m + N)) (by omega) w, hg'.2 w]
  · constructor
    · intro hp
      rw [hp, ← ones_add, ← Nat.mul_add]
    · intro hp'
      rw [Nat.mul_add, ones_add] at hp'
      exact List.append_inj_left' hp' (by simp [ones, hg.1])

noncomputable def germ (g : grigorchuk) : Bool × Bool :=
  (exists_hasGermAt g).choose_spec.choose_spec.choose

lemma germ_eq_of_hasGermAt {g : grigorchuk} {m : ℕ} {p : List Bool} {e : Bool × Bool}
    (hg : HasGermAt g.1 m p e) : germ g = e := by
  have h0 := (exists_hasGermAt g).choose_spec.choose_spec.choose_spec
  exact (h0.unique hg).1

noncomputable def color (x : grigorchuk ⧸ H₀) : Bool × Bool :=
  Quotient.liftOn' x germ (by
    intro g₁ g₂ hrel
    have hmem : g₁⁻¹ * g₂ ∈ H₀ := QuotientGroup.leftRel_apply.mp hrel
    obtain ⟨m, p, e, hg⟩ := exists_hasGermAt g₁
    obtain ⟨m', p', hgh, _⟩ := hg.mul_right_mem_H₀ hmem
    have hmul : g₁ * (g₁⁻¹ * g₂) = g₂ := mul_inv_cancel_left g₁ g₂
    rw [hmul] at hgh
    rw [germ_eq_of_hasGermAt hg, germ_eq_of_hasGermAt hgh])

lemma color_mk (g : grigorchuk) : color (g : grigorchuk ⧸ H₀) = germ g := rfl

noncomputable def K₀ : Finset (grigorchuk ⧸ H₀) := by
  classical
  exact Finset.univ.image (fun e : Bool × Bool => (germElt e : grigorchuk ⧸ H₀))

lemma hasGermAt_germElt (e : Bool × Bool) : HasGermAt (germElt e).1 0 [] e :=
  ⟨rfl, fun w => by simp [ones, germElt_apply]⟩

lemma mem_K₀_iff_of_hasGermAt {g : grigorchuk} {m : ℕ} {p : List Bool} {e : Bool × Bool}
    (hg : HasGermAt g.1 m p e) :
    (g : grigorchuk ⧸ H₀) ∈ K₀ ↔ p = ones (3 * m) := by
  simp only [K₀, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e', he'⟩
    have hmem : (germElt e')⁻¹ * g ∈ H₀ := QuotientGroup.eq.mp he'
    have hge := hasGermAt_germElt e'
    obtain ⟨m', p', hmul, hiff⟩ := hge.mul_right_mem_H₀ hmem
    rw [mul_inv_cancel_left] at hmul
    exact (hg.unique hmul).2.2 (hiff.1 rfl)
  · intro hp
    refine ⟨e, QuotientGroup.eq.mpr ?_⟩
    have hg' : HasGermAt ((germElt e)⁻¹ * g).1 m (ones (3 * m)) (false, false) := by
      refine ⟨by simp [ones], fun w => ?_⟩
      change (germElt e).1.symm (g.1 (ones (3 * m) ++ w)) = ones (3 * m) ++ w
      rw [hg.2, hp]
      apply (germElt e).1.injective
      rw [Equiv.apply_symm_apply, germElt_apply, germAct_ones_three_mul]
    exact (mem_H₀_iff_of_hasGermAt hg').2 ⟨rfl, rfl⟩

lemma color_genElt_smul {x : grigorchuk ⧸ H₀} (hx : x ∉ K₀) (s : Gen) :
    color (genElt s • x) = color x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨m, p, e, hg⟩ := exists_hasGermAt g
    have hp : p ≠ ones (3 * m) := fun h => hx ((mem_K₀_iff_of_hasGermAt hg).2 h)
    obtain ⟨m', p', e', hsg, heq⟩ := hg.mul_gen_left s
    have h1 : genElt s • (g : grigorchuk ⧸ H₀) = ((genElt s * g : grigorchuk) : grigorchuk ⧸ H₀) := rfl
    rw [h1, color_mk, color_mk, germ_eq_of_hasGermAt hg, germ_eq_of_hasGermAt hsg, heq hp]

lemma schreier_adj_iff (p q : grigorchuk ⧸ H₀) :
    (schreier H₀).Adj p q ↔ p ≠ q ∧ ∃ s : Gen, q = genElt s • p := by
  simp only [schreier, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨s, rfl⟩ | ⟨s, rfl⟩⟩
    · exact ⟨hne, s, rfl⟩
    · refine ⟨hne, s, ?_⟩
      rw [smul_smul, genElt_mul_self, one_smul]
  · rintro ⟨hne, s, rfl⟩
    exact ⟨hne, Or.inl ⟨s, rfl⟩⟩

lemma color_eq_of_adj {x y : grigorchuk ⧸ H₀} (hx : x ∉ K₀)
    (hadj : (schreier H₀).Adj x y) : color x = color y := by
  obtain ⟨_, s, rfl⟩ := (schreier_adj_iff x y).1 hadj
  exact (color_genElt_smul hx s).symm

lemma exists_lift_true (g : grigorchuk) :
    ∃ g' : grigorchuk, ∀ w : List Bool, g'.1 (true :: w) = true :: g.1 w := by
  have hmem := g.2
  refine Subgroup.closure_induction
    (p := fun x _ => ∃ g' : grigorchuk, ∀ w : List Bool, g'.1 (true :: w) = true :: x w)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨s, rfl⟩
    cases s with
    | a =>
      refine ⟨genElt .a * genElt .b * genElt .a, fun w => ?_⟩
      change act .a (act .b (act .a (true :: w))) = true :: act .a w
      simp [act]
    | b => exact ⟨genElt .d, fun w => rfl⟩
    | c => exact ⟨genElt .b, fun w => rfl⟩
    | d => exact ⟨genElt .c, fun w => rfl⟩
  · exact ⟨1, fun _ => rfl⟩
  · rintro x y _ _ ⟨gx, hgx⟩ ⟨gy, hgy⟩
    refine ⟨gx * gy, fun w => ?_⟩
    change gx.1 (gy.1 (true :: w)) = true :: x (y w)
    rw [hgy, hgx]
  · rintro x _ ⟨gx, hgx⟩
    refine ⟨gx⁻¹, fun w => ?_⟩
    apply gx.1.injective
    change gx.1 (gx.1.symm (true :: w)) = gx.1 (true :: x.symm w)
    rw [Equiv.apply_symm_apply, hgx, Equiv.apply_symm_apply]

noncomputable def flipAt : ℕ → grigorchuk
  | 0 => genElt .a
  | L + 1 => (exists_lift_true (flipAt L)).choose

lemma flipAt_apply (L : ℕ) (w : List Bool) :
    (flipAt L).1 (ones L ++ true :: w) = ones L ++ false :: w := by
  induction L with
  | zero => simp [ones, flipAt, genElt, gen_apply, act]
  | succ L ih =>
    rw [ones_succ, List.cons_append, List.cons_append]
    exact (exists_lift_true (flipAt L)).choose_spec (ones L ++ true :: w) |>.trans
      (congrArg (true :: ·) ih)

lemma hasGermAt_flipAt_mul_germElt (L : ℕ) (e : Bool × Bool) :
    HasGermAt (flipAt L * germElt e).1 (L + 1) (ones L ++ false :: ones (2 * L + 2)) e := by
  refine ⟨by simp [ones]; omega, fun w => ?_⟩
  change (flipAt L).1 ((germElt e).1 (ones (3 * (L + 1)) ++ w)) = _
  rw [germElt_apply, germAct_ones_three_mul]
  have h1 : 3 * (L + 1) = L + (1 + (2 * L + 2)) := by omega
  rw [h1, ones_add, ones_add, List.append_assoc, List.append_assoc]
  change (flipAt L).1 (ones L ++ true :: (ones (2 * L + 2) ++ germAct e w)) = _
  rw [flipAt_apply, List.append_assoc, List.cons_append]

lemma flipAt_mul_germElt_notMem_K₀ (L : ℕ) (e : Bool × Bool) :
    ((flipAt L * germElt e : grigorchuk) : grigorchuk ⧸ H₀) ∉ K₀ := by
  rw [mem_K₀_iff_of_hasGermAt (hasGermAt_flipAt_mul_germElt L e)]
  intro h
  have hmem : false ∈ ones L ++ false :: ones (2 * L + 2) := by simp
  rw [h] at hmem
  simp [ones] at hmem

lemma flipAt_mul_germElt_color (L : ℕ) (e : Bool × Bool) :
    color ((flipAt L * germElt e : grigorchuk) : grigorchuk ⧸ H₀) = e := by
  rw [color_mk, germ_eq_of_hasGermAt (hasGermAt_flipAt_mul_germElt L e)]

lemma flipAt_mul_germElt_injective (e : Bool × Bool) :
    Function.Injective (fun L : ℕ => ((flipAt L * germElt e : grigorchuk) : grigorchuk ⧸ H₀)) := by
  intro L₁ L₂ heq
  have hmem : (flipAt L₁ * germElt e)⁻¹ * (flipAt L₂ * germElt e) ∈ H₀ :=
    QuotientGroup.eq.mp heq
  obtain ⟨N, hN⟩ := hmem
  set M := max (max L₁ L₂ + 1) N
  have h1 : (flipAt L₁ * germElt e).1 (ones (3 * M)) =
      (flipAt L₂ * germElt e).1 (ones (3 * M)) := by
    have h0 := hN (3 * M) (by omega) []
    simp only [List.append_nil] at h0
    have h2 : (flipAt L₁ * germElt e).1 (((flipAt L₁ * germElt e)⁻¹ * (flipAt L₂ * germElt e)).1
        (ones (3 * M))) = (flipAt L₂ * germElt e).1 (ones (3 * M)) := by
      change ((flipAt L₁ * germElt e) * ((flipAt L₁ * germElt e)⁻¹ * (flipAt L₂ * germElt e))).1
        (ones (3 * M)) = _
      rw [mul_inv_cancel_left]
    rw [h0] at h2
    exact h2
  have hEval (L : ℕ) (hL : L < 3 * M) :
      (flipAt L * germElt e).1 (ones (3 * M)) = ones L ++ false :: ones (3 * M - L - 1) := by
    rw [← List.append_nil (ones (3 * M))]
    change (flipAt L).1 ((germElt e).1 (ones (3 * M) ++ [])) = _
    rw [germElt_apply, germAct_ones_three_mul]
    have hnil : germAct e [] = [] := by rcases e with ⟨a, b⟩; cases a <;> cases b <;> rfl
    rw [hnil, List.append_nil]
    have hsplit : 3 * M = L + (1 + (3 * M - L - 1)) := by omega
    conv_lhs => rw [hsplit, ones_add, ones_add]
    exact flipAt_apply L (ones (3 * M - L - 1))
  rw [hEval L₁ (by omega), hEval L₂ (by omega)] at h1
  by_contra hne
  have hget := congrArg (fun l => l[L₁]?) h1
  have hl1 : (ones L₁ ++ false :: ones (3 * M - L₁ - 1))[L₁]? = some false := by
    simp [ones]
  have hl2 : (ones L₂ ++ false :: ones (3 * M - L₂ - 1))[L₁]? = some true := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [List.getElem?_append_left (by simp [ones]; omega)]
      simp [ones, hlt]
    · rw [List.getElem?_append_right (by simp [ones]; omega)]
      have hsub : L₁ - (ones L₂).length = (L₁ - L₂ - 1) + 1 := by simp [ones]; omega
      rw [hsub, List.getElem?_cons_succ]
      simp only [ones, List.getElem?_replicate]
      rw [if_pos (by omega)]
  rw [hl1, hl2] at hget
  simp at hget

noncomputable instance schreier_locallyFinite : (schreier H₀).LocallyFinite := by
  intro p
  have hfin : ((schreier H₀).neighborSet p).Finite := by
    have h4 : ({genElt .a • p, genElt .b • p, genElt .c • p, genElt .d • p} :
        Set (grigorchuk ⧸ H₀)).Finite := by
      exact (((Set.finite_singleton _).insert _).insert _).insert _
    refine h4.subset ?_
    intro q hq
    obtain ⟨_, s, rfl⟩ := (schreier_adj_iff p q).1 hq
    cases s <;> simp
  exact hfin.fintype

lemma schreier_preconnected : (schreier H₀).Preconnected := by
  have hreach : ∀ (g : grigorchuk) (q : grigorchuk ⧸ H₀), (schreier H₀).Reachable q (g • q) := by
    intro g
    refine Subgroup.closure_induction
      (p := fun x hx => ∀ q : grigorchuk ⧸ H₀, (schreier H₀).Reachable q ((⟨x, hx⟩ : grigorchuk) • q))
      ?_ ?_ ?_ ?_ g.2
    · rintro _ ⟨s, rfl⟩ q
      change (schreier H₀).Reachable q (genElt s • q)
      by_cases h : q = genElt s • q
      · rw [← h]
      · exact SimpleGraph.Adj.reachable ((schreier_adj_iff q (genElt s • q)).2 ⟨h, s, rfl⟩)
    · intro q
      change (schreier H₀).Reachable q ((1 : grigorchuk) • q)
      rw [one_smul]
    · rintro x y hx hy ihx ihy q
      change (schreier H₀).Reachable q (((⟨x, hx⟩ : grigorchuk) * ⟨y, hy⟩) • q)
      rw [mul_smul]
      exact (ihy q).trans (ihx _)
    · rintro x hx ihx q
      change (schreier H₀).Reachable q ((⟨x, hx⟩ : grigorchuk)⁻¹ • q)
      have h1 := ihx ((⟨x, hx⟩ : grigorchuk)⁻¹ • q)
      rw [← mul_smul, mul_inv_cancel, one_smul] at h1
      exact h1.symm
  intro p q
  induction p using QuotientGroup.induction_on with
  | H g₁ =>
    induction q using QuotientGroup.induction_on with
    | H g₂ =>
      have h := hreach (g₂ * g₁⁻¹) (g₁ : grigorchuk ⧸ H₀)
      have heq : (g₂ * g₁⁻¹) • (g₁ : grigorchuk ⧸ H₀) = (g₂ : grigorchuk ⧸ H₀) := by
        change (((g₂ * g₁⁻¹) * g₁ : grigorchuk) : grigorchuk ⧸ H₀) = _
        rw [inv_mul_cancel_right]
      rw [heq] at h
      exact h

instance schreier_preconnected_fact : Fact (schreier H₀).Preconnected :=
  ⟨schreier_preconnected⟩

instance schreier_infinite : Infinite (grigorchuk ⧸ H₀) :=
  Infinite.of_injective _ (flipAt_mul_germElt_injective (false, false))

lemma exists_end_of_infinite_componentCompl {V : Type} (G : SimpleGraph V)
    [G.LocallyFinite] [Fact G.Preconnected] [Infinite V]
    (K : Finset V) (C : G.ComponentCompl K) (hC : C.supp.Infinite) :
    ∃ e : G.end, e.val (Opposite.op K) = C := by
  let F := G.componentComplFunctor
  have hML : F.IsMittagLeffler :=
    CategoryTheory.Functor.isMittagLeffler_of_exists_finite_range F fun j =>
      ⟨j, CategoryTheory.CategoryStruct.id j, Set.toFinite _⟩
  haveI : ∀ j, Nonempty (F.toEventualRanges.obj j) :=
    fun j => CategoryTheory.Functor.toEventualRanges_nonempty F hML j
  have hsurj : ∀ ⦃i j⦄ (f : i ⟶ j), Function.Surjective (F.toEventualRanges.map f) :=
    CategoryTheory.Functor.surjective_toEventualRanges F hML
  have hEv : C ∈ F.eventualRange (Opposite.op K) :=
    (G.infinite_iff_in_eventualRange C).1 hC
  obtain ⟨s, hs⟩ := CategoryTheory.Functor.eval_section_surjective_of_surjective
    F.toEventualRanges hsurj (Opposite.op K) ⟨C, hEv⟩
  refine ⟨(CategoryTheory.Functor.toEventualRangesSectionsEquiv F) s, ?_⟩
  exact congrArg Subtype.val hs

lemma color_const_on_componentCompl (C : (schreier H₀).ComponentCompl K₀)
    {x y : grigorchuk ⧸ H₀} (hx : x ∈ C) (hy : y ∈ C) : color x = color y := by
  let f : (schreier H₀).ComponentCompl K₀ → Bool × Bool :=
    SimpleGraph.ComponentCompl.lift (fun v _ => color v) (fun u v hu _ hadj => color_eq_of_adj hu hadj)
  rcases hx with ⟨hxK, rfl⟩
  rcases hy with ⟨hyK, hyC⟩
  have h1 : f ((schreier H₀).componentComplMk hxK) = color x := rfl
  have h2 : f ((schreier H₀).componentComplMk hyK) = color y := rfl
  rw [← h1, ← h2, hyC]

noncomputable def evalEnd (e : (schreier H₀).end) : (schreier H₀).ComponentCompl K₀ :=
  e.val (Opposite.op K₀)

lemma exists_end_with_color (e : Bool × Bool) :
    ∃ end_e : (schreier H₀).end,
      ∀ x ∈ evalEnd end_e, color x = e := by
  let U : Set (grigorchuk ⧸ H₀) := Set.range (fun L : ℕ => ((flipAt L * germElt e : grigorchuk) : grigorchuk ⧸ H₀))
  have hU_inf : U.Infinite := Set.infinite_range_of_injective (flipAt_mul_germElt_injective e)
  have hU_sub : U ⊆ ⋃ (C : (schreier H₀).ComponentCompl K₀) (_ : ∀ x ∈ C, color x = e), (C : Set (grigorchuk ⧸ H₀)) := by
    rintro _ ⟨L, rfl⟩
    have hnotK := flipAt_mul_germElt_notMem_K₀ L e
    let C := (schreier H₀).componentComplMk hnotK
    refine Set.mem_iUnion₂.mpr ⟨C, ?_, SimpleGraph.componentComplMk_mem _ hnotK⟩
    intro x hx
    rw [color_const_on_componentCompl C hx (SimpleGraph.componentComplMk_mem _ hnotK)]
    exact flipAt_mul_germElt_color L e
  have hInfUnion : (⋃ (C : (schreier H₀).ComponentCompl K₀) (_ : ∀ x ∈ C, color x = e),
      (C : Set (grigorchuk ⧸ H₀))).Infinite := hU_inf.mono hU_sub
  have hExists : ∃ C : (schreier H₀).ComponentCompl K₀, (∀ x ∈ C, color x = e) ∧ (C : Set (grigorchuk ⧸ H₀)).Infinite := by
    by_contra hall
    push_neg at hall
    have hfin : (⋃ (C : (schreier H₀).ComponentCompl K₀) (_ : ∀ x ∈ C, color x = e),
        (C : Set (grigorchuk ⧸ H₀))).Finite :=
      Set.finite_iUnion fun C => Set.finite_iUnion fun hC => hall C hC
    exact hInfUnion hfin
  obtain ⟨C, hC_col, hC_inf⟩ := hExists
  obtain ⟨end_e, hend_e⟩ := exists_end_of_infinite_componentCompl (schreier H₀) K₀ C hC_inf
  refine ⟨end_e, fun x hx => hC_col x ?_⟩
  change x ∈ (evalEnd end_e) at hx
  have heq : evalEnd end_e = C := hend_e
  rwa [heq] at hx

lemma four_le_card_end : (4 : Cardinal) ≤ Cardinal.mk (schreier H₀).end := by
  let f : Bool × Bool → (schreier H₀).end := fun e => (exists_end_with_color e).choose
  have hf : Function.Injective f := by
    intro e₁ e₂ heq
    have h1 := (exists_end_with_color e₁).choose_spec
    have h2 := (exists_end_with_color e₂).choose_spec
    obtain ⟨x, hx⟩ := (evalEnd (f e₁)).nonempty
    have hx2 : x ∈ evalEnd (f e₂) := heq ▸ hx
    exact (h1 x hx).symm.trans (h2 x hx2)
  have hle : Cardinal.mk (Bool × Bool) ≤ Cardinal.mk (schreier H₀).end := Cardinal.mk_le_of_injective hf
  have h4 : Cardinal.mk (Bool × Bool) = 4 := by simp
  rwa [h4] at hle

end OMA.P_mo_512887

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512887.main) := by
  intro hmain
  have hmem : Cardinal.mk (schreier OMA.P_mo_512887.H₀).end ∈ ({0, 1, 2} : Set Cardinal) := by
    rw [← hmain]
    exact ⟨OMA.P_mo_512887.H₀, rfl⟩
  have h4 := OMA.P_mo_512887.four_le_card_end
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h <;> rw [h] at h4 <;> norm_num at h4
