import OMAStatements.S_mo_100747
import Mathlib

open OMA.S_mo_100747
open scoped BigOperators

namespace OMA.P_mo_100747

variable {n : Nat} {D : AffineDiagram n}

lemma aux_sum (k : Nat) (h : k ≤ n) (f : Fin n → Int) :
    intSumAux k n h f = ∑ i : Fin k, f (Fin.castLE h i) := by
  induction k with
  | zero => simp [intSumAux]
  | succ k ih =>
    rw [intSumAux, Fin.sum_univ_castSucc, ih]
    rfl

lemma sum_eq (f : Fin n → Int) : intSum f = ∑ i, f i := aux_sum n le_rfl f

def row (c : Int) (m : Fin n → Fin n → Bool) (b : Fin n → Int) (i : Fin n) :=
  c * b i - ∑ j, if m i j then b j else 0

def form (c : Int) (m : Fin n → Fin n → Bool) (a b : Fin n → Int) :=
  ∑ i, a i * row c m b i

lemma form_eq (c : Int) (m : Fin n → Fin n → Bool) (a b : Fin n → Int) :
    form c m a b = c * intSum (fun i => a i * b i) -
      intSum (fun i => intSum (fun j => if m i j then a i * b j else 0)) := by
  simp only [form, row, sum_eq, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    ring
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    split <;> simp_all

lemma e_eq (o : Orientation D) (a b : Fin n → Int) :
    eulerForm o a b = form 1 o.arrow a b := by simp [form_eq, eulerForm]

lemma c_eq (a b : Fin n → Int) :
    cartanForm D a b = form 2 D.adj a b := (form_eq ..).symm

def mix (s t : Int) (a b : Fin n → Int) : Fin n → Int := fun i => s * a i + t * b i

lemma row_mix (c : Int) (m : Fin n → Fin n → Bool) (s t : Int) (a b : Fin n → Int) (i : Fin n) :
    row c m (mix s t a b) i = s * row c m a i + t * row c m b i := by
  have h (j : Fin n) : (if m i j then mix s t a b j else 0) =
      s * (if m i j then a j else 0) + t * (if m i j then b j else 0) := by
    split <;> simp [*, mix]
  simp only [row, h]
  simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

lemma form_mix (c : Int) (m : Fin n → Fin n → Bool) (s t u v : Int) (a b x y : Fin n → Int) :
    form c m (mix s t a b) (mix u v x y) =
      s*u*form c m a x + s*v*form c m a y + t*u*form c m b x + t*v*form c m b y := by
  simp only [form, row_mix, mix, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma form_basis (c : Int) (m : Fin n → Fin n → Bool) (v : Fin n) (b : Fin n → Int) :
    form c m (basisVec v) b = row c m b v := by
  simp [form, basisVec, ite_mul]

lemma row_basis (c : Int) (m : Fin n → Fin n → Bool) (i j : Fin n) :
    row c m (basisVec j) i = c * basisVec j i - (if m i j then 1 else 0) := by
  have h (k : Fin n) : (if m i k then basisVec j k else 0) =
      if k = j then (if m i j then 1 else 0) else 0 := by
    by_cases hk : k = j <;> simp [basisVec, hk]
  simp only [row, h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma edge_swap (m : Fin n → Fin n → Bool) (a b : Fin n → Int) :
    (∑ i, ∑ j, if m i j then b i * a j else 0) =
      ∑ i, ∑ j, if m j i then a i * b j else 0 := by
  rw [Finset.sum_comm]
  simp only [mul_comm]

lemma c_symm (a b : Fin n → Int) : cartanForm D a b = cartanForm D b a := by
  simp only [cartanForm, sum_eq]
  rw [edge_swap D.adj a b]
  simp only [D.adj_symm, mul_comm (b _) (a _)]

lemma symm_e (o : Orientation D) (a b : Fin n → Int) :
    eulerForm o a b + eulerForm o b a = cartanForm D a b := by
  have h (i j : Fin n) : (if o.arrow i j then a i * b j else 0) +
      (if o.arrow j i then a i * b j else 0) = (if D.adj i j then a i * b j else 0) := by
    cases hadj : D.adj i j with
    | true => rcases o.arrow_orient i j hadj with h | h <;> simp [hadj, h.1, h.2]
    | false =>
      have h₁ : o.arrow i j = false := Bool.eq_false_iff.mpr fun e => by have := o.arrow_edge i j e; simp [hadj] at this
      have h₂ : o.arrow j i = false := Bool.eq_false_iff.mpr fun e => by
        have := o.arrow_edge j i e
        simp [← D.adj_symm i j, hadj] at this
      simp [hadj, h₁, h₂]
  simp only [eulerForm, cartanForm, sum_eq]
  rw [edge_swap o.arrow a b]
  simp only [mul_comm (b _) (a _)]
  have hs := congrArg (fun f : Fin n → Int => ∑ i, f i)
    (funext fun i => congrArg (fun f : Fin n → Int => ∑ j, f j) (funext (h i)))
  simp only [Finset.sum_add_distrib] at hs
  linarith

lemma c_delta (a : Fin n → Int) : cartanForm D a (deltaVec D) = 0 := by
  rw [c_eq]
  have h (i : Fin n) : row 2 D.adj (deltaVec D) i = 0 := by
    have hb := D.delta_balanced i
    simp only [row, deltaVec, sum_eq] at *
    omega
  simp [form, h]

lemma c_basis (i j : Fin n) :
    cartanForm D (basisVec i) (basisVec j) = 2 * basisVec j i - (if D.adj i j then 1 else 0) := by
  rw [c_eq, form_basis, row_basis]

lemma e_basis (o : Orientation D) (i : Fin n) : eulerForm o (basisVec i) (basisVec i) = 1 := by
  have h : o.arrow i i = false := by
    cases ha : o.arrow i i
    · rfl
    · have := o.arrow_edge i i ha
      simp [D.adj_irrefl] at this
  rw [e_eq, form_basis, row_basis, h]
  simp [basisVec]

lemma e_out (o : Orientation D) (i : Fin n) :
    eulerForm o (basisVec i) (deltaVec D) = (D.delta i : Int) - outDeltaSum o i := by
  rw [e_eq, form_basis]
  simp [row, deltaVec, outDeltaSum, sum_eq]

lemma emb_mix (v : Fin n) (a b : Int) :
    vertexEmbed D v a b = mix a (b-a) (deltaVec D) (basisVec v) := by
  funext i
  unfold vertexEmbed mix
  ring

lemma e_cross (o : Orientation D) (v : Fin n) :
    eulerForm o (basisVec v) (fun i => deltaVec D i - basisVec v i) =
        (D.delta v : Int) - outDeltaSum o v - 1 ∧
    eulerForm o (fun i => deltaVec D i - basisVec v i) (basisVec v) =
        -(D.delta v : Int) + outDeltaSum o v - 1 := by
  have h := symm_e o (basisVec v) (deltaVec D)
  rw [c_delta, e_out] at h
  have h₁ := form_mix 1 o.arrow 0 1 1 (-1) (deltaVec D) (basisVec v) (deltaVec D) (basisVec v)
  have h₂ := form_mix 1 o.arrow 1 (-1) 0 1 (deltaVec D) (basisVec v) (deltaVec D) (basisVec v)
  have h0 : mix 0 1 (deltaVec D) (basisVec v) = basisVec v := by funext i; simp [mix]
  have h1 : mix 1 (-1) (deltaVec D) (basisVec v) = fun i => deltaVec D i - basisVec v i := by
    funext i
    simp [mix, sub_eq_add_neg]
  rw [h0, h1] at h₁ h₂
  simp [← e_eq, e_basis, e_out] at h₁ h₂
  constructor <;> linarith

lemma pairing (o : Orientation D) (v : Fin n) : HasKroneckerEulerPairing o v ↔
    outDeltaSum o v = (D.delta v : Int)-1 ∨ outDeltaSum o v = (D.delta v : Int)+1 := by
  dsimp only [HasKroneckerEulerPairing]
  rw [(e_cross o v).1, (e_cross o v).2]
  omega

lemma no_arrow (o : Orientation D) {i j : Fin n} (h : D.adj i j = false) :
    o.arrow i j = false := by
  cases e : o.arrow i j
  · rfl
  · have := o.arrow_edge i j e
    simp [h] at this

lemma leaf_out (o : Orientation D) (v w : Fin n) (h : ∀ i, D.adj v i = true ↔ i = w) :
    outDeltaSum o v = 0 ∨ outDeltaSum o v = 2 * (D.delta v : Int) := by
  have ha (i : Fin n) : (if D.adj v i then (D.delta i : Int) else 0) =
      if i = w then (D.delta w : Int) else 0 := by
    by_cases hi : i = w <;> simp_all
  have hb := D.delta_balanced v
  simp only [sum_eq, ha, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hb
  have hc (i : Fin n) : (if o.arrow v i then (D.delta i : Int) else 0) =
      if i = w then (if o.arrow v w then (D.delta w : Int) else 0) else 0 := by
    by_cases hi : i = w
    · simp [hi]
    · have hn : D.adj v i = false := Bool.eq_false_iff.mpr ((h i).not.mpr hi)
      simp [hi, no_arrow o hn]
  rw [outDeltaSum, funext hc]
  simp only [sum_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  cases e : o.arrow v w <;> simp [hb]

lemma general (o : Orientation D) (v : Fin n) :
    (∀ a₁ b₁ a₂ b₂, vertexEmbed D v a₁ b₁ = vertexEmbed D v a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
    vertexEmbed D v 1 1 = deltaVec D ∧
    (∀ a₁ b₁ a₂ b₂, cartanForm D (vertexEmbed D v a₁ b₁) (vertexEmbed D v a₂ b₂) =
       kroneckerCartan a₁ b₁ a₂ b₂) ∧
    (∀ a₁ b₁ a₂ b₂, eulerForm o (vertexEmbed D v a₁ b₁) (vertexEmbed D v a₂ b₂) -
       kroneckerEuler a₁ b₁ a₂ b₂ =
       (eulerForm o (basisVec v) (deltaVec D)-1)*(b₁*a₂-a₁*b₂)) := by
  have hd := symm_e o (deltaVec D) (deltaVec D)
  have hz : eulerForm o (deltaVec D) (deltaVec D) = 0 := by rw [c_delta] at hd; omega
  have he := symm_e o (deltaVec D) (basisVec v)
  rw [c_symm, c_delta] at he
  have hc : cartanForm D (basisVec v) (basisVec v) = 2 := by simp [c_basis, basisVec, D.adj_irrefl]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x y h
    have hw : ∃ w : Fin n, w ≠ v := by
      by_contra! hh
      have hs := D.delta_balanced v
      have hn (i : Fin n) : D.adj v i = false := by rw [hh i, D.adj_irrefl]
      simp [hn, sum_eq] at hs
      have hp := D.delta_pos v
      omega
    obtain ⟨w, hw⟩ := hw
    have h₁ := congrFun h w
    have hp : (0 : Int) < deltaVec D w := by have := D.delta_pos w; unfold deltaVec; omega
    simp [vertexEmbed, basisVec, hw] at h₁
    have hax : a = x := h₁.resolve_right (ne_of_gt hp)
    have h₂ := congrFun h v
    simp [vertexEmbed, basisVec, hax] at h₂
    exact ⟨hax, h₂⟩
  · funext i
    simp [vertexEmbed]
  · intros
    simp only [emb_mix]
    rw [c_eq, form_mix]
    simp only [← c_eq, c_delta, c_symm (deltaVec D), hc, kroneckerCartan]
    ring
  · intros
    have hneg : eulerForm o (deltaVec D) (basisVec v) = -eulerForm o (basisVec v) (deltaVec D) := by omega
    simp only [emb_mix]
    rw [e_eq, form_mix]
    simp only [← e_eq, hz, hneg, e_basis, kroneckerEuler]
    ring

lemma ref_mix (u : Fin n) (a : Fin n → Int) :
    weylReflect D u a = mix 1 (-cartanForm D a (basisVec u)) a (basisVec u) := by
  funext i
  simp [weylReflect, mix, sub_eq_add_neg]

lemma c_expand (s t u v : Int) (a b x y : Fin n → Int) :
    cartanForm D (mix s t a b) (mix u v x y) =
      s*u*cartanForm D a x + s*v*cartanForm D a y + t*u*cartanForm D b x + t*v*cartanForm D b y := by
  simp only [c_eq, form_mix]

lemma ref_pair (u : Fin n) (a b : Fin n → Int) :
    cartanForm D (weylReflect D u a) (weylReflect D u b) = cartanForm D a b := by
  have h : cartanForm D (basisVec u) (basisVec u) = 2 := by simp [c_basis, basisVec, D.adj_irrefl]
  rw [ref_mix, ref_mix, c_expand, h, c_symm (basisVec u) b]
  ring

lemma ref_one (u : Fin n) (a : Fin n → Int) :
    weylReflect D u (weylReflect D u a) = a := by
  let e := basisVec u
  have he : cartanForm D e e = 2 := by simp [e, c_basis, basisVec, D.adj_irrefl]
  have hm : mix 1 0 e e = e := by funext i; simp [mix]
  have hx : cartanForm D (weylReflect D u a) e = -cartanForm D a e := by
    calc
      _ = cartanForm D (mix 1 (-cartanForm D a e) a e) (mix 1 0 e e) := by
        rw [hm, ref_mix]
      _ = _ := by rw [c_expand, he]; ring
  funext i
  change weylReflect D u a i - cartanForm D (weylReflect D u a) e * e i = a i
  rw [hx]
  unfold weylReflect
  change a i - cartanForm D a e * e i - -cartanForm D a e * e i = a i
  ring

lemma ref_delta (u : Fin n) : weylReflect D u (deltaVec D) = deltaVec D := by
  funext i
  rw [weylReflect, c_symm, c_delta]
  ring

lemma ref_linear (u : Fin n) (s t : Int) (a b : Fin n → Int) :
    weylReflect D u (mix s t a b) = mix s t (weylReflect D u a) (weylReflect D u b) := by
  have h : mix 1 0 (basisVec u) b = basisVec u := by funext i; simp [mix]
  have he := c_expand (D := D) s t 1 0 a b (basisVec u) b
  rw [h] at he
  funext i
  simp only [weylReflect, mix, he]
  ring

lemma adjacent_basis (u v : Fin n) (h : D.adj u v = true) :
    weylReflect D u (weylReflect D v (basisVec u)) = basisVec v := by
  have ne : u ≠ v := by intro e; simp [e, D.adj_irrefl] at h
  have hv : D.adj v u = true := by rw [D.adj_symm, h]
  have hu : weylReflect D v (basisVec u) = mix 1 1 (basisVec u) (basisVec v) := by
    funext i
    by_cases hi : i = v <;> simp [weylReflect, mix, c_basis, basisVec, h, ne, hi, sub_eq_add_neg]
  rw [hu]
  have he := c_expand (D := D) 1 1 1 0 (basisVec u) (basisVec v) (basisVec u) (basisVec v)
  rw [show mix 1 0 (basisVec u) (basisVec v) = basisVec u by funext i; simp [mix]] at he
  simp [c_basis, basisVec, D.adj_irrefl, hv, ne.symm] at he
  funext i
  simp [weylReflect, he, mix]

lemma word_pair (w : List (Fin n)) (a b : Fin n → Int) :
    cartanForm D (weylWord D w a) (weylWord D w b) = cartanForm D a b := by
  induction w with
  | nil => rfl
  | cons u w ih => simpa [weylWord, ref_pair] using ih

lemma word_append (p q : List (Fin n)) (a : Fin n → Int) :
    weylWord D (p ++ q) a = weylWord D p (weylWord D q a) := by
  induction p with
  | nil => rfl
  | cons u p ih => simp only [List.cons_append, weylWord, ih]

lemma path_emb (p : List (Fin n)) (u v : Fin n) (hp : IsAdjPath D p)
    (hu : p.head? = some u) (hv : p.getLast? = some v) (a b : Int) :
    weylWord D (pathWeylWord p) (vertexEmbed D u a b) = vertexEmbed D v a b := by
  induction p generalizing u with
  | nil => exact False.elim hp
  | cons i p ih =>
    have h : i = u := Option.some.inj hu
    subst u
    cases p with
    | nil => cases Option.some.inj hv; rfl
    | cons j p =>
      obtain ⟨hij, hp⟩ := hp
      rw [pathWeylWord, word_append]
      have he : weylWord D [i,j] (vertexEmbed D i a b) = vertexEmbed D j a b := by
        simp only [weylWord, emb_mix, ref_linear, ref_delta, adjacent_basis i j hij]
      rw [he]
      exact ih j hp rfl (by simpa using hv) 

def orientAt (D : AffineDiagram n) (v w : Fin n) : Orientation D where
  arrow i j := D.adj i j && decide (if i = v then j = w else if j = v then i ≠ w else i < j)
  arrow_edge i j h := (Bool.and_eq_true_iff.mp h).1
  arrow_orient i j h := by
    have hs : D.adj j i = true := by rw [D.adj_symm, h]
    have hn : i ≠ j := by intro e; simp [e, D.adj_irrefl] at h
    simp only [h, hs, Bool.true_and]
    by_cases hi : i = v <;> by_cases hj : j = v
    · exact (hn (hi.trans hj.symm)).elim
    · by_cases hw : j = w <;> simp [hi, hj, hw] <;> grind
    · by_cases hw : i = w <;> simp [hi, hj, hw] <;> grind
    · simp [hi, hj]
      omega

lemma orient_out (D : AffineDiagram n) (v w : Fin n) :
    outDeltaSum (orientAt D v w) v = if D.adj v w then (D.delta w : Int) else 0 := by
  unfold outDeltaSum
  rw [sum_eq]
  have h (j : Fin n) : (if (orientAt D v w).arrow v j then (D.delta j : Int) else 0) =
      if j = w then (if D.adj v w then (D.delta w : Int) else 0) else 0 := by
    by_cases hj : j = w <;> simp [orientAt, hj]
  simp [h]

def e6 : AffineDiagram 7 :=
  ⟨adjE6Hat, by decide +kernel, by decide +kernel, deltaE6Hat, by decide +kernel, by decide +kernel⟩

def e7 : AffineDiagram 8 :=
  ⟨adjE7Hat, by decide +kernel, by decide +kernel, deltaE7Hat, by decide +kernel, by decide +kernel⟩

def e8 : AffineDiagram 9 :=
  ⟨adjE8Hat, by decide +kernel, by decide +kernel, deltaE8Hat, by decide +kernel, by decide +kernel⟩

lemma e7_leaf (o : Orientation e7) :
    outDeltaSum o 7 = 0 ∨ outDeltaSum o 7 = 4 := by
  have h : ∀ i : Fin 8, e7.adj 7 i = true ↔ i = 3 := by decide +kernel
  exact leaf_out o 7 3 h

lemma e8_bad (o : Orientation e8) (v x y : Fin 9)
    (hs : ∀ i, e8.adj v i = true → i = x ∨ i = y) :
    outDeltaSum o v = intSum (fun i => if e8.adj v i &&
        (if i = x then o.arrow v x else o.arrow v y) then (e8.delta i : Int) else 0) := by
  unfold outDeltaSum
  congr 1
  funext i
  cases ha : e8.adj v i
  · simp [ha, no_arrow o ha]
  · rcases hs i ha with rfl | rfl
    · simp [ha]
    · by_cases h : i = x <;> simp_all

lemma specific_e8_bad (o : Orientation e8) (v : Fin 9) (hv : ¬ v.val ≤ 5) :
    ¬ HasKroneckerEulerPairing o v := by
  rw [pairing]
  fin_cases v <;> try (exfalso; exact hv (by decide +kernel))
  · change ¬ (outDeltaSum o 6 = (e8.delta 6 : Int) - 1 ∨
        outDeltaSum o 6 = (e8.delta 6 : Int) + 1)
    have h := e8_bad o 6 5 7 (by decide +kernel)
    rw [h]
    cases o.arrow 6 5 <;> cases o.arrow 6 7 <;> decide +kernel
  · change ¬ (outDeltaSum o 7 = (e8.delta 7 : Int) - 1 ∨
        outDeltaSum o 7 = (e8.delta 7 : Int) + 1)
    have h := e8_bad o 7 6 6 (by decide +kernel)
    rw [h]
    cases o.arrow 7 6 <;> decide +kernel
  · change ¬ (outDeltaSum o 8 = (e8.delta 8 : Int) - 1 ∨
        outDeltaSum o 8 = (e8.delta 8 : Int) + 1)
    have h := e8_bad o 8 5 5 (by decide +kernel)
    rw [h]
    cases o.arrow 8 5 <;> decide +kernel

lemma e6_good (v : Fin 7) : ∃ o : Orientation e6, HasKroneckerEulerPairing o v := by
  fin_cases v
  all_goals
    first
    | exact ⟨orientAt e6 _ 0, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e6 _ 1, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e6 _ 2, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e6 _ 4, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e6 _ 6, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩

lemma e7_good (v : Fin 8) (hv : v.val ≠ 7) : ∃ o : Orientation e7, HasKroneckerEulerPairing o v := by
  fin_cases v
  all_goals
    first
    | exact (hv rfl).elim
    | exact ⟨orientAt e7 _ 0, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e7 _ 1, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e7 _ 2, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e7 _ 5, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e7 _ 6, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩

lemma e8_good (v : Fin 9) (hv : v.val ≤ 5) : ∃ o : Orientation e8, HasKroneckerEulerPairing o v := by
  fin_cases v
  all_goals
    first
    | exact ⟨orientAt e8 _ 0, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e8 _ 1, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e8 _ 2, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e8 _ 3, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ⟨orientAt e8 _ 4, (pairing ..).mpr (by rw [orient_out]; decide +kernel)⟩
    | exact ((by decide +kernel : ¬ _ ≤ 5) hv).elim

end OMA.P_mo_100747

open OMA.P_mo_100747

theorem OMA.solution : type_of% @OMA.S_mo_100747.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n D o
    refine ⟨symm_e o, fun v => ?_⟩
    obtain ⟨hi, hd, hc, he⟩ := general o v
    refine ⟨hi, hd, hc, he, pairing o v, fun w hw hδ => ?_⟩
    obtain ⟨h₁, h₂⟩ := e_cross o v
    rcases leaf_out o v w hw with hz | hz
    all_goals
      refine ⟨?_, fun xy ex yx ey hx hy hz' => ?_⟩
      · rw [pairing]; omega
      · omega
  · refine ⟨e6, e7, e8, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, e6_good, ?_, ?_, ?_⟩
    · intro v
      refine ⟨?_, e7_good v⟩
      rintro ⟨o, ho⟩ hv
      have h : v = 7 := Fin.ext hv
      subst v
      rw [pairing] at ho
      change outDeltaSum o 7 = (2 : Int) - 1 ∨ outDeltaSum o 7 = (2 : Int) + 1 at ho
      have := e7_leaf o
      omega
    · intro o
      let ev := basisVec (7 : Fin 8)
      let dv := fun i => deltaVec e7 i - ev i
      change (eulerForm o ev dv = -3 ∧ eulerForm o dv ev = 1) ∨
        (eulerForm o ev dv = 1 ∧ eulerForm o dv ev = -3)
      obtain ⟨h₁, h₂⟩ := e_cross o (7 : Fin 8)
      change eulerForm o ev dv = (2 : Int) - outDeltaSum o 7 - 1 at h₁
      change eulerForm o dv ev = -(2 : Int) + outDeltaSum o 7 - 1 at h₂
      rw [h₁, h₂]
      have := e7_leaf o
      omega
    · exact fun v => ⟨fun ⟨o, ho⟩ => by by_contra h; exact specific_e8_bad o v h ho, e8_good v⟩
  · exact fun n D => ⟨fun u a b => ⟨ref_one u a, ref_pair u a b, ref_delta u⟩,
      adjacent_basis, fun u v p hp hu hv => ⟨word_pair (pathWeylWord p), path_emb p u v hp hu hv⟩⟩
  · intro D h _
    refine ⟨pathWeylWord [0,1,2,3,7], path_emb _ _ _ ?_ rfl rfl⟩
    simp only [IsAdjPath, h]
    decide +kernel
  · intro D h _ v
    fin_cases v
    all_goals
      first
      | exact ⟨[], fun _ _ => rfl⟩
      | refine ⟨pathWeylWord [0,1], path_emb _ _ _ ?_ rfl rfl⟩
      | refine ⟨pathWeylWord [0,1,2], path_emb _ _ _ ?_ rfl rfl⟩
      | refine ⟨pathWeylWord [0,1,2,3], path_emb _ _ _ ?_ rfl rfl⟩
      | refine ⟨pathWeylWord [0,1,2,3,4], path_emb _ _ _ ?_ rfl rfl⟩
      | refine ⟨pathWeylWord [0,1,2,3,4,5], path_emb _ _ _ ?_ rfl rfl⟩
      | refine ⟨pathWeylWord [0,1,2,3,4,5,6], path_emb _ _ _ ?_ rfl rfl⟩
      | refine ⟨pathWeylWord [0,1,2,3,4,5,6,7], path_emb _ _ _ ?_ rfl rfl⟩
      | refine ⟨pathWeylWord [0,1,2,3,4,5,8], path_emb _ _ _ ?_ rfl rfl⟩
    all_goals simp only [IsAdjPath, h]; decide +kernel
