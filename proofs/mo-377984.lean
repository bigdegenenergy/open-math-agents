import OMAStatements.S_mo_377984

open OMA.S_mo_377984

namespace OMA.P_mo_377984

noncomputable section

/- In characteristic two, commutation with x squared is double commutation with x.
It therefore preserves order. In the matrix representation, the (0,3)-entry
detects its value on y and vanishes on every correction of order at most one. -/

abbrev K := ZMod 2
abbrev Mat := Matrix (Fin 4) (Fin 4) K

local instance : LieRing Mat := LieRing.ofAssociativeRing
local instance : LieAlgebra K Mat := LieAlgebra.ofAssociativeAlgebra

def matrix (a b c d : K) : Mat :=
  !![0, a, 0, d; 0, 0, a, c; 0, 0, 0, b; 0, 0, 0, 0]

def G : LieSubalgebra K Mat where
  carrier := {m | ∃ a b c d, m = matrix a b c d}
  zero_mem' := by
    refine ⟨0, 0, 0, 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix]
  add_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨e, f, g, h, rfl⟩
    refine ⟨a + e, b + f, c + g, d + h, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix]
  smul_mem' := by
    rintro r _ ⟨a, b, c, d, rfl⟩
    refine ⟨r * a, r * b, r * c, r * d, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix, smul_eq_mul]
  lie_mem' := by
    rintro _ _ ⟨a, b, c, d, rfl⟩ ⟨e, f, g, h, rfl⟩
    refine ⟨0, 0, a * f - e * b, a * g - e * c, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LieRing.of_associative_ring_bracket, matrix, mul_comm]

def x : G := ⟨matrix 1 0 0 0, ⟨1, 0, 0, 0, rfl⟩⟩
def y : G := ⟨matrix 0 1 0 0, ⟨0, 1, 0, 0, rfl⟩⟩

def anc : G →ₗ⁅K⁆ Derivation K K K := 0

abbrev U := Envelope K K G anc
abbrev F := order anc

def X : U := lie anc x
def Y : U := lie anc y

def tensorRep : Generators K K G →ₐ[K] Mat :=
  TensorAlgebra.lift K
    ((Algebra.linearMap K Mat).comp (LinearMap.fst K K G) +
      G.incl.toLinearMap.comp (LinearMap.snd K K G))

lemma tensorRep_base (r : K) : tensorRep (baseGen K K G r) = algebraMap K Mat r := by
  simp [tensorRep, baseGen]

lemma tensorRep_lie (z : G) : tensorRep (lieGen K K G z) = (z : Mat) := by
  simp [tensorRep, lieGen]

def rep : U →ₐ[K] Mat := RingQuot.liftAlgHom K ⟨tensorRep, by
  intro a b h
  cases h with
  | baseOne => simp [tensorRep_base]
  | baseMul => simp [tensorRep_base]
  | baseLie => simp [tensorRep_base, tensorRep_lie, Algebra.smul_def]
  | anchorLie => simp [tensorRep_base, tensorRep_lie, anc, Algebra.commutes]
  | lieLie => simp [tensorRep_lie, LieSubalgebra.coe_bracket,
      LieRing.of_associative_ring_bracket]⟩

lemma rep_base (r : K) : rep (base anc r) = algebraMap K Mat r := by
  rw [rep, base, RingQuot.liftAlgHom_mkAlgHom_apply, tensorRep_base]

lemma rep_lie (z : G) : rep (lie anc z) = (z : Mat) := by
  rw [rep, lie, RingQuot.liftAlgHom_mkAlgHom_apply, tensorRep_lie]

def comm (b a : U) : U := a * b - b * a

lemma comm_base (z : G) (r : K) : comm (lie anc z) (base anc r) = 0 := by
  have h := RingQuot.mkAlgHom_rel K (EnvelopeRel.anchorLie (anchor := anc) r z)
  have hzero : base anc (anc z r) = 0 := by
    have hz : anc z r = 0 := by simp [anc]
    rw [hz]
    change RingQuot.mkAlgHom K (EnvelopeRel K K G anc) (TensorAlgebra.ι K 0) = 0
    simp only [map_zero]
  rw [map_sub, map_mul, map_mul] at h
  change lie anc z * base anc r - base anc r * lie anc z = base anc (anc z r) at h
  rw [hzero, sub_eq_zero] at h
  exact sub_eq_zero.mpr h.symm

lemma comm_lie (z t : G) : comm (lie anc z) (lie anc t) = lie anc ⁅t, z⁆ := by
  have h := RingQuot.mkAlgHom_rel K (EnvelopeRel.lieLie (anchor := anc) t z)
  simpa only [comm, lie, map_sub, map_mul] using h

lemma comm_mul (b a c : U) : comm b (a * c) = a * comm b c + comm b a * c := by
  simp only [comm, mul_sub, sub_mul, mul_assoc]
  abel

lemma comm_add (b a c : U) : comm b (a + c) = comm b a + comm b c := by
  simp only [comm, mul_add, add_mul]
  abel

lemma comm_smul (b a : U) (r : K) : comm b (r • a) = r • comm b a := by
  simp [comm, smul_sub]

lemma comm_square (b a : U) : comm (b * b) a = comm b (comm b a) := by
  have double (v : U) : v + v = 0 := by
    have h : (2 : K) = 0 := by decide
    rw [← two_smul K v, h, zero_smul]
  calc
    comm (b * b) a =
        comm b (comm b a) + ((b * a * b - b * b * a) + (b * a * b - b * b * a)) := by
      simp only [comm, mul_sub, sub_mul, mul_assoc]
      abel
    _ = _ := by rw [double, add_zero]

lemma word_mem (w : List (K ⊕ G)) {p : ℤ} (h : wordOrder w ≤ p) :
    wordEval anc w ∈ F p :=
  Submodule.subset_span ⟨w, h, rfl⟩

lemma order_mono {p q : ℤ} (h : p ≤ q) : F p ≤ F q :=
  Submodule.span_mono (fun _ ⟨w, hw, he⟩ => ⟨w, hw.trans h, he⟩)

lemma order_mul {p q : ℤ} {a b : U} (ha : a ∈ F p) (hb : b ∈ F q) :
    a * b ∈ F (p + q) := by
  change a ∈ Submodule.span K _ at ha
  change b ∈ Submodule.span K _ at hb
  have hEval (u v : List (K ⊕ G)) :
      wordEval anc (u ++ v) = wordEval anc u * wordEval anc v := by
    induction u with
    | nil => simp [wordEval]
    | cons s u ih => cases s <;> simp [wordEval, ih, mul_assoc]
  have hOrder (u v : List (K ⊕ G)) :
      wordOrder (u ++ v) = wordOrder u + wordOrder v := by
    induction u with
    | nil => simp [wordOrder]
    | cons s u ih => cases s <;> simp [wordOrder, ih, add_right_comm]
  refine Submodule.span_induction₂ (p := fun a b _ _ => a * b ∈ F (p + q)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    rw [← hEval]
    exact word_mem _ (by rw [hOrder]; exact add_le_add hu hv)
  · simp
  · simp
  · intro a₁ a₂ b _ _ _ h₁ h₂
    rw [add_mul]
    exact Submodule.add_mem _ h₁ h₂
  · intro a b₁ b₂ _ _ _ h₁ h₂
    rw [mul_add]
    exact Submodule.add_mem _ h₁ h₂
  · intro r a b _ _ h
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _ h
  · intro r a b _ _ h
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ h

lemma base_mem (r : K) : base anc r ∈ F 0 := by
  simpa [wordEval] using word_mem [Sum.inl r] (p := 0) (by simp [wordOrder])

lemma lie_mem (z : G) : lie anc z ∈ F 1 := by
  simpa [wordEval] using word_mem [Sum.inr z] (p := 1) (by simp [wordOrder])

lemma comm_word (z : G) (w : List (K ⊕ G)) :
    comm (lie anc z) (wordEval anc w) ∈ F (wordOrder w) := by
  induction w with
  | nil => simp [wordEval, comm]
  | cons s w ih =>
    cases s with
    | inl r =>
      rw [wordEval, comm_mul, comm_base, zero_mul, add_zero, wordOrder]
      simpa using order_mul (base_mem r) ih
    | inr t =>
      rw [wordEval, comm_mul, comm_lie, wordOrder]
      rw [add_comm (wordOrder w) 1]
      exact Submodule.add_mem _ (order_mul (lie_mem t) ih)
        (order_mul (lie_mem ⁅t, z⁆) (word_mem w le_rfl))

lemma comm_order (z : G) {p : ℤ} {a : U} (ha : a ∈ F p) :
    comm (lie anc z) a ∈ F p := by
  change a ∈ Submodule.span K _ at ha
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, hw, rfl⟩ := h
    exact order_mono hw (comm_word z w)
  | zero => simp [comm]
  | add a b _ _ ih jh =>
    rw [comm_add]
    exact Submodule.add_mem _ ih jh
  | smul r a _ ih =>
    rw [comm_smul]
    exact Submodule.smul_mem _ _ ih

lemma coboundary_zero (f : Cochain K U 0) (a : Fin 1 → U) :
    coboundary f a = comm (f (fun _ => 0)) (a 0) := by
  have hs : (fun i : Fin 0 => a i.succ) = fun _ => 0 := Subsingleton.elim _ _
  have hc : (fun i : Fin 0 => a i.castSucc) = fun _ => 0 := Subsingleton.elim _ _
  simp only [coboundary, hs, hc, Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_add,
    pow_one, Fin.last_zero, add_zero, comm, sub_eq_add_neg]
  have hneg := neg_one_mul (f (fun _ => 0) * a 0)
  rw [hneg]

lemma word_order_nonneg (w : List (K ⊕ G)) : 0 ≤ wordOrder w := by
  induction w with
  | nil => simp [wordOrder]
  | cons s w ih => cases s <;> simp [wordOrder] <;> omega

lemma rep_word_scalar (w : List (K ⊕ G)) (hw : wordOrder w ≤ 0) :
    ∃ r : K, rep (wordEval anc w) = algebraMap K Mat r := by
  induction w with
  | nil => exact ⟨1, by simp [wordEval]⟩
  | cons s w ih =>
    cases s with
    | inl r =>
      obtain ⟨t, ht⟩ := ih hw
      exact ⟨r * t, by rw [wordEval, map_mul, rep_base, ht, map_mul]⟩
    | inr z =>
      have hn := word_order_nonneg w
      change wordOrder w + 1 ≤ 0 at hw
      omega

lemma rep_scalar_offdiag (r : K) {i j : Fin 4} (h : i ≠ j) :
    (algebraMap K Mat r) i j = 0 := by
  simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_ne h]

lemma rep_word_one (w : List (K ⊕ G)) (hw : wordOrder w ≤ 1) :
    rep (wordEval anc w) 0 2 = 0 := by
  induction w with
  | nil => simp [wordEval]
  | cons s w ih =>
    cases s with
    | inl r =>
      rw [wordEval, map_mul, rep_base, ← Algebra.smul_def]
      simp [ih hw]
    | inr z =>
      have h : wordOrder w ≤ 0 := by
        change wordOrder w + 1 ≤ 1 at hw
        omega
      obtain ⟨r, hr⟩ := rep_word_scalar w h
      rw [wordEval, map_mul, rep_lie, hr, ← Algebra.commutes r (z : Mat), ← Algebra.smul_def]
      obtain ⟨a, b, c, d, hz⟩ := z.property
      simp [hz, matrix]

lemma rep_order {p : ℤ} {i j : Fin 4} {a : U} (ha : a ∈ F p)
    (hw : ∀ w : List (K ⊕ G), wordOrder w ≤ p → rep (wordEval anc w) i j = 0) :
    rep a i j = 0 := by
  change a ∈ Submodule.span K _ at ha
  induction ha using Submodule.span_induction with
  | mem a h =>
    obtain ⟨w, h, rfl⟩ := h
    exact hw w h
  | zero => simp
  | add a b _ _ ih jh => simp [ih, jh]
  | smul r a _ ih => simp [ih]

lemma no_correction (a : U) (ha : a ∈ F 1) :
    comm (X * X) Y - comm a Y ∉ F 0 := by
  intro h
  have hz : rep (comm (X * X) Y - comm a Y) 0 3 = 0 := by
    refine rep_order h ?_
    intro w hw
    obtain ⟨r, hr⟩ := rep_word_scalar w hw
    rw [hr]
    exact rep_scalar_offdiag r (by decide)
  have ha' : rep a 0 2 = 0 := rep_order ha rep_word_one
  have hc : rep (comm a Y) 0 3 = 0 := by
    simp [comm, Y, rep_lie, y, matrix, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four, ha']
  have hx : rep (comm (X * X) Y) 0 3 = -1 := by
    simp [comm, X, Y, rep_lie, x, y, matrix]
  rw [map_sub, Matrix.sub_apply, hx, hc, sub_zero] at hz
  exact (by decide : (-1 : K) ≠ 0) hz

lemma fails : ¬ Degenerates F := by
  intro collapse
  let f : Cochain K U 0 := MultilinearMap.constOfIsEmpty K (fun _ : Fin 0 => U) (X * X)
  have hF : InOrder F 2 f := by
    intro w a _
    simpa [f, X] using order_mul (lie_mem x) (lie_mem x)
  have hdF : InOrder F (2 - 2) (coboundary f) := by
    intro w a ha
    rw [coboundary_zero]
    change comm (X * X) (a 0) ∈ _
    rw [comm_square]
    simpa [X, Fin.sum_univ_one] using comm_order x (comm_order x (ha 0))
  obtain ⟨g, hg, hdg⟩ := collapse 0 2 2 le_rfl f hF hdF
  let b := g (fun _ => 0)
  have hb : b ∈ F 1 := by simpa [b] using hg (fun _ => 0) (fun _ => 0) (by simp)
  apply no_correction b hb
  have he := hdg (fun _ => 1) (fun _ => Y) (fun _ => lie_mem y)
  simpa [coboundary_zero, f, b, Fin.sum_univ_one] using he

lemma refute : ¬ (type_of% @OMA.S_mo_377984.main) := by
  intro h
  let : Algebra.Smooth K K := {}
  let : Module.Finite K G := inferInstanceAs (Module.Finite K G.toSubmodule)
  apply fails
  exact h K K G anc (by simp [anc]) (by simp [anc, lie_smul])

end

end OMA.P_mo_377984

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377984.main) :=
  OMA.P_mo_377984.refute
