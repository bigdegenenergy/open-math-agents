import OMAStatements.S_mo_442351

open OMA.S_mo_442351

namespace OMA.P_mo_442351

def f (a : Vertex) : Vertex := if a = 0 then 1 else a
def g (a : Vertex) : Vertex := if a = 3 then 3 else 2
def c (_ : Vertex) : Vertex := 3

def preserves (p : Vertex → Vertex) : Prop :=
  ∀ a b, ZigzagLE a b → ZigzagLE (p a) (p b)

lemma fp : preserves f := by
  unfold preserves
  decide

lemma gp : preserves g := by
  unfold preserves
  decide

lemma cp : preserves c := by
  intro a b h
  exact Or.inl rfl

lemma ip : preserves id := by
  intro a b h
  exact h

lemma ztrans (a b c : Vertex) :
    ZigzagLE a b → ZigzagLE b c → ZigzagLE a c := by
  revert a b c
  decide

lemma ifrel : ∀ a : Vertex, ZigzagLE (id a) (f a) := by decide
lemma gfrel : ∀ a : Vertex, ZigzagLE (g a) (f a) := by decide
lemma gcrel : ∀ a : Vertex, ZigzagLE (g a) (c a) := by decide

def mapped (p : Vertex → Vertex) (hp : preserves p) (n : ℕ) (x : Chain n) :
    Chain n :=
  ⟨fun i => p (x.val i), fun i j h => hp _ _ (x.property i j h)⟩

lemma mapped_seq (p : Vertex → Vertex) (hp : preserves p) :
    SequenceMap (mapped p hp) := by
  intro m n θ x
  rfl

def hom (p q : Vertex → Vertex) (hp : preserves p) (hq : preserves q)
    (hpq : ∀ a, ZigzagLE (p a) (q a)) (n : ℕ) (x : Chain n)
    (s : Fin (n+1) →o Fin 2) : Chain n :=
  ⟨fun i => if s i = 0 then p (x.val i) else q (x.val i), by
    intro i j hij
    have hs := s.monotone hij
    by_cases hi : s i = 0
    · by_cases hj : s j = 0
      · simpa [hi, hj] using hp _ _ (x.property i j hij)
      · simp only [hi, hj, if_true, if_false]
        exact ztrans _ _ _ (hp _ _ (x.property i j hij)) (hpq _)
    · have hj : s j ≠ 0 := by
        intro h
        rw [h] at hs
        exact hi (Fin.le_zero_iff.mp hs)
      simpa [hi, hj] using hq _ _ (x.property i j hij)⟩

lemma mapped_hom (p q : Vertex → Vertex) (hp : preserves p) (hq : preserves q)
    (hpq : ∀ a, ZigzagLE (p a) (q a)) :
    HasHomotopy (mapped p hp) (mapped q hq) := by
  refine ⟨hom p q hp hq hpq, ?_, ?_, ?_⟩
  · intro m n θ x s
    rfl
  · intro n x
    rfl
  · intro n x
    rfl

lemma mapped_id : mapped id ip = fun _ x => x := by
  funext n x
  apply Subtype.ext
  rfl

lemma mapped_c : mapped c cp = collapse := by
  funext n x
  rfl

def point (a : Vertex) : Chain 0 :=
  ⟨fun _ => a, fun _ _ _ => Or.inl rfl⟩

def edge (a b : Vertex) (hab : ZigzagLE a b) : Chain 1 :=
  ⟨fun i => if i = 0 then a else b, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [ZigzagLE]⟩

lemma edge_head (S : (n : ℕ) → Chain n → Chain (n+1))
    (hn : ∀ (m n : ℕ) (θ : Fin (m+1) →o Fin (n+1)) (x : Chain n),
      res (lift θ) (S n x) = S m (res θ x))
    (a b : Vertex) (hab : ZigzagLE a b) :
    (S 0 (point a)).val 0 = (S 0 (point b)).val 0 := by
  have h0 := congrArg (fun x : Chain 1 => x.val 0)
    (hn 0 1 (OrderHom.const _ 0) (edge a b hab))
  have h1 := congrArg (fun x : Chain 1 => x.val 0)
    (hn 0 1 (OrderHom.const _ 1) (edge a b hab))
  change (S 1 (edge a b hab)).val 0 = (S 0 (point a)).val 0 at h0
  change (S 1 (edge a b hab)).val 0 = (S 0 (point b)).val 0 at h1
  exact h0.symm.trans h1

lemma below_head (S : (n : ℕ) → Chain n → Chain (n+1))
    (ht : ∀ n x, tail (S n x) = x) (a : Vertex) :
    ZigzagLE ((S 0 (point a)).val 0) a := by
  have h := congrArg (fun x : Chain 0 => x.val 0) (ht 0 (point a))
  change (S 0 (point a)).val 1 = a at h
  have hh := (S 0 (point a)).property 0 1 (by decide)
  rw [h] at hh
  exact hh

lemma impossible : ¬ ∃ a : Vertex, ZigzagLE a 0 ∧ ZigzagLE a 2 := by decide

end OMA.P_mo_442351

open OMA.P_mo_442351

theorem OMA.solution : type_of% @OMA.S_mo_442351.main := by
  constructor
  · refine ⟨mapped f fp, mapped g gp, mapped_seq _ _, mapped_seq _ _, ?_, ?_, ?_⟩
    · rw [← mapped_id]
      exact mapped_hom _ _ _ _ ifrel
    · exact mapped_hom _ _ _ _ gfrel
    · rw [← mapped_c]
      exact mapped_hom _ _ _ _ gcrel
  · rintro ⟨S, ht, hn⟩
    have e01 := edge_head S hn 0 1 (by decide)
    have e21 := edge_head S hn 2 1 (by decide)
    have eq02 := e01.trans e21.symm
    have h0 := below_head S ht 0
    have h2 := below_head S ht 2
    rw [← eq02] at h2
    exact impossible ⟨_, h0, h2⟩
