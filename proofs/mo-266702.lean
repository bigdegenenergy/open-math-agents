import OMAStatements.S_mo_266702
import Mathlib

open OMA.S_mo_266702

namespace OMA.P_mo_266702

variable {L : Type*} [Field L] {φ : L → L}

lemma sum_ne_zero (h₁ : φ 1 = 1) (hw : ∃ w, φ w ≠ w) (a : L) :
    ∃ z, z + a * φ z ≠ 0 := by
  by_cases h : 1 + a = 0
  · obtain ⟨w, hw'⟩ := hw
    have ha : a = -1 := by linear_combination h
    refine ⟨w, ?_⟩
    rw [ha, neg_one_mul, ← sub_eq_add_neg, sub_ne_zero]
    exact hw'.symm
  · exact ⟨1, by simpa [h₁] using h⟩

lemma lineData (ha : ∀ x y, φ (x + y) = φ x + φ y)
    (hm : ∀ x y, φ (x * y) = φ x * φ y) (hi : ∀ x, φ (φ x) = x)
    (hw : ∃ w, φ w ≠ w) (a b : L) (hh : ∀ x, a * φ (a * φ x + b) + b = x) :
    (a * φ a = 1 ∧ a * φ b + b = 0) ∧
    ∃ u v, u ≠ 0 ∧ (∀ y, u * φ y + u * v = a * φ (u * y + u * v) + b) ∧
      Nonempty ({y : L // φ y = y} ≃ {x : L // a * φ x + b = x}) := by
  have h₀ : φ 0 = 0 := by
    have h := ha 0 0
    rw [zero_add] at h
    linear_combination -h
  have h₁ : φ 1 = 1 := by simpa [hi] using (hm 1 (φ 1)).symm
  have hb : a * φ b + b = 0 := by simpa [h₀] using hh 0
  have hn : a * φ a = 1 := by
    have h := hh 1
    rw [ha, hm, hi, mul_one, mul_add, add_assoc, hb, add_zero] at h
    exact h
  refine ⟨⟨hn, hb⟩, ?_⟩
  obtain ⟨s, hs⟩ := sum_ne_zero h₁ hw a
  let u := s + a * φ s
  have hu : a * φ u = u := by
    dsimp [u]
    rw [ha, hm, hi, mul_add, ← mul_assoc, hn, one_mul, add_comm]
  obtain ⟨z, hz⟩ := sum_ne_zero h₁ hw (1 : L)
  let d := z + φ z
  have hd : d ≠ 0 := by simpa [d] using hz
  have hφd : φ d = d := by simp [d, ha, hi, add_comm]
  let r := z / d
  have hrd : r * d = z := div_mul_cancel₀ z hd
  have hφrd : φ r * d = φ z := by simpa only [hm, hφd] using congrArg φ hrd
  have hr : r + φ r = 1 := by
    apply mul_right_cancel₀ hd
    rw [add_mul, hrd, hφrd, one_mul]
  let c := b * r
  have hc : a * φ c + b = c := by
    dsimp [c]
    rw [hm, ← mul_assoc]
    linear_combination φ r * hb - b * hr
  have hh' (y : L) : a * φ (u * y + c) + b = u * φ y + c := by
    rw [ha, hm, mul_add, ← mul_assoc, hu, add_assoc, hc]
  have hv : u * (c / u) = c := by rw [mul_comm, div_mul_cancel₀ _ hs]
  refine ⟨u, c / u, hs, fun y => by rw [hv, hh'], ?_⟩
  let e : L ≃ L := (Equiv.mulLeft₀ u hs).trans (Equiv.addRight c)
  refine ⟨e.subtypeEquiv (fun y => ?_)⟩
  change φ y = y ↔ a * φ (u * y + c) + b = u * y + c
  rw [hh']
  constructor
  · exact fun h => congrArg e h
  · intro h
    apply e.injective
    exact h

open Fin in
lemma triangle (ha : ∀ x y, φ (x + y) = φ x + φ y)
    (hm : ∀ x y, φ (x * y) = φ x * φ y) (hi : ∀ x, φ (φ x) = x)
    (hw : ∃ w, φ w ≠ w) (n : ℕ) (a : Fin n → L)
    (f : Fin n → (Fin n → L) → L)
    (hf : ∀ i x y, (∀ j : Fin n, j.val < i.val → x j = y j) → f i x = f i y)
    (hF : ∀ x, triFrob φ a f (triFrob φ a f x) = x) :
    Nonempty ((Fin n → {y : L // φ y = y}) ≃
      {x : Fin n → L // triFrob φ a f x = x}) := by
  induction n with
  | zero =>
    let x : Fin 0 → L := Fin.elim0
    exact ⟨⟨fun _ => ⟨x, Subsingleton.elim _ _⟩, fun _ => Fin.elim0,
      fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩⟩
  | succ n ih =>
    let a' (i : Fin n) := a i.castSucc
    let f' (i : Fin n) (p : Fin n → L) := f i.castSucc (snoc p 0)
    let A := triFrob φ a' f'
    let F := triFrob φ a f
    let b (p : Fin n → L) := f (last n) (snoc p 0)
    let B (p : Fin n → L) (t : L) := a (last n) * φ t + b p
    have same (i : Fin (n+1)) (p : Fin n → L) (t : L) :
        f i (snoc p t) = f i (snoc p 0) := by
      apply hf
      intro j hj
      have h : j.val < n := Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ i.isLt)
      rw [← castSucc_castLT j h, snoc_castSucc, snoc_castSucc]
    have step (p : Fin n → L) (t : L) : F (snoc p t) = snoc (A p) (B p t) := by
      funext i
      refine lastCases ?_ (fun j => ?_) i
      · simp only [F, triFrob, snoc_last, same, B, b]
      · simp only [F, A, triFrob, snoc_castSucc, same, a', f']
    have hsub (i : Fin n) (p q : Fin n → L)
        (h : ∀ j : Fin n, j.val < i.val → p j = q j) : f' i p = f' i q := by
      apply hf
      intro j hj
      have hj' : j.val < n := Nat.lt_trans hj i.isLt
      rw [← castSucc_castLT j hj', snoc_castSucc, snoc_castSucc]
      exact h _ hj
    have twice (p : Fin n → L) (t : L) : A (A p) = p ∧ B (A p) (B p t) = t := by
      have h : F (F (snoc p t)) = snoc p t := hF _
      rwa [step, step, snoc_inj] at h
    obtain ⟨e⟩ := ih a' f' hsub (fun p => (twice p 0).1)
    let K := {y : L // φ y = y}
    let P := {p : Fin n → L // A p = p}
    let Q (p : P) := {t : L // B p.val t = t}
    have fiber (p : P) : Nonempty (K ≃ Q p) := by
      have h (t : L) : B p.val (B p.val t) = t := by
        simpa only [p.property] using (twice p.val t).2
      obtain ⟨_, _, _, _, he⟩ := (lineData ha hm hi hw (a (last n)) (b p.val) h).2
      exact he
    let out : (P × K) ≃ {x : Fin (n+1) → L // F x = x} :=
      Equiv.ofBijective
        (fun (p, t) => let q := Classical.choice (fiber p) t
                      ⟨snoc p.val q.val, by rw [step, p.property, q.property]⟩)
        (by
          constructor
          · rintro ⟨p, t⟩ ⟨p', t'⟩ h
            have hval := congrArg (fun x : {x : Fin (n+1) → L // F x = x} => x.val) h
            change snoc (α := fun _ => L) p.val (Classical.choice (fiber p) t).val =
                snoc p'.val (Classical.choice (fiber p') t').val at hval
            rw [snoc_inj] at hval
            have hp : p = p' := Subtype.ext hval.1
            subst p'
            exact Prod.ext rfl ((Classical.choice (fiber p)).injective (Subtype.ext hval.2))
          · intro ⟨x, hx⟩
            rw [← snoc_init_self x, step, snoc_inj] at hx
            let p : P := ⟨init x, hx.1⟩
            let q : Q p := ⟨x (last n), hx.2⟩
            refine ⟨(p, (Classical.choice (fiber p)).symm q), Subtype.ext ?_⟩
            change snoc (init x) (((Classical.choice (fiber p)) ((Classical.choice (fiber p)).symm q)).val) = x
            rw [Equiv.apply_symm_apply, snoc_init_self])
    exact ⟨(snocEquiv (fun _ : Fin (n+1) => K)).symm.trans
      ((Equiv.prodComm _ _).trans ((e.prodCongr (Equiv.refl K)).trans out))⟩

def finiteMap (p : Fin 2 × Fin 2) :
    {q : Fin 4 × Fin 4 // f4F1 q.1 = q.1 ∧ f4F2 q.1 q.2 = q.2} :=
  ⟨(if p.1 = 0 then 1 else 2, if p.2 = 0 then 1 else 3), by
    split <;> split <;> decide⟩

end OMA.P_mo_266702

open OMA.P_mo_266702

theorem OMA.solution : type_of% @OMA.S_mo_266702.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L _ φ ha hm hi hw a b hh
    obtain ⟨h, u, v, hu, hv, ⟨e⟩⟩ := lineData ha hm hi hw a b hh
    exact ⟨h, u, v, hu, hv, e, e.injective, e.surjective⟩
  · intro L _ φ ha hm hi hw n a f hf hF
    obtain ⟨e⟩ := triangle ha hm hi hw n a f hf hF
    exact ⟨e, e.injective, e.surjective⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      finiteMap, ?_, ?_⟩
    · change ∀ p q, finiteMap p = finiteMap q → p = q
      decide
    · intro ⟨⟨x, y⟩, h⟩
      have hpre : ∀ x y : Fin 4, f4F1 x = x ∧ f4F2 x y = y →
          ∃ p : Fin 2 × Fin 2, (finiteMap p).val = (x, y) := by decide
      obtain ⟨p, hp⟩ := hpre x y h
      exact ⟨p, Subtype.ext hp⟩
