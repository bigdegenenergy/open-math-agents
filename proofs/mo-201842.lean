import OMAStatements.S_mo_201842
import Mathlib.Algebra.Group.Hom.Basic

open OMA.S_mo_201842

namespace OMA.P_mo_201842

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

lemma hom_zero {f : A → B} (hf : IsAddHom f) : f 0 = 0 :=
  (AddMonoidHom.mk' f hf).map_zero

lemma exact_injective {f : A → B} {g : B → C} (hg : IsAddHom g)
    (hex : IsExactAt f g) (hf : ∀ a, f a = 0) : Function.Injective g := by
  let G := AddMonoidHom.mk' g hg
  intro x y hxy
  apply sub_eq_zero.mp
  have h : G (x - y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hxy
  obtain ⟨a, ha⟩ := (hex (x - y)).mp h
  exact ha.symm.trans (hf a)

lemma exact_surjective {f : A → B} {g : B → C} (hex : IsExactAt f g)
    (hg : ∀ b, g b = 0) : Function.Surjective f := fun b => (hex b).mp (hg b)

lemma trivial_middle {f : A → B} {g : B → C} (hf : IsAddHom f)
    (hex : IsExactAt f g) (ha : IsSubsingletonGroup A) (hc : IsSubsingletonGroup C) :
    IsSubsingletonGroup B := by
  intro b
  obtain ⟨a, rfl⟩ := exact_surjective hex (fun b => hc (g b)) b
  rw [ha a, hom_zero hf]

end OMA.P_mo_201842

open OMA.P_mo_201842

theorem OMA.solution : type_of% @OMA.S_mo_201842.main := by
  intro c H E _ _ α β δ hc les fiber base surj
  obtain ⟨ha, hb, hd, hinj, hab, hbd, hda⟩ := les
  obtain ⟨fiberZero, fiberOther, fiberBelow⟩ := fiber
  have fiber_pos (m : Int) (i : Nat) (hi : 1 ≤ i)
      (h : m < (c : Int) ∨ i ≠ c - 1) : IsSubsingletonGroup (E m i) := by
    by_cases he : i = c - 1
    · subst i
      exact fiberBelow m (h.resolve_right (fun hn => hn rfl))
    · exact fiberOther m i hi he
  have iso_zero (m : Int) (hm : 1 ≤ m) : IsGroupIso (α m 0) :=
    ⟨ha m 0, hinj m, exact_surjective (hab m 0) (fun x => fiberZero m hm (β m 0 x))⟩
  have iso_nat (n : Nat) : ∃ φ : H 0 0 → H (n : Int) 0, IsGroupIso φ := by
    induction n with
    | zero => exact ⟨id, fun _ _ => rfl, fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
    | succ n ih =>
      have hs : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
      have hp : ∃ φ : H 0 0 → H (((n + 1 : Nat) : Int) - 1) 0, IsGroupIso φ := by
        exact (congrArg (fun t : Int => ∃ φ : H 0 0 → H t 0, IsGroupIso φ) hs).mpr ih
      obtain ⟨φ, hφ, hφi, hφs⟩ := hp
      obtain ⟨hα, hαi, hαs⟩ := iso_zero (↑(n + 1)) (by omega)
      refine ⟨fun x => α (↑(n + 1)) 0 (φ x), ?_, fun x y h => hφi x y (hαi _ _ h), ?_⟩
      · intro x y
        exact (congrArg (α (↑(n + 1)) 0) (hφ x y)).trans (hα (φ x) (φ y))
      · intro y
        obtain ⟨z, rfl⟩ := hαs y
        obtain ⟨x, rfl⟩ := hφs z
        exact ⟨x, rfl⟩
  have vanish_nat (n : Nat) (i : Nat) (hi : 1 ≤ i)
      (h : (n : Int) < (c : Int) ∨ i ≠ c - 1) : IsSubsingletonGroup (H (n : Int) i) := by
    induction n with
    | zero => exact base i hi
    | succ n ih =>
      have hs : ((n + 1 : Nat) : Int) - 1 = (n : Int) := by omega
      have hp : IsSubsingletonGroup (H (((n + 1 : Nat) : Int) - 1) i) := by
        rw [hs]
        exact ih (h.imp (by omega) id)
      exact trivial_middle (ha _ i) (hab _ i) hp (fiber_pos _ i hi h)
  have delta_neg (m : Int) (hm : m ≤ 0) (j : Nat) (x : E m j) : δ m j x = 0 := by
    cases j with
    | zero => exact (hbd m 0 x).mpr (surj m x hm)
    | succ j =>
      have hx := fiber_pos m (j + 1) (by omega) (Or.inl (by omega)) x
      rw [hx, hom_zero (hd m (j + 1))]
  have vanish_neg_nat (n : Nat) (i : Nat) (hi : 1 ≤ i) :
      IsSubsingletonGroup (H (-(n : Int)) i) := by
    induction n with
    | zero => exact base i hi
    | succ n ih =>
      have hs : -(n : Int) - 1 = -((n + 1 : Nat) : Int) := by omega
      rw [← hs]
      obtain ⟨j, rfl⟩ : ∃ j : Nat, i = j + 1 := ⟨i - 1, by omega⟩
      have hα := exact_injective (ha (-(n : Int)) (j + 1)) (hda (-(n : Int)) j)
        (delta_neg (-(n : Int)) (by omega) j)
      intro x
      apply hα
      rw [hom_zero (ha (-(n : Int)) (j + 1))]
      exact ih _
  have vanish (k : Int) (i : Nat) (hi : 1 ≤ i)
      (h : k < (c : Int) ∨ i ≠ c - 1) : IsSubsingletonGroup (H k i) := by
    by_cases hk : 0 ≤ k
    · have he : ((k.toNat : Nat) : Int) = k := by omega
      rw [← he] at h ⊢
      exact vanish_nat _ i hi h
    · have he : -(((-k).toNat : Nat) : Int) = k := by omega
      rw [← he]
      exact vanish_neg_nat _ i hi
  have neg_exact (m : Int) (hm : m ≤ 0) : IsShortExact (α m 0) (β m 0) :=
    ⟨ha m 0, hb m 0, hinj m, hab m 0, fun x => surj m x hm⟩
  have top_exact (m : Int) (hm : (c : Int) ≤ m) :
      IsShortExact (α m (c - 1)) (β m (c - 1)) := by
    have hs : c - 1 = (c - 2) + 1 := by omega
    have hprev : IsSubsingletonGroup (E m (c - 2)) := by
      by_cases hz : c - 2 = 0
      · rw [hz]
        exact fiberZero m (by omega)
      · exact fiberOther m (c - 2) (by omega) (by omega)
    have hin : Function.Injective (α m ((c - 2) + 1)) :=
      exact_injective (ha m _) (hda m (c - 2)) (fun x => by
        rw [hprev x, hom_zero (hd m (c - 2))])
    refine ⟨ha m _, hb m _, ?_, hab m _, exact_surjective (hbd m _) ?_⟩
    · exact (congrArg (fun j => ∀ x y : H (m - 1) j, α m j x = α m j y → x = y) hs).mpr
        (fun _ _ h => hin h)
    · intro x
      exact vanish (m - 1) ((c - 1) + 1) (by omega) (Or.inr (by omega)) (δ m _ x)
  refine ⟨iso_nat, ?_, fun k i hi hn => vanish k i hi (Or.inr hn), ?_, top_exact, ?_⟩
  · exact fun k i hk hi => vanish k i hi (Or.inl (by omega))
  · exact ⟨iso_zero 1 (by omega), fun i hi => vanish 1 i hi (Or.inl (by omega)),
      neg_exact 0 (by omega), fun i hi => vanish (-1) i hi (Or.inl (by omega)), neg_exact⟩
  refine ⟨hb _ _, exact_injective (hb _ _) (hab _ _) ?_, (top_exact c (by omega)).2.2.2.2⟩
  intro x
  exact (vanish ((c : Int) - 1) (c - 1) (by omega) (Or.inl (by omega)) x).symm ▸
    hom_zero (ha (c : Int) (c - 1))
