import OMAStatements.S_mo_277680
import Mathlib.Order.Fin.Basic

open OMA.S_mo_277680

namespace OMA.P_mo_277680

theorem point_prime (K : TTCategory) {X : Type} (s : SupportDatum K X) (x : X) :
    IsPrimeIdeal K (balmerPrime K s x) := by
  unfold balmerPrime
  refine ⟨⟨s.supp_zero x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b h hb
    cases ha : s.supp a x
    · rfl
    · have := s.supp_retract x h ha
      simp_all
  · intro a h
    rw [s.supp_shift, h]
  · intro a h
    rw [s.supp_unshift, h]
  · intro a b ha hb
    simp [s.supp_oplus, ha, hb]
  · intro a b c h ha hc
    cases hb : s.supp b x
    · rfl
    · simpa [ha, hc] using s.supp_tri x h hb
  · intro a b ha
    simp [s.supp_tensor, ha]
  · intro a b hb
    simp [s.supp_tensor, hb]
  · simp [s.supp_unit]
  · intro a b h
    exact Bool.and_eq_false_iff.mp (by simpa only [s.supp_tensor] using h)

theorem classify (K : TTCategory) (X : Type) (s : SupportDatum K X) (pts : List X)
    (cover : ∀ x : X, x ∈ pts)
    (lower : ∀ {a b : K.Obj}, (∀ x, s.supp a x = true → s.supp b x = true) →
      ∀ I, IsThickTensorIdeal K I → I b → I a)
    (complements : ∀ x : X, ∃ c : K.Obj, ∀ y : X, s.supp c y = false ↔ y = x)
    (P : K.Obj → Prop) (hp : IsPrimeIdeal K P) :
    ∃ x : X, (∀ a, P a ↔ balmerPrime K s x a) ∧
      (∀ y : X, (∀ a, P a ↔ balmerPrime K s y a) → y = x) := by
  classical
  have hex : ∃ x c, P c ∧ ∀ y : X, s.supp c y = false ↔ y = x := by
    by_contra hn
    have empty (l : List X) : ∃ a, ¬ P a ∧ ∀ x ∈ l, s.supp a x = false := by
      induction l with
      | nil => exact ⟨K.unit, hp.proper, by simp⟩
      | cons x l ih =>
        obtain ⟨c, hc⟩ := complements x
        obtain ⟨a, ha, hs⟩ := ih
        refine ⟨K.tensor c a, fun h => (hp.prime h).elim
          (fun hpc => hn ⟨x, c, hpc, hc⟩) ha, ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · simp [s.supp_tensor, (hc y).2 rfl]
        · simp [s.supp_tensor, hs y hy]
    obtain ⟨a, ha, hs⟩ := empty pts
    exact ha (lower (fun x h => by simp [hs x (cover x)] at h) P hp.ideal hp.ideal.zero_mem)
  obtain ⟨x, c, hpC, hc⟩ := hex
  refine ⟨x, ?_, fun y hy => (hc y).mp ((hy c).mp hpC)⟩
  intro a
  change P a ↔ s.supp a x = false
  constructor
  · intro ha
    cases hx : s.supp a x
    · rfl
    · exfalso
      apply hp.proper (lower (b := K.oplus a c) ?_ P hp.ideal (hp.ideal.oplus_closed ha hpC))
      intro y _
      by_cases hy : y = x
      · subst y
        simp [s.supp_oplus, hx]
      · cases hcy : s.supp c y
        · exact (hy ((hc y).mp hcy)).elim
        · simp [s.supp_oplus, hcy]
  · intro ha
    apply lower (b := c) ?_ P hp.ideal hpC
    intro y hy
    cases hcy : s.supp c y
    · have he := (hc y).mp hcy
      subst y
      simp [ha] at hy
    · rfl

abbrev model (A : Type) [Lattice A] [BoundedOrder A] : TTCategory where
  Obj := A
  zero := ⊥
  unit := ⊤
  oplus := (· ⊔ ·)
  shift := id
  unshift := id
  tensor := (· ⊓ ·)
  isTri := fun _ _ _ => False
  isRetract := (· ≤ ·)
  tri_rotate := False.elim
  tri_rotate_inv := False.elim
  retract_refl := le_refl
  retract_oplus_left := fun _ _ => le_sup_left
  retract_oplus_right := fun _ _ => le_sup_right
  tensor_comm_retract := fun a b => (inf_comm a b).le
  tensor_unit_retract := fun a => le_inf le_top le_rfl

theorem below_prime {A : Type} [Lattice A] [BoundedOrder A] (t : A)
    (ht : ¬ ⊤ ≤ t) (hm : ∀ a b, a ⊓ b ≤ t → a ≤ t ∨ b ≤ t) :
    IsPrimeIdeal (model A) (fun a => a ≤ t) :=
  ⟨⟨bot_le, fun h hb => le_trans h hb, id, id, sup_le, False.elim,
    fun ha => le_trans inf_le_left ha, fun hb => le_trans inf_le_right hb⟩, ht, hm _ _⟩

theorem product_primes :
    ∃ P_U P_Z : (model (Bool × Bool)).Obj → Prop,
      IsPrimeIdeal (model (Bool × Bool)) P_U ∧ IsPrimeIdeal (model (Bool × Bool)) P_Z ∧
      ¬ (∀ a, P_U a → P_Z a) ∧ ¬ (∀ a, P_Z a → P_U a) ∧
      ∀ P, IsPrimeIdeal (model (Bool × Bool)) P →
        (∀ a, P a ↔ P_U a) ∨ (∀ a, P a ↔ P_Z a) := by
  refine ⟨(· ≤ (false, true)), (· ≤ (true, false)), below_prime _ (by decide) ?_,
    below_prime _ (by decide) ?_, fun h => ?_, fun h => ?_, ?_⟩
  · intro a b h
    change _ ∧ _ at h
    rcases inf_le_iff.mp h.1 with h | h
    · exact Or.inl ⟨h, le_top⟩
    · exact Or.inr ⟨h, le_top⟩
  · intro a b h
    change _ ∧ _ at h
    rcases inf_le_iff.mp h.2 with h | h
    · exact Or.inl ⟨le_top, h⟩
    · exact Or.inr ⟨le_top, h⟩
  · exact (by decide : ¬ ((false, true) ≤ (true, false))) (h (false, true) le_rfl)
  · exact (by decide : ¬ ((true, false) ≤ (false, true))) (h (true, false) le_rfl)
  · intro P hp
    have hb : P (false, false) := hp.ideal.zero_mem
    have ht : ¬ P (true, true) := hp.proper
    have he : P (false, true) ∨ P (true, false) :=
      hp.prime (a := (false, true)) (b := (true, false)) hb
    have hn (h₁ : P (false, true)) (h₂ : P (true, false)) : False :=
      ht (hp.ideal.oplus_closed (a := (false, true)) (b := (true, false)) h₁ h₂)
    rcases he with h | h
    · left
      have hn' : ¬ P (true, false) := hn h
      rintro ⟨a, b⟩
      cases a <;> cases b <;> simp_all [Prod.le_def]
    · right
      have hn' : ¬ P (false, true) := fun h' => hn h' h
      rintro ⟨a, b⟩
      cases a <;> cases b <;> simp_all [Prod.le_def]

end OMA.P_mo_277680

open OMA.P_mo_277680

theorem OMA.solution : type_of% @OMA.S_mo_277680.main := by
  refine ⟨?_, ?_, classify, ?_, ?_⟩
  · intro K X s x
    refine ⟨point_prime K s x, fun a => ?_⟩
    cases h : s.supp a x <;> simp [balmerClosed, balmerPrime, h]
  · intro K X s sep x y hxy h
    obtain ⟨a, ha, hb⟩ := sep y x hxy.symm
    have hf : s.supp a y = false := h a hb
    simp [ha] at hf
  · refine ⟨model Bool, (· ≤ false), below_prime false (by decide) (fun _ _ => inf_le_iff.mp), ?_⟩
    intro P hp a
    have hb : P false := hp.ideal.zero_mem
    have ht : ¬ P true := hp.proper
    cases a
    · exact iff_of_true hb le_rfl
    · exact iff_of_false ht (by decide)
  · refine ⟨model (Bool × Bool), model (Fin 3), product_primes, ?_⟩
    refine ⟨(· ≤ 0), (· ≤ 1), below_prime 0 (by decide) (fun _ _ => inf_le_iff.mp),
      below_prime 1 (by decide) (fun _ _ => inf_le_iff.mp), ?_, ⟨1, le_rfl, by decide⟩⟩
    exact fun _ h => le_trans h (by decide : (0 : Fin 3) ≤ 1)
