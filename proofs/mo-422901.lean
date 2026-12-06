import OMAStatements.S_mo_422901

open OMA.S_mo_422901
open Ordinal

namespace OMA.P_mo_422901

lemma finite_bound {o : Ordinal} {X : Set (Set.Iio o)} (n : ℕ)
    (h : ∀ x ∈ X, (x : Ordinal) < (n : Ordinal)) : X.Finite := by
  have hf : (Set.Iio (n : Ordinal)).Finite := by
    rw [← Ordinal.natCast_image_Iio]
    exact (Set.toFinite (Set.Iio n)).image _
  letI : Finite (Set.Iio (n : Ordinal)) := hf
  exact Finite.of_injective (fun x : X => (⟨x.1.1, h x.1 x.2⟩ : Set.Iio (n : Ordinal)))
    (fun a b e => Subtype.ext (Subtype.ext (congrArg (fun t : Set.Iio (n : Ordinal) => t.1) e)))

lemma small_countable {o : Ordinal} {X : Set (Set.Iio o)}
    (h : ∀ x ∈ X, (x : Ordinal) < ω) : Countable X := by
  classical
  let f : X → ℕ := fun x => Classical.choose (Ordinal.lt_omega0.mp (h x.1 x.2))
  have hf (x : X) : (x.1 : Ordinal) = (f x : Ordinal) :=
    Classical.choose_spec (Ordinal.lt_omega0.mp (h x.1 x.2))
  exact ⟨⟨f, fun a b e => Subtype.ext (Subtype.ext (by rw [hf a, hf b, e]))⟩⟩

lemma finite_not_icc {A : Type*} [LinearOrder A] {X : Set A} (hf : X.Finite) : ¬ ICC X := by
  classical
  rintro ⟨⟨a, ha, b, hb, hab⟩, hr, _⟩
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image X id hf ⟨a, ha⟩
  obtain ⟨e⟩ := hr {m} ⟨by simpa using hm, fun x hx => ⟨m, by simp, hmax x hx⟩⟩
  have ee : e ⟨a, ha⟩ = e ⟨b, hb⟩ := Subtype.ext
    ((Set.mem_singleton_iff.mp (e ⟨a, ha⟩).2).trans (Set.mem_singleton_iff.mp (e ⟨b, hb⟩).2).symm)
  exact hab (congrArg Subtype.val (e.injective ee))

lemma reg_small {o : Ordinal} {X : Set (Set.Iio o)} (hi : X.Infinite)
    (h : ∀ x ∈ X, (x : Ordinal) < ω) : RegularSet X := by
  intro Y hY
  have hsmall : ∀ y ∈ Y, (y : Ordinal) < ω := fun y hy => h y (hY.1 hy)
  letI : Countable X := small_countable h
  letI : Countable Y := small_countable hsmall
  letI : Infinite X := hi.to_subtype
  have hyi : Y.Infinite := by
    intro hyf
    obtain ⟨a, ha⟩ := hi.nonempty
    obtain ⟨b, hb, _⟩ := hY.2 a ha
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image Y id hyf ⟨b, hb⟩
    obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (hsmall m hm)
    apply hi (finite_bound (n+1) _)
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hY.2 x hx
    have hxm : (x : Ordinal) ≤ (m : Ordinal) := hxy.trans (hmax y hy)
    rw [hn] at hxm
    exact hxm.trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  letI : Infinite Y := hyi.to_subtype
  exact nonempty_equiv_of_countable

lemma regular_small_point {o : Ordinal} (x : Set.Iio o) (hx : (x : Ordinal) < ω) :
    RegularPoint x := by
  classical
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hx
  cases n with
  | zero =>
    refine ⟨∅, ?_, ?_⟩
    · intro Y hY
      have he : Y = ∅ := Set.eq_empty_of_subset_empty hY.1
      subst Y
      exact ⟨Equiv.refl _⟩
    · intro m
      have hz : x ≤ m := by change (x : Ordinal) ≤ (m : Ordinal); simpa [hn]
      simp [hz]
  | succ n =>
    let y : Set.Iio o := ⟨n, (show (n : Ordinal) < (x : Ordinal) by rw [hn]; exact_mod_cast Nat.lt_succ_self n).trans x.2⟩
    refine ⟨{y}, ?_, ?_⟩
    · intro Y hY
      obtain ⟨z, hz, _⟩ := hY.2 y (by simp)
      have hzy : z = y := Set.mem_singleton_iff.mp (hY.1 hz)
      have he : Y = {y} := Set.Subset.antisymm hY.1 (by simpa [← hzy] using hz)
      subst Y
      exact ⟨Equiv.refl _⟩
    · intro m
      simp only [Set.mem_singleton_iff, forall_eq]
      change (n : Ordinal) < (m : Ordinal) ↔ (x : Ordinal) ≤ (m : Ordinal)
      rw [hn, Nat.cast_succ, ← Order.succ_eq_add_one, Order.succ_le_iff]

lemma icc_small {o : Ordinal} {X : Set (Set.Iio o)} (hi : X.Infinite)
    (h : ∀ x ∈ X, (x : Ordinal) < ω) : ICC X := by
  obtain ⟨a, ha⟩ := hi.nonempty
  obtain ⟨b, hb, hba⟩ := hi.exists_notMem_finite (Set.finite_singleton a)
  exact ⟨⟨a, ha, b, hb, Ne.symm (by simpa using hba)⟩, reg_small hi h,
    fun x hx => regular_small_point x (h x hx)⟩

end OMA.P_mo_422901

open OMA.P_mo_422901

theorem OMA.solution : type_of% @OMA.S_mo_422901.main := by
  classical
  intro o
  constructor
  · intro H
    rcases lt_trichotomy o ω with ho | rfl | ho
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
      have hf (X : Set (Set.Iio (n : Ordinal))) : X.Finite := finite_bound n (fun x _ => x.2)
      obtain ⟨l, hl⟩ := (H Set.univ).mpr (fun ⟨Y, hy, _⟩ => finite_not_icc (hf Y) hy)
      exact False.elim ((lt_irrefl l) ((hl l).mpr le_rfl l (Set.mem_univ l)))
    · rfl
    · let X : Set (Set.Iio o) := {x | (x : Ordinal) < ω}
      let f : ℕ → X := fun n => ⟨⟨n, (Ordinal.natCast_lt_omega0 n).trans ho⟩, Ordinal.natCast_lt_omega0 n⟩
      have hfi : Function.Injective f := by
        intro a b e
        have ee : (a : Ordinal) = (b : Ordinal) := congrArg (fun x : X => x.1.1) e
        exact_mod_cast ee
      letI : Infinite X := Infinite.of_injective f hfi
      have hi : X.Infinite := Set.infinite_coe_iff.mp inferInstance
      have hc : ICC X := icc_small hi (fun _ hx => hx)
      have hl : IsLimit (⟨ω, ho⟩ : Set.Iio o) X := by
        intro m
        constructor
        · intro hm
          exact Ordinal.omega0_le.mpr (fun n => le_of_lt (hm (f n).1 (f n).2))
        · intro hm x hx
          exact lt_of_lt_of_le hx hm
      exact False.elim ((H X).mp ⟨_, hl⟩ ⟨X, hc, ⟨Equiv.refl _⟩⟩)
  · rintro rfl X
    constructor
    · rintro ⟨l, hl⟩ ⟨Y, hy, ⟨e⟩⟩
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp l.2
      have hf : X.Finite := finite_bound n (fun x hx => by rw [← hn]; exact (hl l).mpr le_rfl x hx)
      letI : Finite X := hf
      exact finite_not_icc (Finite.of_injective e.symm e.symm.injective : Finite Y) hy
    · intro H
      have hf : X.Finite := by
        by_contra hh
        exact H ⟨X, icc_small hh (fun x _ => x.2), ⟨Equiv.refl _⟩⟩
      rcases X.eq_empty_or_nonempty with rfl | hn
      · refine ⟨⟨0, Ordinal.omega0_pos⟩, ?_⟩
        intro m
        have hz : (⟨0, Ordinal.omega0_pos⟩ : Set.Iio ω) ≤ m := (show (0 : Ordinal) ≤ (m : Ordinal) from zero_le)
        simp [hz]
      · obtain ⟨m, hm, hmax⟩ := Set.exists_max_image X id hf hn
        obtain ⟨n, he⟩ := Ordinal.lt_omega0.mp m.2
        refine ⟨⟨(n+1 : ℕ), Ordinal.natCast_lt_omega0 _⟩, ?_⟩
        intro l
        have hs : m < l ↔ ((n+1 : ℕ) : Ordinal) ≤ (l : Ordinal) := by
          change (m : Ordinal) < (l : Ordinal) ↔ _
          rw [he, Nat.cast_succ, ← Order.succ_eq_add_one, Order.succ_le_iff]
        exact ⟨fun h => hs.mp (h m hm), fun h x hx => (hmax x hx).trans_lt (hs.mpr h)⟩
