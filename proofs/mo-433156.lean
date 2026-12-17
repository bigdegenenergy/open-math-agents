import OMAStatements.S_mo_433156
import Mathlib

open OMA.S_mo_433156

namespace OMA.P_mo_433156

open Ordinal Cardinal

instance instLO {n : ℕ} (A : FinLanModel n) : LinearOrder A.Carrier := A.linOrder
instance instFT {n : ℕ} (A : FinLanModel n) : Fintype A.Carrier := A.fintype
instance instNE {n : ℕ} (A : FinLanModel n) : Nonempty A.Carrier := A.nonempty

lemma le_top {n : ℕ} (A : FinLanModel n) (x : A.Carrier) : x ≤ A.top :=
  Finset.le_max' _ _ (Finset.mem_univ x)

lemma top_eq {n : ℕ} (A : FinLanModel n) (t : A.Carrier) (h : ∀ x, x ≤ t) : A.top = t :=
  le_antisymm (h _) (le_top A t)

lemma omega1_eq : Omega1 = ω₁ := Cardinal.ord_aleph 1

lemma omega_lt : ω < Omega1 := by rw [omega1_eq]; exact Ordinal.omega0_lt_omega_one

lemma omega1_lim : Order.IsSuccLimit Omega1 := Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

lemma om_add_lt (j : ℕ) : ω + (j : Ordinal.{0}) < Omega1 := by
  induction j with
  | zero => simpa using omega_lt
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, Ordinal.add_one_eq_succ]
    exact omega1_lim.succ_lt ih

def natD (j : ℕ) : Omega1Dom := ⟨j, lt_trans (Ordinal.natCast_lt_omega0 j) omega_lt⟩

def vals {n : ℕ} (Q : Prop → Prop → Prop) (M : LanModel n) (A : FinLanModel n) :
    Set Ordinal.{0} :=
  {γ | ∃ f : A.Carrier → Omega1Dom, StrictMono f ∧
    (∀ i x y, Q (A.rel i x y) (M.rel i (f x) (f y))) ∧ (f A.top).1 = γ}

def canon {n : ℕ} (j : ℕ) (r : Fin n → Fin (j+1) → Fin (j+1) → Prop) : FinLanModel n :=
  ⟨Fin (j+1), inferInstance, inferInstance, inferInstance, r⟩

lemma canon_top {n : ℕ} (j : ℕ) (r : Fin n → Fin (j+1) → Fin (j+1) → Prop) :
    (canon j r).top = Fin.last j :=
  top_eq _ _ (fun x => Fin.le_last (n := j) x)

lemma vals_iso {n : ℕ} (Q : Prop → Prop → Prop) (M : LanModel n) (A : FinLanModel n) (j : ℕ)
    (h : Fintype.card A.Carrier = j + 1) :
    vals Q M A = vals Q M (canon j (fun i a b => A.rel i (Fintype.orderIsoFinOfCardEq A.Carrier h a)
      (Fintype.orderIsoFinOfCardEq A.Carrier h b))) := by
  set e := Fintype.orderIsoFinOfCardEq A.Carrier h
  have htop : A.top = e (canon j (fun i a b => A.rel i (e a) (e b))).top := by
    apply top_eq
    intro x
    rw [← e.apply_symm_apply x]
    exact e.monotone (le_top (canon j (fun i a b => A.rel i (e a) (e b))) (e.symm x))
  ext γ
  constructor
  · rintro ⟨f, hf, hr, rfl⟩
    refine ⟨f ∘ e, hf.comp e.strictMono, fun i x y => hr i (e x) (e y), ?_⟩
    rw [htop]
    rfl
  · rintro ⟨f, hf, hr, rfl⟩
    refine ⟨f ∘ e.symm, hf.comp e.symm.strictMono, fun i x y => ?_, ?_⟩
    · have := hr i (e.symm x) (e.symm y)
      change Q (A.rel i (e (e.symm x)) (e (e.symm y))) _ at this
      rwa [e.apply_symm_apply, e.apply_symm_apply] at this
    · rw [htop]
      exact congrArg (fun z => (f z).1) (e.symm_apply_apply _)

def strat {n : ℕ} (Q : Prop → Prop → Prop) (M : LanModel n) (k : ℕ) : Set Ordinal.{0} :=
  {α | ∃ A : FinLanModel n, Fintype.card A.Carrier ≤ k ∧ IsLeast (vals Q M A) α}

lemma strat_finite {n : ℕ} (Q : Prop → Prop → Prop) (M : LanModel n) (k : ℕ) :
    (strat Q M k).Finite := by
  let F : (Σ j : Fin k, (Fin n → Fin (j.1+1) → Fin (j.1+1) → Prop)) → Ordinal.{0} :=
    fun p => sInf (vals Q M (canon p.1.1 p.2))
  apply (Set.finite_range F).subset
  rintro α ⟨A, hk, hl⟩
  have hpos : 0 < Fintype.card A.Carrier := Fintype.card_pos
  have h : Fintype.card A.Carrier = (Fintype.card A.Carrier - 1) + 1 := by omega
  refine ⟨⟨⟨Fintype.card A.Carrier - 1, by omega⟩, fun i a b =>
    A.rel i (Fintype.orderIsoFinOfCardEq A.Carrier h a)
      (Fintype.orderIsoFinOfCardEq A.Carrier h b)⟩, ?_⟩
  show sInf (vals Q M (canon _ _)) = α
  rw [← vals_iso Q M A _ h]
  exact hl.csInf_eq

def sset {n : ℕ} (Q : Prop → Prop → Prop) (M : LanModel n) : Set Ordinal.{0} :=
  {α | ∃ A : FinLanModel n, IsLeast (vals Q M A) α}

lemma sset_eq_iUnion {n : ℕ} (Q : Prop → Prop → Prop) (M : LanModel n) :
    sset Q M = ⋃ k, strat Q M k := by
  ext α
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨A, h⟩
    exact ⟨_, A, le_rfl, h⟩
  · rintro ⟨k, A, -, h⟩
    exact ⟨A, h⟩

lemma sset_countable {n : ℕ} (Q : Prop → Prop → Prop) (M : LanModel n) :
    (sset Q M).Countable := by
  rw [sset_eq_iUnion]
  exact Set.countable_iUnion fun k => (strat_finite Q M k).countable

lemma sset_lt {n : ℕ} (Q : Prop → Prop → Prop) (M : LanModel n) :
    ∀ α ∈ sset Q M, α < Omega1 := by
  rintro α ⟨A, ⟨f, -, -, rfl⟩, -⟩
  exact (f A.top).2

lemma emb_vals {n : ℕ} (M : LanModel n) (A : FinLanModel n) :
    embTopValues M A = vals Iff M A := by
  ext γ
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, h3⟩
    exact ⟨f, h1, h2, h3⟩
  · rintro ⟨f, h1, h2, h3⟩
    exact ⟨f, ⟨h1, h2⟩, h3⟩

lemma hom_vals {n : ℕ} (M : LanModel n) (A : FinLanModel n) :
    homTopValues M A = vals (fun p q => p → q) M A := by
  ext γ
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, h3⟩
    exact ⟨f, h1, h2, h3⟩
  · rintro ⟨f, h1, h2, h3⟩
    exact ⟨f, ⟨h1, h2⟩, h3⟩

lemma emb_sset {n : ℕ} (M : LanModel n) : minimalTopSetEmb M = sset Iff M := by
  ext α
  exact exists_congr fun A => by rw [emb_vals]

lemma hom_sset {n : ℕ} (M : LanModel n) :
    minimalTopSetHom M = sset (fun p q => p → q) M := by
  ext α
  exact exists_congr fun A => by rw [hom_vals]

lemma emb_strat {n : ℕ} (M : LanModel n) (k : ℕ) :
    minimalTopStratumEmb M k = strat Iff M k := by
  ext α
  exact exists_congr fun A => and_congr Iff.rfl (by rw [emb_vals])

lemma part1_gen (S : Set Ordinal.{0}) (hc : S.Countable) (hS : ∀ α ∈ S, α < Omega1) :
    S.Countable ∧ ordSetType S < Ordinal.lift.{1, 0} Omega1 ∧
      (∃ β : Ordinal.{0}, β < Omega1 ∧ ∀ α ∈ S, α < β) := by
  refine ⟨hc, ?_, ?_⟩
  · unfold ordSetType Omega1
    rw [Cardinal.lift_ord, Cardinal.lift_aleph, Ordinal.lift_one, Cardinal.lt_ord,
      Ordinal.card_type]
    exact (Cardinal.countable_iff_lt_aleph_one S).1 hc
  · haveI : Countable S := hc.to_subtype
    have hb : BddAbove S := Ordinal.bddAbove_of_small
    have h1 : (⨆ x : S, x.1) < Omega1 := by
      rw [omega1_eq]
      exact Ordinal.iSup_lt_omega_one (fun x => omega1_eq ▸ hS x.1 x.2)
    refine ⟨Order.succ (⨆ x : S, x.1), omega1_lim.succ_lt h1, fun α hα => ?_⟩
    exact Order.lt_succ_iff.2 (le_ciSup (by rwa [Subtype.range_coe]) (⟨α, hα⟩ : S))

lemma lift_le_otype (S : Set Ordinal.{0}) (l : Ordinal.{0}) (g : Ordinal.{0} → Ordinal.{0})
    (hg : ∀ a b, a < b → b < l → g a < g b) (hS : ∀ a < l, g a ∈ S) :
    Ordinal.lift.{1} l ≤ ordSetType S := by
  have e : ((· < ·) : Set.Iio l → Set.Iio l → Prop) ↪r ((· < ·) : S → S → Prop) :=
    RelEmbedding.ofMonotone (fun a => ⟨g a.1, hS a.1 a.2⟩) (fun a b h => hg a.1 b.1 h b.2)
  have h1 := Ordinal.type_le_iff'.2 ⟨e⟩
  have h2 : Ordinal.type ((· < ·) : Set.Iio l → Set.Iio l → Prop) = Ordinal.lift.{1} l := by
    rw [Ordinal.type_Iio_lt, Ordinal.typein_ordinal]
  rw [← h2]
  exact h1

lemma fin_ge {N : ℕ} (g : Fin (N+1) → Omega1Dom) (hg : StrictMono g) (base : Ordinal.{0})
    (h0 : base ≤ (g ⟨0, by omega⟩).1) : ∀ j : Fin (N+1), base + (j.1 : Ordinal) ≤ (g j).1 := by
  intro j
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero => simpa using h0
  | succ m ih =>
    have h1 := ih (by omega)
    have hlt : g ⟨m, by omega⟩ < g ⟨m+1, hj⟩ := hg (Fin.mk_lt_mk.2 (by omega))
    have hlt' : (g ⟨m, by omega⟩).1 < (g ⟨m+1, hj⟩).1 := hlt
    calc base + ((m+1 : ℕ) : Ordinal) = Order.succ (base + (m : Ordinal)) := by
          rw [Nat.cast_succ, ← add_assoc, Ordinal.add_one_eq_succ]
      _ ≤ _ := Order.succ_le_of_lt (lt_of_le_of_lt h1 hlt')

lemma nat_mem {n : ℕ} (M : LanModel n)
    (hM : ∀ (i : Fin n) (a b : Omega1Dom), a.1 < Ordinal.omega0 → b.1 < Ordinal.omega0 →
      (M.rel i a b ↔ a = b)) (m : ℕ) :
    (m : Ordinal.{0}) ∈ minimalTopSetEmb M := by
  refine ⟨canon m (fun _ x y => x = y), ⟨fun j : Fin (m+1) => natD j.1, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro a b hab
    show ((a.1 : ℕ) : Ordinal) < ((b.1 : ℕ) : Ordinal)
    exact_mod_cast hab
  · intro i x y
    rw [hM i _ _ (Ordinal.natCast_lt_omega0 _) (Ordinal.natCast_lt_omega0 _)]
    constructor
    · intro h
      change x = y at h
      rw [h]
    · intro h
      have h' := congrArg Subtype.val h
      simp only [natD, Nat.cast_inj] at h'
      exact Fin.ext h'
  · rw [canon_top]
    simp [natD]
  · rintro γ ⟨f, ⟨hf, -⟩, rfl⟩
    have := fin_ge (N := m) f hf 0 zero_le (Fin.last m)
    rw [canon_top]
    simpa using this

lemma omega1_part3 {n : ℕ} (M : LanModel n)
    (hM : ∀ (i : Fin n) (a b : Omega1Dom), a.1 < Ordinal.omega0 → b.1 < Ordinal.omega0 →
      (M.rel i a b ↔ a = b)) (hn : 0 < n)
    (hab : ∃ a b : Omega1Dom, a.1 < b.1 ∧ M.rel ⟨0, hn⟩ a b) :
    Ordinal.omega0.{1} + 1 ≤ ordSetType (minimalTopSetEmb M) := by
  obtain ⟨a, b, hab, hr⟩ := hab
  let h2 : Fin 2 → Omega1Dom := fun j => if j.1 = 0 then a else b
  let A := canon 1 (fun i x y => M.rel i (h2 x) (h2 y))
  have hmono : StrictMono h2 := by
    intro x y hxy
    have hx : x.1 = 0 := by have := Fin.lt_iff_val_lt_val.1 hxy; have := y.2; omega
    have hy : y.1 ≠ 0 := by have := Fin.lt_iff_val_lt_val.1 hxy; omega
    simp only [h2, hx, hy, if_true, if_false]
    exact hab
  have hne : (embTopValues M A).Nonempty := ⟨_, h2, ⟨hmono, fun i x y => Iff.rfl⟩, rfl⟩
  have hγ : sInf (embTopValues M A) ∈ embTopValues M A := csInf_mem hne
  have hγS : sInf (embTopValues M A) ∈ minimalTopSetEmb M :=
    ⟨A, hγ, fun _ h => csInf_le' h⟩
  have hγω : ω ≤ sInf (embTopValues M A) := by
    obtain ⟨f, ⟨hf, hfr⟩, hfγ⟩ := hγ
    rw [← hfγ, canon_top]
    by_contra hlt
    push_neg at hlt
    have h01 : f ⟨0, by omega⟩ < f (Fin.last 1) := hf (Fin.lt_iff_val_lt_val.2 (by simp))
    have h01' : (f ⟨0, by omega⟩).1 < (f (Fin.last 1)).1 := h01
    have hrel := (hfr ⟨0, hn⟩ ⟨0, by omega⟩ (Fin.last 1)).1 (by simpa [A, canon, h2] using hr)
    rw [hM _ _ _ (lt_trans h01' hlt) hlt] at hrel
    exact absurd hrel (ne_of_lt h01)
  have := lift_le_otype (minimalTopSetEmb M) (ω + 1)
    (fun o => if o < ω then o else sInf (embTopValues M A)) ?_ ?_
  · simpa [Ordinal.lift_add] using this
  · intro x y hxy hy
    have hy' : y ≤ ω := Order.lt_add_one_iff.1 hy
    by_cases hyω : y < ω
    · simp only [hyω, lt_trans hxy hyω, if_true]
      exact hxy
    · have hxω : x < ω := lt_of_lt_of_le hxy hy'
      simp only [hyω, hxω, if_true, if_false]
      exact lt_of_lt_of_le hxω hγω
  · intro x hx
    by_cases hxω : x < ω
    · simp only [hxω, if_true]
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hxω
      exact nat_mem M hM k
    · simp only [hxω, if_false]
      exact hγS

def M0 : LanModel 1 := ⟨fun _ a b => a = b ∨ (ω ≤ a.1 ∧ a.1 ≤ b.1)⟩

lemma hM0 : ∀ (i : Fin 1) (a b : Omega1Dom), a.1 < Ordinal.omega0 → b.1 < Ordinal.omega0 →
    (M0.rel i a b ↔ a = b) := by
  intro i a b ha hb
  simp [M0, not_le.2 ha]

lemma m0_rel (i : Fin 1) (u v : Omega1Dom) :
    M0.rel i u v ↔ (u.1 = v.1 ∨ (ω ≤ u.1 ∧ u.1 ≤ v.1)) := by
  simp [M0, Subtype.ext_iff]

lemma omega_not_mem : Ordinal.omega0.{0} ∉ minimalTopSetEmb M0 := by
  classical
  rintro ⟨A, ⟨f, ⟨hf, hfr⟩, hft⟩, hlow⟩
  have hlt : ∀ x, x ≠ A.top → (f x).1 < ω := fun x hx =>
    hft ▸ hf (lt_of_le_of_ne (le_top A x) hx)
  set s := (Finset.univ.erase A.top).sup (fun x => (f x).1) with hs
  have hsω : s < ω := (Finset.sup_lt_iff Ordinal.omega0_pos).2
    (fun x hx => hlt x (Finset.ne_of_mem_erase hx))
  have hc : s + 1 < ω := by
    rw [Ordinal.add_one_eq_succ]; exact Ordinal.isSuccLimit_omega0.succ_lt hsω
  let c : Omega1Dom := ⟨s + 1, hc.trans omega_lt⟩
  let f' : A.Carrier → Omega1Dom := fun x => if x = A.top then c else f x
  have hfx : ∀ x, x ≠ A.top → (f x).1 < s + 1 := fun x hx =>
    Order.lt_add_one_iff.2 (Finset.le_sup (f := fun x => (f x).1)
      (Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩))
  have hmem : s + 1 ∈ embTopValues M0 A := by
    refine ⟨f', ⟨?_, ?_⟩, ?_⟩
    · intro x y hxy
      have hx : x ≠ A.top := ne_of_lt (lt_of_lt_of_le hxy (le_top A y))
      by_cases hy : y = A.top
      · have e1 : f' x = f x := if_neg hx
        have e2 : f' y = c := if_pos hy
        rw [e1, e2]
        exact hfx x hx
      · have e1 : f' x = f x := if_neg hx
        have e2 : f' y = f y := if_neg hy
        rw [e1, e2]
        exact hf hxy
    · intro i x y
      rw [hfr i x y]
      by_cases hx : x = A.top <;> by_cases hy : y = A.top
      · subst hx; subst hy
        simp [M0]
      · have e1 : f' x = c := if_pos hx
        have e2 : f' y = f y := if_neg hy
        rw [e1, e2, m0_rel, m0_rel]
        subst hx
        have h1 := hlt y hy
        have h2 := hfx y hy
        show _ ↔ (s + 1 = (f y).1 ∨ (ω ≤ s + 1 ∧ s + 1 ≤ (f y).1))
        rw [hft]
        exact iff_of_false (by rintro (h | ⟨h3, h4⟩) <;> order)
          (by rintro (h | ⟨h3, h4⟩) <;> order)
      · have e1 : f' x = f x := if_neg hx
        have e2 : f' y = c := if_pos hy
        rw [e1, e2, m0_rel, m0_rel]
        subst hy
        have h1 := hlt x hx
        have h2 := hfx x hx
        show _ ↔ ((f x).1 = s + 1 ∨ (ω ≤ (f x).1 ∧ (f x).1 ≤ s + 1))
        rw [hft]
        exact iff_of_false (by rintro (h | ⟨h3, h4⟩) <;> order)
          (by rintro (h | ⟨h3, h4⟩) <;> order)
      · have e1 : f' x = f x := if_neg hx
        have e2 : f' y = f y := if_neg hy
        rw [e1, e2]
    · show (if A.top = A.top then c else f A.top).1 = s + 1
      simp [c]
  have := hlow hmem
  exact absurd hc (not_lt.2 this)

lemma omega_add_mem (m : ℕ) :
    Ordinal.omega0.{0} + ((m + 1 : ℕ) : Ordinal.{0}) ∈ minimalTopSetEmb M0 := by
  refine ⟨canon (m+1) (fun _ x y => x ≤ y),
    ⟨fun j : Fin (m+1+1) => ⟨ω + (j.1 : Ordinal), om_add_lt j.1⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro a b hab
    show ω + ((a.1 : ℕ) : Ordinal) < ω + ((b.1 : ℕ) : Ordinal)
    exact (add_lt_add_iff_left _).2 (by exact_mod_cast hab)
  · intro i x y
    rw [m0_rel]
    show x ≤ y ↔ _
    constructor
    · intro h
      right
      exact ⟨le_self_add, (add_le_add_iff_left _).2 (by exact_mod_cast h)⟩
    · rintro (h | ⟨-, h⟩)
      · have h' : ((x.1 : ℕ) : Ordinal) ≤ ((y.1 : ℕ) : Ordinal) :=
          (add_le_add_iff_left ω).1 (le_of_eq h)
        exact_mod_cast h'
      · have h' : ((x.1 : ℕ) : Ordinal) ≤ ((y.1 : ℕ) : Ordinal) :=
          (add_le_add_iff_left ω).1 h
        exact_mod_cast h'
  · rw [canon_top]
    simp
  · rintro γ ⟨f, ⟨hf, hfr⟩, rfl⟩
    rw [canon_top]
    have h0 : ω ≤ (f ⟨0, by omega⟩).1 := by
      have hle : (⟨0, by omega⟩ : Fin (m+1+1)) ≤ Fin.last (m+1) := Fin.le_last _
      have hlt : (⟨0, by omega⟩ : Fin (m+1+1)) < Fin.last (m+1) :=
        Fin.lt_iff_val_lt_val.2 (by simp)
      have := (hfr 0 ⟨0, by omega⟩ (Fin.last (m+1))).1 hle
      rw [m0_rel] at this
      rcases this with h | ⟨h, -⟩
      · exact absurd h (ne_of_lt (hf hlt))
      · exact h
    have := fin_ge (N := m+1) f hf ω h0 (Fin.last (m+1))
    simpa using this

end OMA.P_mo_433156

open OMA.P_mo_433156 Ordinal

theorem OMA.solution : type_of% @OMA.S_mo_433156.main := by
  refine ⟨fun n M => ?_, fun n M => ⟨fun k => by rw [emb_strat]; exact strat_finite Iff M k,
      by rw [emb_sset, sset_eq_iUnion]; exact Set.iUnion_congr fun k => (emb_strat M k).symm⟩,
    fun n M hM => ⟨nat_mem M hM, ?_, fun hn _ _ hab => omega1_part3 M hM hn hab⟩,
    ⟨M0, nat_mem M0 hM0, omega_not_mem, omega_add_mem, ?_, ?_⟩⟩
  · rw [emb_sset, hom_sset]
    obtain ⟨a1, a2, a3⟩ := part1_gen (sset Iff M) (sset_countable Iff M) (sset_lt Iff M)
    obtain ⟨b1, b2, b3⟩ := part1_gen (sset (fun p q => p → q) M)
      (sset_countable (fun p q => p → q) M) (sset_lt (fun p q => p → q) M)
    exact ⟨a1, a2, a3, b1, b2, b3⟩
  · have := lift_le_otype (minimalTopSetEmb M) ω (fun o => o) (fun a b h _ => h)
      (fun a ha => by
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 ha
        exact nat_mem M hM k)
    simpa using this
  · have := lift_le_otype (minimalTopSetEmb M0) (ω + ω)
      (fun o => if o < ω then o else o + 1) ?_ ?_
    · simpa [Ordinal.lift_add] using this
    · intro x y hxy hy
      by_cases hyω : y < ω
      · simp only [hyω, lt_trans hxy hyω, if_true]
        exact hxy
      · by_cases hxω : x < ω
        · simp only [hyω, hxω, if_true, if_false]
          exact lt_of_lt_of_le hxω ((not_lt.1 hyω).trans (Order.le_succ y |>.trans
            (Ordinal.add_one_eq_succ y).symm.le))
        · simp only [hyω, hxω, if_false]
          rw [Ordinal.add_one_eq_succ, Ordinal.add_one_eq_succ]
          exact Order.succ_lt_succ hxy
    · intro x hx
      by_cases hxω : x < ω
      · simp only [hxω, if_true]
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hxω
        exact nat_mem M0 hM0 k
      · simp only [hxω, if_false]
        have hle : ω ≤ x := not_lt.1 hxω
        have hsub : x - ω < ω := by
          have := Ordinal.add_sub_cancel_of_le hle
          rw [← this] at hx
          exact (add_lt_add_iff_left ω).1 hx
        obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 hsub
        have hx' : x = ω + (k : Ordinal) := by
          rw [← hk]; exact (Ordinal.add_sub_cancel_of_le hle).symm
        rw [hx', add_assoc]
        have := omega_add_mem k
        simpa using this
  · rw [emb_sset]
    exact (part1_gen (sset Iff M0) (sset_countable Iff M0) (sset_lt Iff M0)).2.1
