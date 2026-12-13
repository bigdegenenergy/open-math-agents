import OMAStatements.S_mo_126195
import Mathlib.Tactic.Group
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.Lattice.Nat

open OMA.S_mo_126195

namespace OMA.P_mo_126195

variable {G : Type} [Group G]

def comm (p : G × G) : G :=
  p.1 * p.2 * p.1⁻¹ * p.2⁻¹

def conjugatePair (x : G) (p : G × G) : G × G :=
  (x * p.1 * x⁻¹, x * p.2 * x⁻¹)

lemma inv_word (l : List (G × G)) :
    ((l.reverse.map Prod.swap).map comm).prod = (l.map comm).prod⁻¹ := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, ih]
    simp only [comm, Prod.swap]
    group

lemma conj_word (x : G) (l : List (G × G)) :
    ((l.map (conjugatePair x)).map comm).prod = x * (l.map comm).prod * x⁻¹ := by
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, ih, comm, conjugatePair]
    group

lemma one_word : IsProdComm 0 (1 : G) :=
  ⟨[], rfl, rfl⟩

lemma mul_word {m n : ℕ} {g h : G}
    (hg : IsProdComm m g) (hh : IsProdComm n h) :
    IsProdComm (m + n) (g * h) := by
  obtain ⟨l, hl, hlg⟩ := hg
  obtain ⟨r, hr, hrh⟩ := hh
  refine ⟨l ++ r, by simp [hl, hr], ?_⟩
  rw [List.map_append, List.prod_append, hlg, hrh]

lemma inv_prod {n : ℕ} {g : G} (hg : IsProdComm n g) :
    IsProdComm n g⁻¹ := by
  obtain ⟨l, hl, hlg⟩ := hg
  refine ⟨l.reverse.map Prod.swap, by simpa using hl, ?_⟩
  change ((l.reverse.map Prod.swap).map comm).prod = g⁻¹
  rw [inv_word]
  exact congrArg (fun a : G => a⁻¹) hlg

lemma conj_prod {n : ℕ} {g : G} (x : G) (hg : IsProdComm n g) :
    IsProdComm n (x * g * x⁻¹) := by
  obtain ⟨l, hl, hlg⟩ := hg
  refine ⟨l.map (conjugatePair x), by simpa using hl, ?_⟩
  change ((l.map (conjugatePair x)).map comm).prod = x * g * x⁻¹
  rw [conj_word]
  exact congrArg (fun a : G => x * a * x⁻¹) hlg

lemma min_word {g : G} (hg : ∃ k, IsProdComm k g) :
    IsProdComm (commLen g) g :=
  Nat.sInf_mem (s := {k : ℕ | IsProdComm k g}) hg

lemma len_le {k : ℕ} {g : G} (hg : IsProdComm k g) : commLen g ≤ k :=
  Nat.sInf_le (s := {j : ℕ | IsProdComm j g}) hg

lemma len_mul {g h : G} (hg : ∃ k, IsProdComm k g) (hh : ∃ k, IsProdComm k h) :
    commLen (g * h) ≤ commLen g + commLen h :=
  len_le (mul_word (min_word hg) (min_word hh))

lemma power_word {g : G} (hg : ∃ k, IsProdComm k g) (n : ℕ) :
    ∃ k, IsProdComm k (g ^ n) := by
  induction n with
  | zero => exact ⟨0, by rw [pow_zero]; exact one_word⟩
  | succ n ih =>
    rw [pow_succ]
    exact ⟨_, mul_word (min_word ih) (min_word hg)⟩

end OMA.P_mo_126195

open OMA.P_mo_126195

theorem OMA.solution : type_of% @OMA.S_mo_126195.main := by
  intro G _ g h hg hh
  refine ⟨len_mul hg hh, ?_, ?_, ?_⟩
  · have hi := inv_prod (min_word hg)
    refine le_antisymm (len_le hi) ?_
    simpa only [inv_inv] using len_le (inv_prod (min_word ⟨_, hi⟩))
  · intro x
    have hc := conj_prod x (min_word hg)
    refine le_antisymm (len_le hc) ?_
    have hr := conj_prod x⁻¹ (min_word ⟨_, hc⟩)
    have he : x⁻¹ * (x * g * x⁻¹) * (x⁻¹)⁻¹ = g := by group
    rw [he] at hr
    exact len_le hr
  · have hs : Subadditive (fun n : ℕ => (commLen (g ^ n) : ℝ)) := by
      intro m n
      have hmn := len_mul (power_word hg m) (power_word hg n)
      change (commLen (g ^ (m + n)) : ℝ) ≤ (commLen (g ^ m) : ℝ) + (commLen (g ^ n) : ℝ)
      rw [pow_add]
      exact_mod_cast hmn
    have hb : BddBelow (Set.range fun n : ℕ => (commLen (g ^ n) : ℝ) / n) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simpa only [Subadditive.lim] using hs.tendsto_lim hb
