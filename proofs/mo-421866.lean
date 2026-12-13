import OMAStatements.S_mo_421866
import Mathlib

open OMA.S_mo_421866

namespace OMA.P_mo_421866

theorem tate_ext {p : Nat} {A : Type} [AddCommGroup A] {x y : TateModule p A}
    (h : ∀ n, x.seq n = y.seq n) : x = y := by
  have he : x.seq = y.seq := funext h
  cases x with
  | mk xs xt xc =>
    cases y with
    | mk ys yt yc =>
      change xs = ys at he
      subst ys
      rfl

theorem shift {p : Nat} {A : Type} [AddCommGroup A] (x : TateModule p A)
    (n m : Nat) : (p ^ m) • x.seq (n + m) = x.seq n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_smul]
    change (p ^ m) • (p • x.seq (n + m + 1)) = x.seq n
    rw [x.compat, ih]

theorem fixed_zero {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] {W : Submodule k V} {χ : G → kˣ}
    (hχ : ActsByCharacter W χ) (hn : ∃ g, χ g ≠ 1)
    {x : V} (hx : x ∈ W) (hf : ∀ g : G, g • x = x) : x = 0 := by
  obtain ⟨g, hg⟩ := hn
  have hne : (χ g : k) ≠ 1 := fun h => hg (Units.ext h)
  have hzero : ((χ g : k) - 1) • x = 0 := by
    rw [sub_smul, one_smul, ← hχ g x hx, hf g, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

theorem split_fixed {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [DistribMulAction G V] [SMulCommClass G k V]
    {W₁ W₂ : Submodule k V} {χ₁ χ₂ : G → kˣ}
    (hs : W₁ ⊔ W₂ = ⊤) (hi : W₁ ⊓ W₂ = ⊥)
    (hc₁ : ActsByCharacter W₁ χ₁) (hc₂ : ActsByCharacter W₂ χ₂)
    (hn₁ : ∃ g, χ₁ g ≠ 1) (hn₂ : ∃ g, χ₂ g ≠ 1) :
    GaloisFixed k G V = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  change ∀ g : G, g • x = x at hx
  have hm : x ∈ W₁ ⊔ W₂ := by rw [hs]; exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hm
  have hfixed (g : G) : g • y = y ∧ g • z = z := by
    have hg := hx g
    rw [smul_add] at hg
    have he : g • y - y = z - g • z := by
      rw [sub_eq_sub_iff_add_eq_add]
      simpa only [add_comm (g • z) (g • y), add_comm z y] using hg
    have hb : g • y - y ∈ W₁ ⊓ W₂ := ⟨
      W₁.sub_mem (by rw [hc₁ g y hy]; exact W₁.smul_mem _ hy) hy,
      by rw [he, hc₂ g z hz]; exact W₂.sub_mem hz (W₂.smul_mem _ hz)⟩
    rw [hi, Submodule.mem_bot] at hb
    exact ⟨sub_eq_zero.mp hb, (sub_eq_zero.mp (he.symm.trans hb)).symm⟩
  rw [fixed_zero hc₁ hn₁ hy (fun g => (hfixed g).1),
      fixed_zero hc₂ hn₂ hz (fun g => (hfixed g).2), zero_add]

theorem example_parts :
    ∃ (G : Type) (_ : Group G) (V : Type) (_ : AddCommGroup V) (_ : Module Rat V)
        (_ : DistribMulAction G V) (_ : SMulCommClass G Rat V)
        (W₁ W₂ : Submodule Rat V),
      IsGaloisStable (G := G) W₁ ∧ IsGaloisStable (G := G) W₂ ∧
      W₁ ≠ ⊥ ∧ W₁ ≠ ⊤ ∧ W₂ ≠ ⊥ ∧ W₂ ≠ ⊤ ∧
      W₁ ⊔ W₂ = ⊤ ∧ W₁ ⊓ W₂ = ⊥ ∧ GaloisFixed Rat G V = ⊥ := by
  let W₁ : Submodule Rat (Rat × Rat) := (⊤ : Submodule Rat Rat).prod ⊥
  let W₂ : Submodule Rat (Rat × Rat) := (⊥ : Submodule Rat Rat).prod ⊤
  have hm₁ (x : Rat × Rat) : x ∈ W₁ ↔ x.2 = 0 := by
    simp [W₁, Submodule.mem_prod]
  have hm₂ (x : Rat × Rat) : x ∈ W₂ ↔ x.1 = 0 := by
    simp [W₂, Submodule.mem_prod]
  have hc (W : Submodule Rat (Rat × Rat)) : ActsByCharacter (G := Ratˣ) W id :=
    fun _ _ _ => rfl
  have hn : ∃ g : Ratˣ, id g ≠ 1 := by
    refine ⟨Units.mk0 (-1) (by norm_num), ?_⟩
    intro h
    have he := congrArg (fun u : Ratˣ => (u : Rat)) h
    norm_num at he
  have hs : W₁ ⊔ W₂ = ⊤ := by
    apply top_unique
    intro x _
    exact Submodule.mem_sup.mpr ⟨(x.1, 0), (hm₁ _).mpr rfl,
      (0, x.2), (hm₂ _).mpr rfl, Prod.ext (add_zero _) (zero_add _)⟩
  have hi : W₁ ⊓ W₂ = ⊥ := (Submodule.eq_bot_iff _).mpr fun x hx =>
    Prod.ext ((hm₂ x).mp hx.2) ((hm₁ x).mp hx.1)
  refine ⟨Ratˣ, inferInstance, Rat × Rat, inferInstance, inferInstance, inferInstance,
    inferInstance, W₁, W₂, ?_, ?_, ?_, ?_, ?_, ?_, hs, hi, split_fixed hs hi (hc W₁) (hc W₂) hn hn⟩
  · intro g w hw
    rw [hc W₁ g w hw]
    exact W₁.smul_mem _ hw
  · intro g w hw
    rw [hc W₂ g w hw]
    exact W₂.smul_mem _ hw
  · intro h
    have hm := (hm₁ (1, 0)).mpr rfl
    rw [h, Submodule.mem_bot] at hm
    exact one_ne_zero (congrArg Prod.fst hm)
  · intro h
    have hm : (0, 1) ∈ W₁ := by rw [h]; exact Submodule.mem_top
    exact one_ne_zero ((hm₁ _).mp hm)
  · intro h
    have hm := (hm₂ (0, 1)).mpr rfl
    rw [h, Submodule.mem_bot] at hm
    exact one_ne_zero (congrArg Prod.snd hm)
  · intro h
    have hm : (1, 0) ∈ W₂ := by rw [h]; exact Submodule.mem_top
    exact one_ne_zero ((hm₂ _).mp hm)

end OMA.P_mo_421866

open OMA.P_mo_421866

theorem OMA.solution : type_of% @OMA.S_mo_421866.main := by
  refine ⟨?_, ?_, ?_, ?_, example_parts⟩
  · intro p A _ x h
    apply tate_ext
    intro n
    have hn := congrArg (fun z : TateModule p A => z.seq (n + 1)) h
    change p • x.seq (n + 1) = 0 at hn
    exact (x.compat n).symm.trans hn
  · intro G _ p A _ _ hb
    obtain ⟨m, hm⟩ := hb
    have hz (x : TateModule p A) (hx : ∀ g : G, tateGSmul g x = x) :
        x = tateZero p A := by
      apply tate_ext
      intro n
      have hf (g : G) : g • x.seq (n + m) = x.seq (n + m) :=
        congrArg (fun z : TateModule p A => z.seq (n + m)) (hx g)
      exact (shift x n m).symm.trans (hm _ hf ⟨_, x.torsion (n + m)⟩)
    refine ⟨hz, ?_⟩
    rintro ⟨x, j⟩ hx
    have he : tateNSmul (p ^ j) x = tateZero p A := by
      apply hz
      intro g
      apply tate_ext
      intro n
      change g • ((p ^ j) • x.seq n) = (p ^ j) • x.seq n
      exact (smul_comm g (p ^ j) (x.seq n)).trans (hx g n)
    intro n
    have hn := congrArg (fun z : TateModule p A => z.seq (n + j)) he
    change (p ^ j) • x.seq (n + j) = 0 at hn
    rw [shift] at hn
    change (p ^ 0) • x.seq n = (p ^ j) • (0 : A)
    simp [hn]
  · intro G _ p A _ _
    rintro ⟨x, hne, hx⟩
    refine ⟨(x, 0), ?_, ?_⟩
    · intro g
      rw [hx g]
      intro n
      rfl
    · intro h
      apply hne
      apply tate_ext
      intro n
      have hn := h n
      change (p ^ 0) • x.seq n = (p ^ 0) • (0 : A) at hn
      change x.seq n = 0
      simpa using hn
  · intro k G V _ _ _ _ _ _
    refine ⟨?_, ?_, fun _ _ _ _ => split_fixed⟩
    · intro g w hw
      change ∀ a : G, a • w = w at hw
      change ∀ a : G, a • (g • w) = g • w
      rw [hw g]
      exact hw
    · intro W χ hc hn
      exact (Submodule.eq_bot_iff _).mpr fun x hx => fixed_zero hc hn hx.1 hx.2
