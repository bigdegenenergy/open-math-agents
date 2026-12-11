import OMAStatements.S_mo_316000
import Mathlib

open OMA.S_mo_316000 LinearMap Module

namespace OMA.P_mo_316000

variable {A B C : Type} [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
  [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
  [AddCommGroup C] [Module ℚ C] [FiniteDimensional ℚ C]

noncomputable abbrev r (f : A →ₗ[ℚ] B) := finrank ℚ (LinearMap.range f)

lemma exact_dim (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (h : IsExactAt f g) :
    r f + r g = finrank ℚ B := by
  have t := g.finrank_range_add_finrank_ker
  unfold IsExactAt at h
  rw [← h] at t
  unfold r
  omega

lemma r_s (f : A →ₗ[ℚ] B) (h : Function.Surjective f) : r f = finrank ℚ B := by
  unfold r
  rw [range_eq_top.mpr h, finrank_top]

lemma r_le (f : A →ₗ[ℚ] B) : r f ≤ finrank ℚ A := by
  have := f.finrank_range_add_finrank_ker
  unfold r
  omega

lemma r_zero (f : A →ₗ[ℚ] B) (h : f = 0) : r f = 0 := by
  unfold r
  rw [range_eq_bot.mpr h, finrank_bot]

lemma r_target (f : A →ₗ[ℚ] B) : r f ≤ finrank ℚ B := (LinearMap.range f).finrank_le

lemma g_eq {X L : GradedRatSpace} (G : GysinData X L) (k : ℕ) :
    r (G.pullback (k+1)) + r (G.gysin k) = betti L (k+1) ∧
    r (G.gysin k) + r (G.euler k) = betti X k ∧
    r (G.euler k) + r (G.pullback (k+2)) = betti X (k+2) :=
  ⟨exact_dim _ _ (G.exact_at_link k), exact_dim _ _ (G.exact_at_gysin k),
    exact_dim _ _ (G.exact_at_base k)⟩

lemma mv_eq {U X L Y : GradedRatSpace} (M : MayerVietorisData U X L Y) (k : ℕ) :
    r (M.resY k) + r (mvDiff (M.resU k) (M.resV k)) = betti U k + betti X k ∧
    r (mvDiff (M.resU k) (M.resV k)) + r (M.delta k) = betti L k ∧
    r (M.delta k) + r (M.resY (k+1)) = betti Y (k+1) := by
  refine ⟨?_, exact_dim _ _ (M.exact_at_link k), exact_dim _ _ (M.exact_at_Y k)⟩
  simpa only [betti, Module.finrank_prod] using exact_dim _ _ (M.exact_at_sum k)

lemma diff_s (i : A →ₗ[ℚ] C) (j : B →ₗ[ℚ] C) (h : Function.Surjective i) :
    Function.Surjective (mvDiff i j) := by
  intro c
  obtain ⟨a, rfl⟩ := h c
  exact ⟨(a, 0), by simp [mvDiff]⟩

lemma diff_z (i : A →ₗ[ℚ] C) (j : B →ₗ[ℚ] C) (h : finrank ℚ A = 0) :
    r (mvDiff i j) = r j := by
  have : Subsingleton A := Module.finrank_zero_iff.mp h
  suffices he : LinearMap.range (mvDiff i j) = LinearMap.range j by unfold r; rw [he]
  ext c
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨⟨a,b⟩, rfl⟩
    exact ⟨-b, by simp [mvDiff, Subsingleton.elim a 0]⟩
  · rintro ⟨b,rfl⟩
    exact ⟨(0,-b), by simp [mvDiff]⟩

lemma cone {X L U Y : GradedRatSpace} (m : ℕ) (G : GysinData X L)
    (M : MayerVietorisData U X L Y) (hV : M.resV = G.pullback)
    (lo : ∀ k, k ≤ m → Function.Bijective (M.resU k))
    (hi : ∀ k, m+1 ≤ k → betti U k = 0) :
    (∀ k, k ≤ m → betti Y k = betti X k) ∧
    betti Y (m+1) + r (G.pullback (m+1)) = betti X (m+1) ∧
    (∀ k, m+2 ≤ k → betti Y k = betti X (k-2)) := by
  have low (k : ℕ) (hk : k ≤ m) : r (M.resY k) = betti X k ∧ r (M.delta k) = 0 := by
    have a := mv_eq M k
    have b : r (mvDiff (M.resU k) (M.resV k)) = betti L k := r_s _ (diff_s _ _ (lo k hk).2)
    have c : betti U k = betti L k := (LinearEquiv.ofBijective _ (lo k hk)).finrank_eq
    omega
  have high (k : ℕ) (hk : m+1 ≤ k) :
      r (M.resY k) + r (G.pullback k) = betti X k ∧
      r (M.delta k) + r (G.pullback k) = betti L k := by
    have a := mv_eq M k
    have b := diff_z (M.resU k) (M.resV k) (hi k hk)
    rw [hV] at a b
    have c := hi k hk
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    cases k with
    | zero =>
      have a := (low 0 hk).1
      have b : r (M.resY 0) = betti Y 0 := LinearMap.finrank_range_of_inj M.resY_zero_injective
      omega
    | succ k =>
      have a := (low (k+1) hk).1
      have b := (low k (by omega)).2
      have c := (mv_eq M k).2.2
      omega
  · have a := (low m (by omega)).2
    have b := (high (m+1) (by omega)).1
    have c := (mv_eq M m).2.2
    omega
  · intro k hk
    obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2, by omega⟩
    have a := high (j+1) (by omega)
    have b := high (j+2) (by omega)
    have c : r (M.delta (j+1)) + r (M.resY (j+2)) = betti Y (j+2) := (mv_eq M (j+1)).2.2
    have d := g_eq G j
    simp only [Nat.add_sub_cancel] 
    omega

lemma dual {X Y : GradedRatSpace} (m : ℕ)
    (lo : ∀ k, k ≤ m → betti Y k = betti X k)
    (hi : ∀ k, m+2 ≤ k → betti Y k = betti X (k-2))
    (h : SatisfiesPoincareDuality X (2*m)) : SatisfiesPoincareDuality Y (2*m+2) := by
  constructor
  · intro k hk
    by_cases a : k ≤ m
    · rw [lo k a, hi _ (by omega), h.1 k (by omega)]
      congr 1 <;> omega
    · by_cases b : k = m+1
      · congr 1 <;> omega
      · rw [hi k (by omega), lo _ (by omega), h.1 (k-2) (by omega)]
        congr 1 <;> omega
  · intro k hk
    rw [hi k (by omega), h.2 _ (by omega)]

lemma curve_link (g : ℕ) (X L : GradedRatSpace) (G : GysinData X L)
    (h : IsSmoothCurveCohomology X g) (he : G.euler 0 ≠ 0) :
    Function.Bijective (G.euler 0) ∧ Function.Bijective (G.pullback 1) ∧
    G.pullback 2 = 0 ∧ betti L 0 = 1 ∧ betti L 1 = 2*g ∧ betti L 2 = 2*g ∧
    betti L 3 = 1 ∧ (∀ k, 4 ≤ k → betti L k = 0) := by
  obtain ⟨h0,h1,h2,hz⟩ := h
  have es : Function.Surjective (G.euler 0) := surjective_of_nonzero_of_finrank_eq_one h2 he
  have ei := (injective_iff_surjective_of_finrank_eq_finrank (h0.trans h2.symm)).2 es
  have a0 := g_eq G 0
  change r (G.pullback 1) + r (G.gysin 0) = betti L 1 ∧
    r (G.gysin 0) + r (G.euler 0) = betti X 0 ∧
    r (G.euler 0) + r (G.pullback 2) = betti X 2 at a0
  have er : r (G.euler 0) = 1 := (r_s _ es).trans h2
  have p1 : r (G.pullback 1) = 2*g := (LinearMap.finrank_range_of_inj G.pullback_one_injective).trans h1
  have p2 : G.pullback 2 = 0 := range_eq_bot.mp (Submodule.finrank_eq_zero.mp (show r (G.pullback 2) = 0 by omega))
  have hh0 : betti L 0 = 1 := ((LinearEquiv.ofBijective _ G.pullback_zero_bijective).finrank_eq.symm).trans h0
  have hh1 : betti L 1 = 2*g := by omega
  have hh2 : betti L 2 = 2*g := by
    have a := g_eq G 1
    change r (G.pullback 2) + r (G.gysin 1) = betti L 2 ∧
      r (G.gysin 1) + r (G.euler 1) = betti X 1 ∧
      r (G.euler 1) + r (G.pullback 3) = betti X 3 at a
    have b := r_target (G.euler 1)
    rw [show finrank ℚ (X.space 3) = 0 from hz 3 (by omega)] at b
    have c := r_zero _ p2
    omega
  have hh3 : betti L 3 = 1 := by
    have a := g_eq G 2
    change r (G.pullback 3) + r (G.gysin 2) = betti L 3 ∧
      r (G.gysin 2) + r (G.euler 2) = betti X 2 ∧
      r (G.euler 2) + r (G.pullback 4) = betti X 4 at a
    have b := r_target (G.euler 2)
    have c := r_le (G.pullback 3)
    change r (G.euler 2) ≤ betti X 4 at b
    change r (G.pullback 3) ≤ betti X 3 at c
    rw [hz 4 (by omega)] at b
    rw [hz 3 (by omega)] at c
    omega
  refine ⟨⟨ei,es⟩, ⟨G.pullback_one_injective, ?_⟩, p2, hh0, hh1, hh2, hh3, ?_⟩
  · exact (injective_iff_surjective_of_finrank_eq_finrank (h1.trans hh1.symm)).1 G.pullback_one_injective
  · intro k hk
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    have a := g_eq G j
    have b := r_le (G.pullback (j+1))
    change r (G.pullback (j+1)) ≤ betti X (j+1) at b
    have c := hz j (by omega)
    have d := hz (j+1) (by omega)
    omega


def qi (Q : Submodule ℚ A) (K : Submodule ℚ B) : A →ₗ[ℚ] (A ⧸ Q) × K :=
  (LinearMap.inl ℚ _ _).comp Q.mkQ

def po (Q : Submodule ℚ A) (K : Submodule ℚ B) : (A ⧸ Q) × K →ₗ[ℚ] B :=
  K.subtype.comp (LinearMap.snd ℚ _ _)

lemma splice (Q : Submodule ℚ A) (K : Submodule ℚ B) :
    LinearMap.ker (qi Q K) = Q ∧ LinearMap.range (po Q K) = K ∧ IsExactAt (qi Q K) (po Q K) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [qi, ker_comp_of_ker_eq_bot _ (ker_eq_bot.mpr (inl_injective)), Submodule.ker_mkQ]
  · rw [po, range_comp_of_range_eq_top _ (range_eq_top.mpr (snd_surjective)), Submodule.range_subtype]
  · unfold IsExactAt qi po
    rw [range_comp_of_range_eq_top _ Q.range_mkQ, ker_comp_of_ker_eq_bot _ K.ker_subtype, range_inl]

def curveSpace (g : ℕ) : GradedRatSpace where
  space k := Fin (match k with | 0 => 1 | 1 => 2*g | 2 => 1 | _+3 => 0) → ℚ
  addCommGroup _k := inferInstance
  moduleRat _k := inferInstance
  finiteDim _k := inferInstance

def curveEuler (g : ℕ) : ∀ k, (curveSpace g).space k →ₗ[ℚ] (curveSpace g).space (k+2)
  | 0 => LinearMap.id
  | _+1 => 0

def linkQ {X : GradedRatSpace} (E : ∀ k, X.space k →ₗ[ℚ] X.space (k+2)) :
    ∀ k, Submodule ℚ (X.space k)
  | 0 => ⊥
  | 1 => ⊥
  | k+2 => LinearMap.range (E k)

def linkK {X : GradedRatSpace} (E : ∀ k, X.space k →ₗ[ℚ] X.space (k+2)) :
    ∀ k, Submodule ℚ (X.space (k-1))
  | 0 => ⊥
  | k+1 => LinearMap.ker (E k)

def linkSpace {X : GradedRatSpace} (E : ∀ k, X.space k →ₗ[ℚ] X.space (k+2)) : GradedRatSpace where
  space k := (X.space k ⧸ linkQ E k) × linkK E k
  addCommGroup _k := inferInstance
  moduleRat _k := inferInstance
  finiteDim _k := inferInstance

def makeGysin {X : GradedRatSpace} (E : ∀ k, X.space k →ₗ[ℚ] X.space (k+2)) :
    GysinData X (linkSpace E) where
  pullback k := qi (linkQ E k) (linkK E k)
  gysin k := po (linkQ E (k+1)) (linkK E (k+1))
  euler := E
  pullback_zero_bijective := by
    refine ⟨ker_eq_bot.mp (splice _ _).1, ?_⟩
    rintro ⟨x,y⟩
    obtain ⟨a,ha⟩ := (linkQ E 0).mkQ_surjective x
    have : Subsingleton (linkK E 0) := Submodule.subsingleton_iff_eq_bot.mpr rfl
    exact ⟨a, Prod.ext ha (Subsingleton.elim _ _)⟩
  pullback_one_injective := ker_eq_bot.mp (splice _ _).1
  exact_at_base k := (splice (linkQ E (k+2)) (linkK E (k+2))).1.symm
  exact_at_link k := (splice _ _).2.2
  exact_at_gysin k := (splice _ _).2.1

def localSub (L : GradedRatSpace) (m k : ℕ) : Submodule ℚ (L.space k) :=
  if k ≤ m then ⊤ else ⊥

def localSpace (L : GradedRatSpace) (m : ℕ) : GradedRatSpace where
  space k := localSub L m k
  addCommGroup _k := inferInstance
  moduleRat _k := inferInstance
  finiteDim _k := inferInstance

def localMap (L : GradedRatSpace) (m : ℕ) (k : ℕ) :
    (localSpace L m).space k →ₗ[ℚ] L.space k := (localSub L m k).subtype

lemma local_ok (L : GradedRatSpace) (m : ℕ) :
    IsMiddlePerversityLocalCohomology m (localSpace L m) L (localMap L m) := by
  refine ⟨fun k hk => ⟨(localSub L m k).subtype_injective, ?_⟩, fun k hk => ?_⟩
  · apply range_eq_top.mp
    change LinearMap.range (localSub L m k).subtype = ⊤
    simp [localSub, hk]
  · change finrank ℚ (localSub L m k) = 0
    rw [localSub, if_neg (show ¬ k ≤ m by omega), finrank_bot]

def mvQ {U X L : GradedRatSpace} (i : ∀ k, U.space k →ₗ[ℚ] L.space k)
    (j : ∀ k, X.space k →ₗ[ℚ] L.space k) : ∀ k, Submodule ℚ (L.space (k-1))
  | 0 => ⊤
  | k+1 => LinearMap.range (mvDiff (i k) (j k))

def mvSpace {U X L : GradedRatSpace} (i : ∀ k, U.space k →ₗ[ℚ] L.space k)
    (j : ∀ k, X.space k →ₗ[ℚ] L.space k) : GradedRatSpace where
  space k := (L.space (k-1) ⧸ mvQ i j k) × LinearMap.ker (mvDiff (i k) (j k))
  addCommGroup _k := inferInstance
  moduleRat _k := inferInstance
  finiteDim _k := inferInstance

def makeMV {U X L : GradedRatSpace} (i : ∀ k, U.space k →ₗ[ℚ] L.space k)
    (j : ∀ k, X.space k →ₗ[ℚ] L.space k) : MayerVietorisData U X L (mvSpace i j) where
  resU := i
  resV := j
  resY k := po (mvQ i j k) (LinearMap.ker (mvDiff (i k) (j k)))
  delta k := qi (mvQ i j (k+1)) (LinearMap.ker (mvDiff (i (k+1)) (j (k+1))))
  resY_zero_injective := by
    have : Subsingleton (L.space 0 ⧸ mvQ i j 0) := Submodule.Quotient.subsingleton_iff.mpr rfl
    intro a b h
    exact Prod.ext (Subsingleton.elim _ _) (Subtype.ext h)
  exact_at_sum k := (splice _ _).2.1
  exact_at_link k := (splice (mvQ i j (k+1)) (LinearMap.ker (mvDiff (i (k+1)) (j (k+1))))).1.symm
  exact_at_Y k := (splice _ _).2.2

lemma realization (g : ℕ) : ∃ (HC HL HU HY IHU IHY : GradedRatSpace)
    (G : GysinData HC HL) (M : MayerVietorisData HU HC HL HY)
    (N : MayerVietorisData IHU HC HL IHY),
    IsSmoothCurveCohomology HC g ∧ G.euler 0 ≠ 0 ∧ M.resV = G.pullback ∧
    IsContractibleLocalCohomology HU HL M.resU ∧ N.resV = G.pullback ∧
    IsMiddlePerversityLocalCohomology 1 IHU HL N.resU := by
  let X := curveSpace g
  let G := makeGysin (curveEuler g)
  let L := linkSpace (curveEuler g)
  refine ⟨X,L,localSpace L 0,_,localSpace L 1,_,G,
    makeMV (localMap L 0) G.pullback, makeMV (localMap L 1) G.pullback,
    ?_, ?_, rfl, ⟨(local_ok L 0).1 0 (by omega), (local_ok L 0).2⟩, rfl, local_ok L 1⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · change finrank ℚ (Fin 1 → ℚ) = 1
      exact Module.finrank_fin_fun ℚ
    · change finrank ℚ (Fin (2*g) → ℚ) = 2*g
      exact Module.finrank_fin_fun ℚ
    · change finrank ℚ (Fin 1 → ℚ) = 1
      exact Module.finrank_fin_fun ℚ
    · intro k hk
      obtain ⟨j,rfl⟩ : ∃ j, k = j+3 := ⟨k-3,by omega⟩
      change finrank ℚ (Fin 0 → ℚ) = 0
      exact Module.finrank_fin_fun ℚ
  · intro h
    have hh := DFunLike.congr_fun h (fun _ => (1 : ℚ))
    have hhh := congrFun hh (0 : Fin 1)
    change (1 : ℚ) = 0 at hhh
    norm_num at hhh

end OMA.P_mo_316000

open OMA.P_mo_316000

theorem OMA.solution : type_of% @OMA.S_mo_316000.main := by
  refine ⟨curve_link, ?_, ?_, ?_, ?_, realization⟩
  · intro g X L U Y G M h he hv hu
    have ⟨low,mid,high⟩ := cone 0 G M hv (fun k hk => by obtain rfl := Nat.eq_zero_of_le_zero hk; exact hu.1) hu.2
    have ⟨h0,h1,h2,hz⟩ := h
    have p := LinearMap.finrank_range_of_inj G.pullback_one_injective
    have y0 := (low 0 (by omega)).trans h0
    have y1 : betti Y 1 = 0 := by
      change r (G.pullback 1) = betti X 1 at p
      change betti Y 1 + r (G.pullback 1) = betti X 1 at mid
      omega
    have y2 : betti Y 2 = 1 := (high 2 (by omega)).trans h0
    have y3 : betti Y 3 = 2*g := (high 3 (by omega)).trans h1
    have y4 : betti Y 4 = 1 := (high 4 (by omega)).trans h2
    have yz (k : ℕ) (hk : 5 ≤ k) := (high k (by omega)).trans (hz (k-2) (by omega))
    refine ⟨y0,y1,y2,y3,y4,yz,?_⟩
    constructor
    · intro hd
      have hh := hd.1 1 (by omega)
      change betti Y 1 = betti Y 3 at hh
      omega
    · rintro rfl
      refine ⟨fun k hk => ?_,fun k hk => yz k (by omega)⟩
      interval_cases k <;> simp [y0,y1,y2,y3,y4]
  · intro g X L U Y G M h he hv hu
    have ⟨low,mid,high⟩ := cone 1 G M hv hu.1 hu.2
    have ⟨h0,h1,h2,hz⟩ := h
    have p := r_zero _ (curve_link g X L G ⟨h0,h1,h2,hz⟩ he).2.2.1
    have y0 := (low 0 (by omega)).trans h0
    have y1 := (low 1 (by omega)).trans h1
    have y2 : betti Y 2 = 1 := by
      change betti Y 2 + r (G.pullback 2) = betti X 2 at mid
      omega
    have y3 : betti Y 3 = 2*g := (high 3 (by omega)).trans h1
    have y4 : betti Y 4 = 1 := (high 4 (by omega)).trans h2
    have yz (k : ℕ) (hk : 5 ≤ k) := (high k (by omega)).trans (hz (k-2) (by omega))
    refine ⟨y0,y1,y2,y3,y4,yz,fun k hk => ?_,fun k hk => yz k (by omega)⟩
    interval_cases k <;> simp [y0,y1,y2,y3,y4]
  · intro X L U Y G M hv hu
    have ⟨low,mid,high⟩ := cone 0 G M hv (fun k hk => by obtain rfl := Nat.eq_zero_of_le_zero hk; exact hu.1) hu.2
    refine ⟨low 0 (by omega), ?_, high⟩
    have p : r (G.pullback 1) = betti X 1 := LinearMap.finrank_range_of_inj G.pullback_one_injective
    change betti Y 1 + r (G.pullback 1) = betti X 1 at mid
    omega
  · intro m X L U Y G M hm hv hu
    have ⟨low,mid,high⟩ := cone m G M hv hu.1 hu.2
    refine ⟨low, ?_, high, dual m low high⟩
    obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
    have a := (g_eq G j).2.2
    change betti Y (j+2) + r (G.pullback (j+2)) = betti X (j+2) at mid
    change betti Y (j+2) = r (G.euler j)
    omega
