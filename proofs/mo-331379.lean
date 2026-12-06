import OMAStatements.S_mo_331379

open OMA.S_mo_331379
open AlgebraicGeometry PrimeSpectrum TopologicalSpace CategoryTheory Opposite
open scoped BigOperators

namespace OMA.P_mo_331379

universe u
variable {R : Type u} [CommRing R]

def D (I : Ideal R) : Opens (PrimeSpectrum R) :=
  ⟨(zeroLocus (I : Set R))ᶜ, (isClosed_zeroLocus _).isOpen_compl⟩

lemma memD {I : Ideal R} {p : PrimeSpectrum R} :
    p ∈ D I ↔ ∃ x : I, (x : R) ∉ p.asIdeal := by
  change ¬ ((I : Set R) ⊆ (p.asIdeal : Set R)) ↔ _
  classical
  constructor
  · intro h
    obtain ⟨a, ha, hna⟩ := Set.not_subset.mp h
    exact ⟨⟨a, ha⟩, hna⟩
  · rintro ⟨a, ha⟩ h
    exact ha (h a.2)

lemma denD (I : Ideal R) (s : R) :
    s ∈ denominators (D I) ↔ I ≤ principalRadical s := by
  change D I ≤ basicOpen s ↔ _
  rw [← SetLike.coe_subset_coe, basicOpen_eq_zeroLocus_compl]
  change (zeroLocus (I : Set R))ᶜ ⊆ (zeroLocus {s})ᶜ ↔ _
  rw [Set.compl_subset_compl, ← zeroLocus_span {s}, zeroLocus_subset_zeroLocus_iff]
  rfl

lemma existsD (U : Opens (PrimeSpectrum R)) : ∃ I : Ideal R, U = D I := by
  obtain ⟨I, hI⟩ := (isClosed_iff_zeroLocus_ideal _).mp U.2.isClosed_compl
  refine ⟨I, SetLike.coe_injective ?_⟩
  change (U : Set (PrimeSpectrum R)) = (zeroLocus (I : Set R))ᶜ
  rw [← hI, compl_compl]
  rfl

abbrev L (p : PrimeSpectrum R) := LocalizedModule p.asIdeal.primeCompl R

noncomputable def ev {U : Opens (PrimeSpectrum R)} (p : U) : Sections U →+* L p.1 :=
  (Pi.evalRingHom _ p).comp (AlgebraicGeometry.StructureSheaf.sectionsSubalgebra R U).val.toRingHom

lemma ev_map {U : Opens (PrimeSpectrum R)} (p : U) (a : R) :
    ev p (algebraMap R (Sections U) a) = LocalizedModule.mk a 1 := rfl

lemma ev_ext {U : Opens (PrimeSpectrum R)} {a b : Sections U}
    (h : ∀ p : U, ev p a = ev p b) : a = b :=
  Subtype.ext (funext h)

lemma ptunit (p : PrimeSpectrum R) (a : R) (ha : a ∉ p.asIdeal) :
    IsUnit (LocalizedModule.mk a (1 : p.asIdeal.primeCompl) : L p) := by
  let v : p.asIdeal.primeCompl := ⟨a, ha⟩
  refine isUnit_iff_exists_inv.mpr ⟨LocalizedModule.mk 1 v, ?_⟩
  refine (LocalizedModule.mk_mul_mk (a₁ := a) (a₂ := 1) (s₁ := 1) (s₂ := v)).trans ?_
  have e : (LocalizedModule.mk (1 : R) (1 : p.asIdeal.primeCompl) : L p) = 1 :=
    (LocalizedModule.numeratorRingHom (S := p.asIdeal.primeCompl) (A := R)).map_one
  refine (LocalizedModule.mk_eq.mpr ⟨1, ?_⟩).trans e
  simp [v, Submonoid.smul_def]

lemma unitDen {U : Opens (PrimeSpectrum R)} (s : denominators U) :
    IsUnit (algebraMap R (Sections U) (s : R)) := by
  refine isUnit_iff_exists_inv.mpr ⟨StructureSheaf.const (1 : R) (s : R) U s.2, ?_⟩
  exact StructureSheaf.const_mul_rev (s : R) 1 U (by rw [basicOpen_one]; exact le_top) s.2

lemma zero_criterion {U : Opens (PrimeSpectrum R)} (a : R) :
    algebraMap R (Sections U) a = 0 ↔ U ≤ D (annihilatorOf a) := by
  constructor
  · intro h p hp
    have hh := congrArg (ev ⟨p, hp⟩) h
    rw [ev_map, map_zero, ← LocalizedModule.zero_mk (1 : p.asIdeal.primeCompl),
      LocalizedModule.mk_eq] at hh
    obtain ⟨c, hc⟩ := hh
    exact memD.mpr ⟨⟨c, by change (c : R) * a = 0; simpa [Submonoid.smul_def] using hc⟩, c.2⟩
  · intro h
    apply ev_ext
    intro p
    obtain ⟨c, hc⟩ := memD.mp (h p.2)
    rw [ev_map, map_zero, ← LocalizedModule.zero_mk (1 : p.1.asIdeal.primeCompl),
      LocalizedModule.mk_eq]
    exact ⟨⟨c, hc⟩, by have hc' : (c : R) * a = 0 := c.2; simpa [Submonoid.smul_def] using hc'⟩

lemma uniform [IsNoetherianRing R] (U : Opens (PrimeSpectrum R))
    (h : ∀ a : R, algebraMap R (Sections U) a = 0 →
      ∃ s : denominators U, (s : R) * a = 0) :
    ∃ s : denominators U, ∀ a b : R,
      algebraMap R (Sections U) a = algebraMap R (Sections U) b →
        (s : R) * a = (s : R) * b := by
  classical
  let K := RingHom.ker (algebraMap R (Sections U))
  obtain ⟨t, ht⟩ := K.fg_of_isNoetherianRing
  have hh : ∀ a : t, ∃ s : denominators U, (s : R) * (a : R) = 0 :=
    fun a => h a (by exact (show (a : R) ∈ K from ht ▸ Ideal.subset_span a.2))
  choose s hs using hh
  let v : denominators U := ∏ i : t, s i
  have hv : K ≤ annihilatorOf (v : R) := by
    rw [← ht, Ideal.span_le]
    intro a ha
    change a * (v : R) = 0
    have hd := Finset.dvd_prod_of_mem (fun i : t => (s i : R)) (Finset.mem_univ ⟨a, ha⟩)
    have hv' : (v : R) = ∏ i : t, (s i : R) := by simp [v]
    obtain ⟨b, hb⟩ := hv' ▸ hd
    rw [hb, ← mul_assoc, mul_comm a, hs ⟨a, ha⟩, zero_mul]
  refine ⟨v, fun a b hab => ?_⟩
  have hk : a - b ∈ K := by
    change algebraMap R (Sections U) (a-b) = 0
    rw [map_sub, hab, sub_self]
  have hz : (a-b) * (v : R) = 0 := hv hk
  rw [sub_mul, sub_eq_zero, mul_comm a, mul_comm b] at hz
  exact hz

lemma cross {I : Ideal R} (f : I →ₗ[R] R) (a b : I) :
    (b : R) * f a = (a : R) * f b := by
  change (b : R) • f a = (a : R) • f b
  rw [← map_smul, ← map_smul]
  congr 1
  apply Subtype.ext
  exact mul_comm _ _

noncomputable def fromHom {I : Ideal R} (f : I →ₗ[R] R) : Sections (D I) := by
  classical
  let g (p : D I) := (memD.mp p.2).choose
  have hg (p : D I) : (g p : R) ∉ p.1.asIdeal := (memD.mp p.2).choose_spec
  refine ⟨fun p => LocalizedModule.mk (f (g p)) ⟨g p, hg p⟩, ?_⟩
  intro p
  have hp : basicOpen (g p : R) ≤ D I := fun q hq => memD.mpr ⟨g p, hq⟩
  refine ⟨basicOpen (g p : R), hg p, homOfLE hp, f (g p), g p, fun q => ⟨q.2, ?_⟩⟩
  apply LocalizedModule.mk_eq.mpr
  exact ⟨1, by simpa [Submonoid.smul_def] using cross f (g ⟨q.1, hp q.2⟩) (g p)⟩

lemma fromHom_mul {I : Ideal R} (f : I →ₗ[R] R) (a : I) :
    fromHom f * algebraMap R (Sections (D I)) (a : R) =
      algebraMap R (Sections (D I)) (f a) := by
  classical
  apply ev_ext
  intro p
  rw [map_mul, ev_map, ev_map]
  let g : I := (memD.mp p.2).choose
  have hg : (g : R) ∈ p.1.asIdeal.primeCompl := (memD.mp p.2).choose_spec
  let v : p.1.asIdeal.primeCompl := ⟨g, hg⟩
  have hrep : ev p (fromHom f) = LocalizedModule.mk (f g) v := rfl
  rw [hrep]
  refine (LocalizedModule.mk_mul_mk (a₁ := f g) (a₂ := (a : R)) (s₁ := v) (s₂ := 1)).trans ?_
  apply LocalizedModule.mk_eq.mpr
  exact ⟨1, by simpa [v, Submonoid.smul_def, mul_comm] using cross f g a⟩

lemma necessary [IsNoetherianRing R] (h : SectionLocalization R) : IdealCriterion R := by
  constructor
  · intro a
    letI := h (D (annihilatorOf a))
    obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (denominators (D (annihilatorOf a)))
      (Sections (D (annihilatorOf a))) a).mp ((zero_criterion a).mpr le_rfl)
    exact ⟨s, hs, (denD _ _).mp s.2⟩
  · intro I f
    letI := h (D I)
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (denominators (D I)) (fromHom f)
    obtain ⟨v, hv⟩ := uniform (D I) fun a ha =>
      (IsLocalization.map_eq_zero_iff (denominators (D I)) (Sections (D I)) a).mp ha
    refine ⟨v*s, v*r, (denD I _).mp (v*s).2, fun a => ?_⟩
    have e : algebraMap R (Sections (D I)) ((s : R) * f a) =
        algebraMap R (Sections (D I)) (r * (a : R)) := by
      rw [map_mul, map_mul, ← fromHom_mul, ← hrs]
      ring
    calc
      (v : R) * (s : R) * f a = (v : R) * ((s : R) * f a) := by ring
      _ = (v : R) * (r * (a : R)) := hv _ _ e
      _ = _ := by ring

def clearIdeal (U : Opens (PrimeSpectrum R)) (z : Sections U) : Ideal R where
  carrier := {a | ∃ b : R, z * algebraMap R (Sections U) a = algebraMap R (Sections U) b}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x+y, by rw [map_add, mul_add, hx, hy, map_add]⟩
  smul_mem' := by
    rintro c a ⟨x, hx⟩
    refine ⟨c*x, ?_⟩
    change z * algebraMap R (Sections U) (c*a) = _
    rw [map_mul, map_mul, ← hx]
    ring

lemma basicAway (b : R) : IsLocalization (Submonoid.powers b) (Sections (basicOpen b)) := by
  change IsLocalization.Away b ((structureSheafInType R R).obj.obj (op (basicOpen b)))
  infer_instance

lemma localFraction (U : Opens (PrimeSpectrum R)) (z : Sections U) (p : U) :
    ∃ b : R, p.1 ∈ basicOpen b ∧ ∃ hb : basicOpen b ≤ U, ∃ a : R,
      ∀ q : basicOpen b, ev ⟨q.1, hb q.2⟩ z = LocalizedModule.mk a ⟨b, q.2⟩ := by
  obtain ⟨b, hp, hb, a, h⟩ := StructureSheaf.exists_const U z p.1 p.2
  refine ⟨b, hp, hb, a, fun q => ?_⟩
  exact (congrArg (fun w => w.1 q) h).symm

lemma crossPow (U : Opens (PrimeSpectrum R)) (z : Sections U)
    (a b c d : R) (hb : basicOpen b ≤ U) (hd : basicOpen d ≤ U)
    (h₁ : ∀ q : basicOpen b, ev ⟨q.1, hb q.2⟩ z = LocalizedModule.mk a ⟨b, q.2⟩)
    (h₂ : ∀ q : basicOpen d, ev ⟨q.1, hd q.2⟩ z = LocalizedModule.mk c ⟨d, q.2⟩) :
    ∃ n : ℕ, (b*d)^n * (d*a - b*c) = 0 := by
  have he : algebraMap R (Sections (basicOpen (b*d))) (d*a-b*c) = 0 := by
    apply ev_ext
    intro p
    have hp : p.1 ∈ basicOpen b ⊓ basicOpen d := by simpa [basicOpen_mul] using p.2
    have e := (h₁ ⟨p.1, hp.1⟩).symm.trans (h₂ ⟨p.1, hp.2⟩)
    obtain ⟨k, hk⟩ := LocalizedModule.mk_eq.mp e
    rw [ev_map, map_zero, ← LocalizedModule.zero_mk (1 : p.1.asIdeal.primeCompl),
      LocalizedModule.mk_eq]
    refine ⟨k, ?_⟩
    simp only [one_smul, smul_zero, Submonoid.smul_def, smul_eq_mul] at hk ⊢
    rw [mul_sub, hk, sub_self]
  letI := basicAway (b*d)
  obtain ⟨k, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (b*d)) _ _).mp he
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff (k : R) (b*d)).mp k.2
  exact ⟨n, hn ▸ hk⟩

lemma clear_cover [IsNoetherianRing R] (U : Opens (PrimeSpectrum R)) (z : Sections U) :
    U ≤ D (clearIdeal U z) := by
  classical
  choose b hp hb a ha using fun p : U => localFraction U z p
  obtain ⟨t, ht⟩ := (NoetherianSpace.isCompact (U : Set (PrimeSpectrum R))).elim_finite_subcover
    (fun p : U => (basicOpen (b p) : Set (PrimeSpectrum R))) (fun _ => (basicOpen _).2)
    (fun p hp' => Set.mem_iUnion.mpr ⟨⟨p,hp'⟩, hp ⟨p,hp'⟩⟩)
  intro p hp'
  let i : U := ⟨p,hp'⟩
  choose n hn using fun j : U => crossPow U z (a i) (b i) (a j) (b j) (hb i) (hb j) (ha i) (ha j)
  let N := t.sup n
  have hclear : b i ^ (N+1) ∈ clearIdeal U z := by
    refine ⟨b i ^ N * a i, ev_ext fun q => ?_⟩
    obtain ⟨j, hj, hq⟩ := Set.mem_iUnion₂.mp (ht q.2)
    have he : ev q z = LocalizedModule.mk (a j) ⟨b j, hq⟩ := ha j ⟨q.1,hq⟩
    let v : q.1.asIdeal.primeCompl := ⟨b j, hq⟩
    have he' : ev q z = LocalizedModule.mk (a j) v := he
    rw [map_mul, ev_map, ev_map, he']
    refine (LocalizedModule.mk_mul_mk (a₁ := a j) (a₂ := b i ^ (N+1)) (s₁ := v) (s₂ := 1)).trans ?_
    apply LocalizedModule.mk_eq.mpr
    refine ⟨⟨b j ^ N, q.1.asIdeal.primeCompl.pow_mem hq N⟩, ?_⟩
    have hle : n j ≤ N := Finset.le_sup hj
    have hh := hn j
    have hN : (b i * b j)^N * (b j * a i - b i * a j) = 0 := by
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, hh, mul_zero]
    simp only [v, Submonoid.smul_def, smul_eq_mul, Submonoid.coe_mul, Submonoid.coe_one, one_mul, mul_one]
    rw [mul_sub, sub_eq_zero, mul_pow] at hN
    rw [pow_succ]
    linear_combination -hN
  exact memD.mpr ⟨⟨_, hclear⟩, i.1.asIdeal.primeCompl.pow_mem (hp i) _⟩

lemma sufficient [IsNoetherianRing R] (h : IdealCriterion R) : SectionLocalization R := by
  intro U
  have hz (a : R) (ha : algebraMap R (Sections U) a = 0) :
      ∃ s : denominators U, (s : R) * a = 0 := by
    obtain ⟨s, hs, hr⟩ := h.1 a
    exact ⟨⟨s, ((zero_criterion a).mp ha).trans ((denD _ _).mpr hr)⟩, hs⟩
  obtain ⟨v, hv⟩ := uniform U hz
  rw [isLocalization_iff]
  refine ⟨unitDen, ?_, fun {a b} e => ⟨v, hv a b e⟩⟩
  intro z
  let I := clearIdeal U z
  have hc : ∀ x : I, ∃ a : R, z * algebraMap R (Sections U) x.1 = algebraMap R (Sections U) a :=
    fun x => x.2
  choose g hg using hc
  let f : I →ₗ[R] R :=
    { toFun := fun x => (v : R) * g x
      map_add' := fun x y => by
        rw [← mul_add]
        apply hv
        rw [map_add, ← hg, ← hg, ← hg]
        change z * algebraMap R (Sections U) (x.1 + y.1) = _
        rw [map_add, mul_add]
      map_smul' := fun c x => by
        change (v : R) * g (c • x) = c * ((v : R) * g x)
        rw [← mul_left_comm]
        apply hv
        rw [map_mul, ← hg, ← hg]
        change z * algebraMap R (Sections U) (c*x.1) = _
        rw [map_mul]
        ring }
  obtain ⟨s, r, hs, hr⟩ := h.2 I f
  have sd : s ∈ denominators U := (clear_cover U z).trans ((denD I s).mpr hs)
  refine ⟨⟨r, ⟨s, sd⟩ * v⟩, ev_ext fun p => ?_⟩
  obtain ⟨x, hx⟩ := memD.mp (clear_cover U z p.2)
  have e := congrArg (algebraMap R (Sections U)) (hr x)
  change algebraMap R (Sections U) (s * ((v : R) * g x)) = _ at e
  simp only [map_mul, ← hg] at e
  have ee := congrArg (ev p) e
  simp only [map_mul, ev_map] at ee
  apply (ptunit p.1 x hx).mul_left_inj.mp
  simp only [map_mul, ev_map, Submonoid.coe_mul]
  calc
    _ = LocalizedModule.mk s 1 * (LocalizedModule.mk (v : R) 1 * ((ev p) z * LocalizedModule.mk (x : R) 1)) := by ring
    _ = _ := ee

end OMA.P_mo_331379

open OMA.P_mo_331379

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_331379.main := by
  intro R _ _
  refine ⟨⟨necessary, sufficient⟩, ?_⟩
  intro h U
  obtain ⟨I, rfl⟩ := existsD U
  obtain ⟨s, hs⟩ := h I
  have e : D I = basicOpen s := by
    apply SetLike.coe_injective
    rw [basicOpen_eq_zeroLocus_compl]
    change (zeroLocus (I : Set R))ᶜ = (zeroLocus {s})ᶜ
    rw [← zeroLocus_span {s}, zeroLocus_eq_iff.mpr hs]
  rw [e]
  haveI : IsLocalization (Submonoid.powers s) (Sections (basicOpen s)) := basicAway s
  apply IsLocalization.of_le (Submonoid.powers s)
  · intro a ha
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff a s).mp ha
    rw [← hn]
    exact (denominators (basicOpen s)).pow_mem (show s ∈ denominators (basicOpen s) from by change basicOpen s ≤ basicOpen s; exact le_rfl) n
  · intro a ha
    exact unitDen ⟨a, ha⟩
