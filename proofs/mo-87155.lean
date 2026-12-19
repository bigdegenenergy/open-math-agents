import OMAStatements.S_mo_87155

open OMA.S_mo_87155

namespace OMA.P_mo_87155

open Polynomial Filter

noncomputable def liftAxis (a : ℚ[X]) : R :=
  ⟨(a, fun _ => a.eval 0), by change ∀ᶠ n in atTop, a.eval 0 = a.eval 0; simp⟩

theorem axis_surj : Function.Surjective axis :=
  fun a => ⟨liftAxis a, rfl⟩

theorem eventually_origin (r : R) : ∀ᶠ n in atTop, r.val.2 n = origin r :=
  r.property

noncomputable def pointEval (n : ℕ) : R →+* ℚ where
  toFun r := r.val.2 n
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

noncomputable def isolated (n : ℕ) : PrimeSpectrum R :=
  ⟨RingHom.ker (pointEval n), RingHom.ker_isPrime _⟩

noncomputable def tailUnit (N : ℕ) : R :=
  ⟨(1, fun n => if N ≤ n then 1 else 0), by
    change ∀ᶠ n in atTop, (if N ≤ n then (1 : ℚ) else 0) = (1 : ℚ[X]).eval 0
    exact eventually_atTop.2 ⟨N, fun n hn => by simp [hn]⟩⟩

theorem tail_not_origin (N : ℕ) : tailUnit N ∉ y.asIdeal := by
  change (1 : ℚ[X]).eval 0 ≠ 0
  simp

theorem axis_ker_le {p : PrimeSpectrum R} (hp : p ≤ y) :
    RingHom.ker axis ≤ p.asIdeal := by
  intro r hr
  have haxis : r.val.1 = 0 := hr
  have hzero : origin r = 0 := by
    change r.val.1.eval 0 = 0
    simp [haxis]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_origin r)
  have hmul : r * tailUnit N = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · change r.val.1 * 1 = 0
      simp [haxis]
    · funext n
      change r.val.2 n * (if N ≤ n then 1 else 0) = 0
      by_cases hn : N ≤ n
      · simp [hn, hN n hn, hzero]
      · simp [hn]
  exact (p.isPrime.mem_or_mem (hmul.symm ▸ p.asIdeal.zero_mem)).resolve_right
    (fun ht => tail_not_origin N (hp ht))

noncomputable def axisPrime : PrimeSpectrum R :=
  ⟨RingHom.ker axis, RingHom.ker_isPrime _⟩

theorem v_mem_origin : v ∈ y.asIdeal := by
  change (X : ℚ[X]).eval 0 = 0
  simp

theorem v_not_axis : v ∉ axisPrime.asIdeal := Polynomial.X_ne_zero

theorem axis_eq_of_lt {p : PrimeSpectrum R} (hp : p < y) : p = axisPrime := by
  let k := RingHom.ker axis
  let q := Ideal.map axis p.asIdeal
  let m := RingHom.ker (evalRingHom (0 : ℚ))
  have hker : k ≤ p.asIdeal := axis_ker_le hp.le
  have hq : q.IsPrime := Ideal.map_isPrime_of_surjective axis_surj hker
  have hqm : q ≤ m := (Ideal.map_le_iff_le_comap).2 hp.le
  have hm : m ≠ ⊤ := (RingHom.ker_isPrime (evalRingHom (0 : ℚ))).ne_top
  have hback : Ideal.comap axis q = p.asIdeal := by
    rw [Ideal.comap_map_of_surjective axis axis_surj p.asIdeal]
    exact sup_eq_left.mpr hker
  have hbot : q = ⊥ := by
    by_contra hn
    have heq : q = m := (hq.isMaximal hn).eq_of_le hm hqm
    have : p = y := PrimeSpectrum.ext (hback.symm.trans (congrArg (Ideal.comap axis) heq))
    exact hp.ne this
  exact PrimeSpectrum.ext (hback.symm.trans (congrArg (Ideal.comap axis) hbot))

theorem closed_eq_origin (p : ClosedPart) (hp : p.val ≤ y) : p.val = y := by
  by_contra hne
  have he := axis_eq_of_lt (lt_of_le_of_ne hp hne)
  exact v_not_axis (he ▸ p.property)

theorem isolated_ne_origin (n : ℕ) : isolated n ≠ y := by
  intro he
  have hmem : tailUnit (n + 1) ∈ (isolated n).asIdeal := by
    change (if n + 1 ≤ n then (1 : ℚ) else 0) = 0
    simp
  exact tail_not_origin (n + 1) (he ▸ hmem)

theorem global_zero (f : Sections ClosedPart (fun p => p.val)) (p : ClosedPart) :
    f.val p = 0 := by
  by_cases hp : p.val = y
  · obtain ⟨r, hr, hloc⟩ := f.property.1 p
    have hr0 : origin r ≠ 0 := by
      intro hz
      apply hr
      change r ∈ p.val.asIdeal
      rw [hp]
      exact hz
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_origin r)
    let q : ClosedPart := ⟨isolated N, by change (0 : ℚ) = 0; rfl⟩
    have hrq : r ∉ q.val.asIdeal := by
      change r.val.2 N ≠ 0
      rwa [hN N le_rfl]
    exact (hloc q hrq).symm.trans (f.property.2 q (isolated_ne_origin N))
  · exact f.property.2 p hp

def localConstant (a : ZMod 2) : Sections LocalPart (fun p => p.val.val) :=
  ⟨fun _ => a, fun p => ⟨1, (Ideal.ne_top_iff_one _).1 p.val.val.isPrime.ne_top, fun _ _ => rfl⟩,
    fun p hp => (hp (closed_eq_origin p.val p.property)).elim⟩

end OMA.P_mo_87155

open OMA.P_mo_87155

theorem OMA.solution : type_of% @OMA.S_mo_87155.main := by
  refine ⟨?_, ?_, closed_eq_origin, ?_, ?_⟩
  · apply RingHom.ker_isMaximal_of_surjective
    intro a
    exact ⟨liftAxis (Polynomial.C a), Polynomial.eval_C⟩
  · refine ⟨axisPrime, ?_, fun p hp => axis_eq_of_lt hp⟩
    refine lt_of_le_of_ne (fun r hr => ?_) (fun he => v_not_axis (he.symm ▸ v_mem_origin))
    change r.val.1.eval 0 = 0
    have hz : r.val.1 = 0 := hr
    simp [hz]
  · exact ⟨fun f g => Subtype.ext (funext fun p => (global_zero f p).trans (global_zero g p).symm)⟩
  · refine ⟨⟨localConstant 0, localConstant 1, ?_⟩⟩
    intro he
    let p : LocalPart := ⟨⟨y, v_mem_origin⟩, le_rfl⟩
    have hh := congrArg (fun f : Sections LocalPart (fun p => p.val.val) => f.val p) he
    change (0 : ZMod 2) = 1 at hh
    exact zero_ne_one hh
