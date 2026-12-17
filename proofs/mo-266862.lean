import OMAStatements.S_mo_266862

open OMA.S_mo_266862

namespace OMA.P_mo_266862

/-! ### 1. Arithmetic and FGAb helpers -/

lemma nat_mul_pos_iff {a b : Nat} : 0 < a * b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp at h
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp at h
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    exact Nat.mul_pos ha hb

lemma euclid_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgp : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hga : Nat.gcd p a ∣ a := Nat.gcd_dvd_right p a
    have hg1 : Nat.gcd p a = 1 := by
      rcases hp.2 (Nat.gcd p a) hgp with h1 | h2
      · exact h1
      · exact absurd (h2 ▸ hga) ha
    have hmul : Nat.gcd (p * b) (a * b) = b := by
      rw [Nat.gcd_mul_right, hg1, Nat.one_mul]
    rw [← hmul]
    exact Nat.dvd_gcd (Nat.dvd_mul_right p b) h

lemma exists_prime_dvd : ∀ m : Nat, 2 ≤ m → ∃ p : Nat, IsPrime p ∧ p ∣ m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hp : ∀ d : Nat, d ∣ m → d = 1 ∨ d = m
    · exact ⟨m, ⟨hm, hp⟩, Nat.dvd_refl m⟩
    · have hex : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro hnone
        apply hp
        intro d hd
        apply Classical.byContradiction
        intro hne
        apply hnone
        exact ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
      rcases hex with ⟨d, hdm, hd1, hdm_ne⟩
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hpos
        · rcases hdm with ⟨k, hk⟩
          omega
        · exact hpos
      have hd_le : d ≤ m := Nat.le_of_dvd (by omega) hdm
      have hd_lt : d < m := Nat.lt_of_le_of_ne hd_le hdm_ne
      have hd_ge2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdm⟩

lemma prime_gcd_eq_one {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) :
    Nat.gcd p q = 1 := by
  rcases hp.2 (Nat.gcd p q) (Nat.gcd_dvd_left p q) with h1 | h2
  · exact h1
  · have hpq : p ∣ q := h2 ▸ Nat.gcd_dvd_right p q
    rcases hq.2 p hpq with h1 | heq
    · have := hp.1; omega
    · exact absurd heq hne

lemma isZero_zero : FGAb.IsZero FGAb.zero :=
  ⟨rfl, fun _ h => nomatch h⟩

lemma isZero_directSum {A B : FGAb} (hA : FGAb.IsZero A) (hB : FGAb.IsZero B) :
    FGAb.IsZero (FGAb.directSum A B) := by
  refine ⟨by show A.rank + B.rank = 0; have := hA.1; have := hB.1; omega, fun m hm => ?_⟩
  rcases List.mem_append.mp hm with h1 | h2
  · exact hA.2 m h1
  · exact hB.2 m h2

lemma isZero_tensor_left {A B : FGAb} (hA : FGAb.IsZero A) :
    FGAb.IsZero (FGAb.tensor A B) := by
  refine ⟨by show A.rank * B.rank = 0; rw [hA.1, Nat.zero_mul], fun m hm => ?_⟩
  simp only [FGAb.tensor, List.mem_append, List.mem_flatten, List.mem_replicate,
    List.mem_flatMap, List.mem_map] at hm
  rcases hm with (⟨l, ⟨hl1, _⟩, _⟩ | ⟨l, ⟨_, hl2⟩, hml⟩) | ⟨a, ha, b, _, rfl⟩
  · rw [hA.1] at hl1; omega
  · rw [hl2] at hml; exact hA.2 m hml
  · rw [hA.2 a ha, Nat.gcd_one_left]

lemma isZero_tensor_right {A B : FGAb} (hB : FGAb.IsZero B) :
    FGAb.IsZero (FGAb.tensor A B) := by
  refine ⟨by show A.rank * B.rank = 0; rw [hB.1, Nat.mul_zero], fun m hm => ?_⟩
  simp only [FGAb.tensor, List.mem_append, List.mem_flatten, List.mem_replicate,
    List.mem_flatMap, List.mem_map] at hm
  rcases hm with (⟨l, ⟨_, hl2⟩, hml⟩ | ⟨l, ⟨hl1, _⟩, _⟩) | ⟨a, _, b, hb, rfl⟩
  · rw [hl2] at hml; exact hB.2 m hml
  · rw [hB.1] at hl1; omega
  · rw [hB.2 b hb, Nat.gcd_one_right]

lemma isZero_not_inSupport {A : FGAb} (hA : FGAb.IsZero A) (q : SpecZ) :
    ¬ FGAb.inSupport A q := by
  cases q with
  | zero =>
    simp only [FGAb.inSupport]
    have := hA.1
    omega
  | prime p hp =>
    simp only [FGAb.inSupport]
    rintro (hr | ⟨m, hm, hpm⟩)
    · have := hA.1; omega
    · rw [hA.2 m hm] at hpm
      have := Nat.le_of_dvd (by omega) hpm
      have := hp.1
      omega

lemma int_inSupport (q : SpecZ) : FGAb.inSupport FGAb.int q := by
  cases q with
  | zero => simp [FGAb.inSupport, FGAb.int]
  | prime p _ => left; simp [FGAb.int]

lemma inSupport_directSum {A B : FGAb} {q : SpecZ} :
    FGAb.inSupport (FGAb.directSum A B) q ↔ FGAb.inSupport A q ∨ FGAb.inSupport B q := by
  cases q with
  | zero =>
    simp only [FGAb.inSupport, FGAb.directSum]
    omega
  | prime p _ =>
    simp only [FGAb.inSupport, FGAb.directSum, List.mem_append]
    constructor
    · rintro (hr | ⟨m, hmA | hmB, hpm⟩)
      · have h : 0 < A.rank ∨ 0 < B.rank := by omega
        rcases h with hA | hB
        · exact Or.inl (Or.inl hA)
        · exact Or.inr (Or.inl hB)
      · exact Or.inl (Or.inr ⟨m, hmA, hpm⟩)
      · exact Or.inr (Or.inr ⟨m, hmB, hpm⟩)
    · rintro ((hA | ⟨m, hm, hpm⟩) | (hB | ⟨m, hm, hpm⟩))
      · left; omega
      · right; exact ⟨m, Or.inl hm, hpm⟩
      · left; omega
      · right; exact ⟨m, Or.inr hm, hpm⟩

lemma inSupport_tensor {A B : FGAb} {q : SpecZ} :
    FGAb.inSupport (FGAb.tensor A B) q ↔ FGAb.inSupport A q ∧ FGAb.inSupport B q := by
  cases q with
  | zero =>
    simp only [FGAb.inSupport, FGAb.tensor]
    exact nat_mul_pos_iff
  | prime p _ =>
    simp only [FGAb.inSupport, FGAb.tensor, List.mem_append, List.mem_flatten,
      List.mem_replicate, List.mem_flatMap, List.mem_map]
    constructor
    · rintro (hr | ⟨m, (⟨l, ⟨hrA, rfl⟩, hml⟩ | ⟨l, ⟨hrB, rfl⟩, hml⟩) | ⟨a, ha, b, hb, rfl⟩, hpm⟩)
      · rcases nat_mul_pos_iff.mp hr with ⟨hA, hB⟩
        exact ⟨Or.inl hA, Or.inl hB⟩
      · exact ⟨Or.inl (by omega), Or.inr ⟨m, hml, hpm⟩⟩
      · exact ⟨Or.inr ⟨m, hml, hpm⟩, Or.inl (by omega)⟩
      · exact ⟨Or.inr ⟨a, ha, Nat.dvd_trans hpm (Nat.gcd_dvd_left a b)⟩,
               Or.inr ⟨b, hb, Nat.dvd_trans hpm (Nat.gcd_dvd_right a b)⟩⟩
    · rintro ⟨hA | ⟨a, ha, hpa⟩, hB | ⟨b, hb, hpb⟩⟩
      · left; exact Nat.mul_pos hA hB
      · right; exact ⟨b, Or.inl (Or.inl ⟨B.tors, ⟨by omega, rfl⟩, hb⟩), hpb⟩
      · right; exact ⟨a, Or.inl (Or.inr ⟨A.tors, ⟨by omega, rfl⟩, ha⟩), hpa⟩
      · right; exact ⟨Nat.gcd a b, Or.inr ⟨a, ha, b, hb, rfl⟩, Nat.dvd_gcd hpa hpb⟩

/-! ### 2. AbGrp, AbHom, nsmul, and torsProd -/

def AbHom.id (A : AbGrp) : AbHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl

def AbHom.zeroMap (A B : AbGrp) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm

def AbHom.ofEq {A B : FGAb} (h : A = B) : AbHom A.toAbGrp B.toAbGrp :=
  h ▸ AbHom.id A.toAbGrp

lemma ofEq_bijective {A B : FGAb} (h : A = B) :
    (∀ y : B.toAbGrp.Carrier, ∃ x : A.toAbGrp.Carrier, (AbHom.ofEq h).toFun x = y) ∧
    (∀ x : A.toAbGrp.Carrier, (AbHom.ofEq h).toFun x = B.toAbGrp.zero → x = A.toAbGrp.zero) := by
  subst h
  exact ⟨fun y => ⟨y, rfl⟩, fun x hx => hx⟩

lemma abRetract_refl (A : AbGrp) : AbGrp.IsRetract A A :=
  ⟨AbHom.id A, AbHom.id A, fun _ => rfl⟩

lemma abGrp_add_zero (A : AbGrp) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

def nsmul (A : AbGrp) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | k + 1, x => A.add (nsmul A k x) x

lemma nsmul_zero (A : AbGrp) : ∀ k : Nat, nsmul A k A.zero = A.zero
  | 0 => rfl
  | k + 1 => by simp only [nsmul, nsmul_zero A k, A.zero_add]

lemma nsmul_add (A : AbGrp) (m : Nat) (x : A.Carrier) :
    ∀ k : Nat, nsmul A (m + k) x = A.add (nsmul A m x) (nsmul A k x)
  | 0 => by simp only [Nat.add_zero, nsmul, abGrp_add_zero]
  | k + 1 => by
    rw [← Nat.add_assoc, nsmul, nsmul_add A m x k, A.add_assoc, ← nsmul]

lemma nsmul_mul (A : AbGrp) (k : Nat) (x : A.Carrier) :
    ∀ m : Nat, nsmul A (m * k) x = nsmul A m (nsmul A k x)
  | 0 => by simp only [Nat.zero_mul, nsmul]
  | m + 1 => by
    rw [Nat.succ_mul, nsmul_add, nsmul_mul A k x m, nsmul]

lemma map_nsmul {A B : AbGrp} (f : AbHom A B) (x : A.Carrier) :
    ∀ k : Nat, f.toFun (nsmul A k x) = nsmul B k (f.toFun x)
  | 0 => f.map_zero
  | k + 1 => by simp only [nsmul, f.map_add, map_nsmul f x k]

lemma nsmul_cyclicMod (m : Nat) (hm : 0 < m) (x : Fin m) :
    ∀ k : Nat, (nsmul (cyclicMod m hm) k x).val = (k * x.val) % m
  | 0 => by simp [nsmul, cyclicMod]
  | k + 1 => by
    show ((nsmul (cyclicMod m hm) k x).val + x.val) % m = ((k + 1) * x.val) % m
    rw [nsmul_cyclicMod m hm x k, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.succ_mul]

lemma nsmul_fgab_fst (A : FGAb) (x : A.toAbGrp.Carrier) :
    ∀ k : Nat, ∀ j : Fin A.rank, (nsmul A.toAbGrp k x).1 j = (k : Int) * x.1 j
  | 0, j => by simp [nsmul, FGAb.toAbGrp]
  | k + 1, j => by
    show (nsmul A.toAbGrp k x).1 j + x.1 j = ((k + 1 : Nat) : Int) * x.1 j
    rw [nsmul_fgab_fst A x k j]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk, Int.add_mul, Int.one_mul]

lemma nsmul_fgab_snd (A : FGAb) (x : A.toAbGrp.Carrier) :
    ∀ k : Nat, ∀ i : Fin A.tors.length,
      (nsmul A.toAbGrp k x).2 i =
        nsmul (cyclicMod (A.tors[i]) (A.tors_pos _ (List.getElem_mem i.isLt))) k (x.2 i)
  | 0, _ => rfl
  | k + 1, i => by
    show (cyclicMod _ _).add ((nsmul A.toAbGrp k x).2 i) (x.2 i) = _
    rw [nsmul_fgab_snd A x k i]
    rfl

def torsProd : List Nat → Nat
  | [] => 1
  | m :: ms => m * torsProd ms

lemma torsProd_pos : ∀ l : List Nat, (∀ m ∈ l, 0 < m) → 0 < torsProd l
  | [], _ => Nat.zero_lt_one
  | m :: ms, h => by
    have hm : 0 < m := h m List.mem_cons_self
    have hms : 0 < torsProd ms := torsProd_pos ms (fun x hx => h x (List.mem_cons_of_mem m hx))
    exact Nat.mul_pos hm hms

lemma mem_dvd_torsProd : ∀ (l : List Nat) (m : Nat), m ∈ l → m ∣ torsProd l
  | [], _, h => nomatch h
  | x :: xs, m, h => by
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Nat.dvd_mul_right m (torsProd xs)
    · exact Nat.dvd_trans (mem_dvd_torsProd xs m hxs) (Nat.dvd_mul_left (torsProd xs) x)

lemma not_prime_dvd_torsProd {p : Nat} (hp : IsPrime p) :
    ∀ l : List Nat, (∀ m ∈ l, ¬ p ∣ m) → ¬ p ∣ torsProd l
  | [], _ => by
    intro h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    have := hp.1
    omega
  | x :: xs, h => by
    intro hdvd
    rcases euclid_dvd_mul hp hdvd with h1 | h2
    · exact h x List.mem_cons_self h1
    · exact not_prime_dvd_torsProd hp xs (fun m hm => h m (List.mem_cons_of_mem x hm)) h2

lemma nsmul_torsProd_eq_zero (A : FGAb) (hr : A.rank = 0) (x : A.toAbGrp.Carrier) :
    nsmul A.toAbGrp (torsProd A.tors) x = A.toAbGrp.zero := by
  apply Prod.ext
  · funext j
    exact Fin.elim0 (hr ▸ j)
  · funext i
    apply Fin.ext
    rw [nsmul_fgab_snd, nsmul_cyclicMod]
    have hdvd : A.tors[i] ∣ torsProd A.tors :=
      mem_dvd_torsProd A.tors (A.tors[i]) (List.getElem_mem i.isLt)
    rcases hdvd with ⟨q, hq⟩
    rw [hq, Nat.mul_assoc, Nat.mul_mod_right]
    rfl

lemma rank_zero_of_annihilate {A : FGAb} {M : Nat} (hM : 0 < M)
    (hann : ∀ x : A.toAbGrp.Carrier, nsmul A.toAbGrp M x = A.toAbGrp.zero) :
    A.rank = 0 := by
  rcases Nat.eq_zero_or_pos A.rank with hr | hr
  · exact hr
  · let x : A.toAbGrp.Carrier := (fun _ => 1, A.toAbGrp.zero.2)
    have h0 := congrArg (fun p => p.1 ⟨0, hr⟩) (hann x)
    rw [nsmul_fgab_fst] at h0
    have hz : A.toAbGrp.zero.1 ⟨0, hr⟩ = 0 := rfl
    rw [hz] at h0
    have hx : x.1 ⟨0, hr⟩ = 1 := rfl
    rw [hx, Int.mul_one] at h0
    omega

lemma mem_tors_dvd_of_annihilate {A : FGAb} {M : Nat}
    (hann : ∀ x : A.toAbGrp.Carrier, nsmul A.toAbGrp M x = A.toAbGrp.zero)
    {m : Nat} (hm : m ∈ A.tors) : m ∣ M := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact absurd (A.tors_pos 0 hm) (Nat.lt_irrefl 0)
  · by_cases hm1 : m = 1
    · rw [hm1]; exact Nat.one_dvd M
    · have hm2 : 2 ≤ m := by omega
      rcases List.mem_iff_getElem.mp hm with ⟨idx, hidx, hidxeq⟩
      let i0 : Fin A.tors.length := ⟨idx, hidx⟩
      let x : A.toAbGrp.Carrier :=
        (A.toAbGrp.zero.1, fun i =>
          if h : i = i0 then ⟨1, by rw [h]; change 1 < A.tors[idx]; rw [hidxeq]; omega⟩
          else A.toAbGrp.zero.2 i)
      have h0 := congrArg (fun p => (p.2 i0).val) (hann x)
      rw [nsmul_fgab_snd, nsmul_cyclicMod] at h0
      have hx : (x.2 i0).val = 1 := by simp [x]
      have hz : (A.toAbGrp.zero.2 i0).val = 0 := rfl
      rw [hx, hz, Nat.mul_one] at h0
      have hdvd : A.tors[i0] ∣ M := Nat.dvd_of_mod_eq_zero h0
      change A.tors[idx] ∣ M at hdvd
      rwa [hidxeq] at hdvd

lemma not_inSupport_of_annihilate {A : FGAb} {M : Nat} (hM : 0 < M)
    (hann : ∀ x : A.toAbGrp.Carrier, nsmul A.toAbGrp M x = A.toAbGrp.zero)
    {q : SpecZ} (hq : match q with | SpecZ.zero => True | SpecZ.prime p _ => ¬ p ∣ M) :
    ¬ FGAb.inSupport A q := by
  have hr : A.rank = 0 := rank_zero_of_annihilate hM hann
  cases q with
  | zero =>
    simp only [FGAb.inSupport]
    omega
  | prime p _ =>
    simp only [FGAb.inSupport]
    rintro (hpos | ⟨m, hm, hpm⟩)
    · omega
    · exact hq (Nat.dvd_trans hpm (mem_tors_dvd_of_annihilate hann hm))

lemma isZero_iff_all_zero (A : FGAb) :
    FGAb.IsZero A ↔ ∀ x : A.toAbGrp.Carrier, x = A.toAbGrp.zero := by
  constructor
  · intro hA x
    apply Prod.ext
    · funext j; exact Fin.elim0 (hA.1 ▸ j)
    · funext i
      apply Fin.ext
      have hm1 : A.tors[i] = 1 := hA.2 _ (List.getElem_mem i.isLt)
      have h1 := (x.2 i).isLt
      have h2 : (A.toAbGrp.zero.2 i).val = 0 := rfl
      omega
  · intro hall
    have hann : ∀ x : A.toAbGrp.Carrier, nsmul A.toAbGrp 1 x = A.toAbGrp.zero := by
      intro x
      simp only [nsmul, A.toAbGrp.zero_add]
      exact hall x
    refine ⟨rank_zero_of_annihilate Nat.zero_lt_one hann, fun m hm => ?_⟩
    have hd := mem_tors_dvd_of_annihilate hann hm
    have hp := A.tors_pos m hm
    have := Nat.le_of_dvd Nat.zero_lt_one hd
    omega

lemma isRetract_isZero {A B : FGAb} (hr : AbGrp.IsRetract A.toAbGrp B.toAbGrp)
    (hB : FGAb.IsZero B) : FGAb.IsZero A := by
  rw [isZero_iff_all_zero]
  rw [isZero_iff_all_zero] at hB
  rcases hr with ⟨i, r, hri⟩
  intro a
  have hb : i.toFun a = B.toAbGrp.zero := hB (i.toFun a)
  rw [← hri a, hb, r.map_zero]

lemma isRetract_of_isZero {A B : FGAb} (hA : FGAb.IsZero A) (hB : FGAb.IsZero B) :
    AbGrp.IsRetract A.toAbGrp B.toAbGrp := by
  refine ⟨AbHom.zeroMap A.toAbGrp B.toAbGrp, AbHom.zeroMap B.toAbGrp A.toAbGrp, fun a => ?_⟩
  exact ((isZero_iff_all_zero A).mp hA a).symm

lemma isRetract_inSupport {A B : FGAb} {q : SpecZ}
    (hr : AbGrp.IsRetract A.toAbGrp B.toAbGrp) (hA : FGAb.inSupport A q) :
    FGAb.inSupport B q := by
  apply Classical.byContradiction
  intro hB
  rcases hr with ⟨i, r, hri⟩
  have hrB : B.rank = 0 := by
    cases q with
    | zero => simp only [FGAb.inSupport] at hB; omega
    | prime _ _ =>
      apply Classical.byContradiction
      intro hne
      apply hB; left; omega
  let M := torsProd B.tors
  have hM : 0 < M := torsProd_pos B.tors B.tors_pos
  have hannA : ∀ a : A.toAbGrp.Carrier, nsmul A.toAbGrp M a = A.toAbGrp.zero := by
    intro a
    have hb : nsmul B.toAbGrp M (i.toFun a) = B.toAbGrp.zero :=
      nsmul_torsProd_eq_zero B hrB (i.toFun a)
    calc
      nsmul A.toAbGrp M a = r.toFun (i.toFun (nsmul A.toAbGrp M a)) := (hri _).symm
      _ = r.toFun (nsmul B.toAbGrp M (i.toFun a)) := by rw [map_nsmul]
      _ = r.toFun B.toAbGrp.zero := by rw [hb]
      _ = A.toAbGrp.zero := r.map_zero
  apply not_inSupport_of_annihilate hM hannA (q := q) _ hA
  cases q with
  | zero => trivial
  | prime p hp =>
    apply not_prime_dvd_torsProd hp B.tors
    intro m hm hpm
    exact hB (Or.inr ⟨m, hm, hpm⟩)

lemma surj_inSupport {B C : FGAb} {q : SpecZ}
    (hg : ∃ g : AbHom B.toAbGrp C.toAbGrp, ∀ c, ∃ b, g.toFun b = c)
    (hC : FGAb.inSupport C q) : FGAb.inSupport B q := by
  apply Classical.byContradiction
  intro hB
  rcases hg with ⟨g, hgsurj⟩
  have hrB : B.rank = 0 := by
    cases q with
    | zero => simp only [FGAb.inSupport] at hB; omega
    | prime _ _ =>
      apply Classical.byContradiction
      intro hne
      apply hB; left; omega
  let M := torsProd B.tors
  have hM : 0 < M := torsProd_pos B.tors B.tors_pos
  have hannC : ∀ c : C.toAbGrp.Carrier, nsmul C.toAbGrp M c = C.toAbGrp.zero := by
    intro c
    rcases hgsurj c with ⟨b, rfl⟩
    rw [← map_nsmul, nsmul_torsProd_eq_zero B hrB b, g.map_zero]
  apply not_inSupport_of_annihilate hM hannC (q := q) _ hC
  cases q with
  | zero => trivial
  | prime p hp =>
    apply not_prime_dvd_torsProd hp B.tors
    intro m hm hpm
    exact hB (Or.inr ⟨m, hm, hpm⟩)

lemma exact_inSupport {A B C : FGAb} {q : SpecZ}
    (hex : ∃ (f : AbHom A.toAbGrp B.toAbGrp) (g : AbHom B.toAbGrp C.toAbGrp),
      ∀ b, g.toFun b = C.toAbGrp.zero ↔ ∃ a, f.toFun a = b)
    (hB : FGAb.inSupport B q) : FGAb.inSupport A q ∨ FGAb.inSupport C q := by
  apply Classical.byContradiction
  intro hAC
  have hA : ¬ FGAb.inSupport A q := fun h => hAC (Or.inl h)
  have hC : ¬ FGAb.inSupport C q := fun h => hAC (Or.inr h)
  rcases hex with ⟨f, g, hfg⟩
  have hrA : A.rank = 0 := by
    cases q with
    | zero => simp only [FGAb.inSupport] at hA; omega
    | prime _ _ =>
      apply Classical.byContradiction
      intro hne
      apply hA; left; omega
  have hrC : C.rank = 0 := by
    cases q with
    | zero => simp only [FGAb.inSupport] at hC; omega
    | prime _ _ =>
      apply Classical.byContradiction
      intro hne
      apply hC; left; omega
  let MA := torsProd A.tors
  let MC := torsProd C.tors
  have hMA : 0 < MA := torsProd_pos A.tors A.tors_pos
  have hMC : 0 < MC := torsProd_pos C.tors C.tors_pos
  have hM : 0 < MA * MC := Nat.mul_pos hMA hMC
  have hannB : ∀ b : B.toAbGrp.Carrier, nsmul B.toAbGrp (MA * MC) b = B.toAbGrp.zero := by
    intro b
    have hgc : g.toFun (nsmul B.toAbGrp MC b) = C.toAbGrp.zero := by
      rw [map_nsmul, nsmul_torsProd_eq_zero C hrC (g.toFun b)]
    rcases (hfg (nsmul B.toAbGrp MC b)).mp hgc with ⟨a, ha⟩
    rw [nsmul_mul, ← ha, ← map_nsmul, nsmul_torsProd_eq_zero A hrA a, f.map_zero]
  apply not_inSupport_of_annihilate hM hannB (q := q) _ hB
  cases q with
  | zero => trivial
  | prime p hp =>
    intro hpm
    rcases euclid_dvd_mul hp hpm with hpA | hpC
    · exact not_prime_dvd_torsProd hp A.tors (fun m hm h => hA (Or.inr ⟨m, hm, h⟩)) hpA
    · exact not_prime_dvd_torsProd hp C.tors (fun m hm h => hC (Or.inr ⟨m, hm, h⟩)) hpC

/-! ### 3. Cyclic FGAb and exact sequence constructions -/

def cyclicFG (m : Nat) (hm : 0 < m) : FGAb where
  rank := 0
  tors := [m]
  tors_pos := fun x hx => by
    rw [List.mem_singleton.mp hx]
    exact hm

lemma int_retract_of_rank_pos {A : FGAb} (hr : 0 < A.rank) :
    AbGrp.IsRetract FGAb.int.toAbGrp A.toAbGrp := by
  let i : AbHom FGAb.int.toAbGrp A.toAbGrp :=
    { toFun := fun x => (fun _ => x.1 ⟨0, Nat.zero_lt_one⟩, A.toAbGrp.zero.2)
      map_zero := rfl
      map_add := fun x y => by
        apply Prod.ext
        · rfl
        · funext idx
          apply Fin.ext
          simp [FGAb.toAbGrp, cyclicMod] }
  let r : AbHom A.toAbGrp FGAb.int.toAbGrp :=
    { toFun := fun y => (fun _ => y.1 ⟨0, hr⟩, FGAb.int.toAbGrp.zero.2)
      map_zero := rfl
      map_add := fun x y => by
        apply Prod.ext
        · rfl
        · funext idx
          exact Fin.elim0 idx }
  refine ⟨i, r, fun a => ?_⟩
  apply Prod.ext
  · funext j
    have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := j.isLt; simp [FGAb.int] at this; omega)
    rw [hj]
  · funext idx
    exact Fin.elim0 idx

lemma cyclicFG_retract_of_mem {A : FGAb} {m : Nat} (hm : 0 < m) (hmem : m ∈ A.tors) :
    AbGrp.IsRetract (cyclicFG m hm).toAbGrp A.toAbGrp := by
  rcases List.mem_iff_getElem.mp hmem with ⟨idx, hidx, hidxeq⟩
  let i0 : Fin A.tors.length := ⟨idx, hidx⟩
  let c0 : Fin (cyclicFG m hm).tors.length := ⟨0, Nat.zero_lt_one⟩
  have hcm : (cyclicFG m hm).tors[c0] = m := rfl
  have him : A.tors[i0] = m := hidxeq
  let i : AbHom (cyclicFG m hm).toAbGrp A.toAbGrp :=
    { toFun := fun x =>
        (A.toAbGrp.zero.1, fun j =>
          if h : j = i0 then ⟨(x.2 c0).val, by subst h; rw [him]; exact (x.2 c0).isLt⟩
          else A.toAbGrp.zero.2 j)
      map_zero := by
        apply Prod.ext
        · rfl
        · funext j
          apply Fin.ext
          by_cases h : j = i0 <;> simp [h, FGAb.toAbGrp]
      map_add := fun x y => by
        apply Prod.ext
        · rfl
        · funext j
          apply Fin.ext
          by_cases h : j = i0
          · subst h
            simp [FGAb.toAbGrp, cyclicMod, cyclicFG, i0, c0, hidxeq]
          · simp only [dif_neg h, FGAb.toAbGrp, cyclicMod]
            rw [Nat.zero_add, Nat.zero_mod] }
  let r : AbHom A.toAbGrp (cyclicFG m hm).toAbGrp :=
    { toFun := fun y =>
        ((cyclicFG m hm).toAbGrp.zero.1, fun k =>
          ⟨(y.2 i0).val, by
            have hk0 : k = c0 := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
            subst hk0
            rw [hcm, ← him]
            exact (y.2 i0).isLt⟩)
      map_zero := rfl
      map_add := fun x y => by
        apply Prod.ext
        · rfl
        · funext k
          have hk0 : k = c0 := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
          subst hk0
          apply Fin.ext
          simp only [FGAb.toAbGrp, cyclicMod]
          rw [hcm, ← him] }
  refine ⟨i, r, fun a => ?_⟩
  apply Prod.ext
  · funext j
    exact Fin.elim0 j
  · funext k
    have hk : k = c0 := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
    rw [hk]
    apply Fin.ext
    simp [i, r]

lemma tors_cons_exact {m : Nat} (hm : 0 < m) {ms : List Nat} (hms : ∀ x ∈ ms, 0 < x) :
    let tail : FGAb := ⟨0, ms, hms⟩
    let full : FGAb := ⟨0, m :: ms, fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hxms
      · exact hm
      · exact hms x hxms⟩
    AbGrp.IsExactSeq tail.toAbGrp full.toAbGrp (cyclicFG m hm).toAbGrp := by
  intro tail full
  let f : AbHom tail.toAbGrp full.toAbGrp :=
    { toFun := fun x =>
        (full.toAbGrp.zero.1, fun j =>
          match j with
          | ⟨0, _⟩ => ⟨0, hm⟩
          | ⟨k + 1, hk⟩ =>
            ⟨(x.2 ⟨k, by simp [full] at hk; exact hk⟩).val,
              (x.2 ⟨k, by simp [full] at hk; exact hk⟩).isLt⟩)
      map_zero := by
        apply Prod.ext
        · rfl
        · funext j
          rcases j with ⟨_ | k, hk⟩
          · apply Fin.ext; rfl
          · apply Fin.ext; rfl
      map_add := fun x y => by
        apply Prod.ext
        · rfl
        · funext j
          rcases j with ⟨_ | k, hk⟩
          · apply Fin.ext
            show 0 = (0 + 0) % m
            simp
          · apply Fin.ext; rfl }
  let g : AbHom full.toAbGrp (cyclicFG m hm).toAbGrp :=
    { toFun := fun y =>
        ((cyclicFG m hm).toAbGrp.zero.1, fun k =>
          ⟨(y.2 ⟨0, by simp [full]⟩).val, by
            have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
            subst hk0
            exact (y.2 ⟨0, by simp [full]⟩).isLt⟩)
      map_zero := rfl
      map_add := fun x y => by
        apply Prod.ext
        · rfl
        · funext k
          have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
          subst hk0
          apply Fin.ext
          rfl }
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro x₁ x₂ heq
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · funext k
      apply Fin.ext
      have hval := congrArg (fun p => (p.2 ⟨k.val + 1, by simp [full]; exact k.isLt⟩).val) heq
      simpa [f] using hval
  · intro c
    refine ⟨(full.toAbGrp.zero.1, fun j =>
      match j with
      | ⟨0, _⟩ => ⟨(c.2 ⟨0, Nat.zero_lt_one⟩).val, (c.2 ⟨0, Nat.zero_lt_one⟩).isLt⟩
      | ⟨k + 1, hk⟩ => full.toAbGrp.zero.2 ⟨k + 1, hk⟩), ?_⟩
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · funext k
      have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
      rw [hk0]
  · intro b
    constructor
    · intro hb
      have hb0 : (b.2 ⟨0, by simp [full]⟩).val = 0 := by
        have := congrArg (fun p => (p.2 ⟨0, Nat.zero_lt_one⟩).val) hb
        simpa [g, FGAb.toAbGrp] using this
      refine ⟨(tail.toAbGrp.zero.1, fun k =>
        ⟨(b.2 ⟨k.val + 1, by simp [full]; exact k.isLt⟩).val,
          (b.2 ⟨k.val + 1, by simp [full]; exact k.isLt⟩).isLt⟩), ?_⟩
      apply Prod.ext
      · funext j; exact Fin.elim0 j
      · funext j
        rcases j with ⟨_ | k, hk⟩
        · apply Fin.ext
          show 0 = (b.2 ⟨0, by simp [full]⟩).val
          exact hb0.symm
        · apply Fin.ext; rfl
    · rintro ⟨a, rfl⟩
      apply Prod.ext
      · funext j; exact Fin.elim0 j
      · funext k
        have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
        subst hk0
        apply Fin.ext
        rfl

lemma cyclic_mul_exact {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    AbGrp.IsExactSeq (cyclicFG a ha).toAbGrp
      (cyclicFG (a * b) (Nat.mul_pos ha hb)).toAbGrp (cyclicFG b hb).toAbGrp := by
  let hab := Nat.mul_pos ha hb
  let c0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
  let f : AbHom (cyclicFG a ha).toAbGrp (cyclicFG (a * b) hab).toAbGrp :=
    { toFun := fun x =>
        (fun j => Fin.elim0 j, fun k =>
          ⟨b * (x.2 c0).val, by
            have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
            subst hk0
            have hlt : (x.2 c0).val < a := (x.2 c0).isLt
            show b * (x.2 c0).val < a * b
            rw [Nat.mul_comm a b]
            exact Nat.mul_lt_mul_of_pos_left hlt hb⟩)
      map_zero := by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext k; apply Fin.ext; simp [FGAb.toAbGrp]
      map_add := fun x y => by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext k
          have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
          subst hk0
          apply Fin.ext
          simp only [FGAb.toAbGrp, cyclicMod, cyclicFG]
          change b * (((x.2 c0).val + (y.2 c0).val) % a) =
            (b * (x.2 c0).val + b * (y.2 c0).val) % (a * b)
          let s := (x.2 c0).val + (y.2 c0).val
          have hdm : a * (s / a) + s % a = s := Nat.div_add_mod s a
          have hlt : b * (s % a) < a * b := by
            rw [Nat.mul_comm a b]
            exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt s ha) hb
          have hs : b * (x.2 c0).val + b * (y.2 c0).val = b * (s % a) + (a * b) * (s / a) := by
            calc b * (x.2 c0).val + b * (y.2 c0).val = b * s := (Nat.mul_add b _ _).symm
              _ = b * (a * (s / a) + s % a) := by rw [hdm]
              _ = b * (a * (s / a)) + b * (s % a) := Nat.mul_add b _ _
              _ = b * (s % a) + (a * b) * (s / a) := by
                rw [Nat.add_comm, ← Nat.mul_assoc, Nat.mul_comm b a]
          rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] }
  let g : AbHom (cyclicFG (a * b) hab).toAbGrp (cyclicFG b hb).toAbGrp :=
    { toFun := fun z =>
        (fun j => Fin.elim0 j, fun k =>
          ⟨(z.2 c0).val % b, by
            have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
            subst hk0
            exact Nat.mod_lt _ hb⟩)
      map_zero := by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext k; apply Fin.ext; simp [FGAb.toAbGrp]
      map_add := fun z₁ z₂ => by
        apply Prod.ext
        · funext j; exact Fin.elim0 j
        · funext k
          have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
          subst hk0
          apply Fin.ext
          simp only [FGAb.toAbGrp, cyclicMod, cyclicFG]
          change (((z₁.2 c0).val + (z₂.2 c0).val) % (a * b)) % b =
            ((z₁.2 c0).val % b + (z₂.2 c0).val % b) % b
          let s := (z₁.2 c0).val + (z₂.2 c0).val
          have hdm : (a * b) * (s / (a * b)) + s % (a * b) = s := Nat.div_add_mod s (a * b)
          have hmod : s % b = (s % (a * b)) % b := by
            calc s % b = ((a * b) * (s / (a * b)) + s % (a * b)) % b := by rw [hdm]
              _ = (s % (a * b) + b * (a * (s / (a * b)))) % b := by
                rw [Nat.add_comm, Nat.mul_comm a b, Nat.mul_assoc]
              _ = (s % (a * b)) % b := Nat.add_mul_mod_self_left _ _ _
          rw [← hmod, Nat.add_mod] }
  refine ⟨f, g, ?_, ?_, ?_⟩
  · intro x₁ x₂ heq
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · funext k
      have hk0 : k = c0 := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
      rw [hk0]
      apply Fin.ext
      have hval := congrArg (fun p => (p.2 c0).val) heq
      simp only [f] at hval
      exact Nat.eq_of_mul_eq_mul_left hb hval
  · intro c
    have hcb : (c.2 c0).val < b := (c.2 c0).isLt
    have hcab : (c.2 c0).val < a * b := Nat.lt_of_lt_of_le hcb (Nat.le_mul_of_pos_left b ha)
    refine ⟨(fun j => Fin.elim0 j, fun k => ⟨(c.2 c0).val, by
      have hk0 : k = c0 := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
      subst hk0
      exact hcab⟩), ?_⟩
    apply Prod.ext
    · funext j; exact Fin.elim0 j
    · funext k
      have hk0 : k = c0 := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
      rw [hk0]
      apply Fin.ext
      simp [g, Nat.mod_eq_of_lt hcb]
  · intro z
    constructor
    · intro hz
      have hzb : (z.2 c0).val % b = 0 := by
        have := congrArg (fun p => (p.2 c0).val) hz
        simpa [g, FGAb.toAbGrp] using this
      have hdvd : b ∣ (z.2 c0).val := Nat.dvd_of_mod_eq_zero hzb
      rcases hdvd with ⟨q, hq⟩
      have hqa : q < a := by
        have hlt : b * q < a * b := by rw [← hq]; exact (z.2 c0).isLt
        rw [Nat.mul_comm a b] at hlt
        exact Nat.lt_of_mul_lt_mul_left hlt
      refine ⟨(fun j => Fin.elim0 j, fun k => ⟨q, by
        have hk0 : k = c0 := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
        subst hk0
        exact hqa⟩), ?_⟩
      apply Prod.ext
      · funext j; exact Fin.elim0 j
      · funext k
        have hk0 : k = c0 := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
        rw [hk0]
        apply Fin.ext
        simp [f, hq]
    · rintro ⟨x, rfl⟩
      apply Prod.ext
      · funext j; exact Fin.elim0 j
      · funext k
        have hk0 : k = c0 := Fin.ext (by have := k.isLt; simp [cyclicFG] at this; omega)
        rw [hk0]
        apply Fin.ext
        simp [f, g, FGAb.toAbGrp, Nat.mul_mod_right]

lemma cyclic_tensor_eq {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    FGAb.tensor (cyclicFG a ha) (cyclicFG b hb) =
      cyclicFG (Nat.gcd a b) (Nat.gcd_pos_of_pos_left b ha) := by
  simp only [FGAb.tensor, cyclicFG]
  congr 1

/-! ### 4. Parts 1 and 2: Tensor-nilpotence and Balmer spectrum -/

lemma conn_iterTensor {n : Nat} (C : TruncSpectrumCat n) (X : C.Obj) (hX : C.conn 1 X) :
    ∀ k : Nat, 1 ≤ k → C.conn k (iterTensor C k X)
  | 0, hk => by omega
  | 1, _ => hX
  | k + 2, _ => by
    have ih := conn_iterTensor C X hX (k + 1) (by omega)
    exact C.conn_tensor (k + 1) 1 (iterTensor C (k + 1) X) X ih hX

theorem part1a (n : Nat) (C : TruncSpectrumCat n) (X : C.Obj) (hX : C.conn 1 X) :
    C.IsZero (iterTensor C (n + 1) X) :=
  C.trunc_vanish _ (conn_iterTensor C X hX (n + 1) (by omega))

theorem part1b (n : Nat) (C : TruncSpectrumCat n) (I : C.Obj → Prop)
    (hI : IsThickTensorIdeal C I) (hrad : IsRadical C I) :
    (∀ X, C.conn 1 X → I X) ∧ (∀ X, I X ↔ I (C.EM (C.pi0 X))) := by
  have hconn : ∀ X, C.conn 1 X → I X := by
    intro X hX
    have hz : C.IsZero (iterTensor C (n + 1) X) := part1a n C X hX
    exact hrad X (n + 1) (by omega) (hI.1 _ hz)
  refine ⟨hconn, fun X => ?_⟩
  rcases C.postnikov_zero X with ⟨Y, hY1, hseq⟩
  have hIY : I Y := hconn Y hY1
  exact ⟨fun hIX => hI.2.2.2.1 Y X (C.EM (C.pi0 X)) hseq hIY hIX,
         fun hIEM => hI.2.2.1 Y X (C.EM (C.pi0 X)) hseq hIY hIEM⟩

lemma primeIdeal_isPrime {n : Nat} (C : TruncSpectrumCat n) (q : SpecZ) :
    IsPrimeThickTensorIdeal C (primeIdeal C q) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro X hX
    exact isZero_not_inSupport (C.isZero_pi0 X hX) q
  · intro X Y hr hY hX
    exact hY (C.pi0_retract X Y q hr hX)
  · intro X Y Z hseq hX hZ hY
    rcases C.pi0_cofiber_ext X Y Z q hseq hY with h1 | h2
    · exact hX h1
    · exact hZ h2
  · intro X Y Z hseq _ hY hZ
    exact hY (C.pi0_cofiber_surj X Y Z q hseq hZ)
  · intro X Y hX hXY
    exact hX ((C.pi0_tensor X Y q).mp hXY).1
  · intro X Y hY hXY
    exact hY ((C.pi0_tensor X Y q).mp hXY).2
  · show ¬ ¬ FGAb.inSupport (C.pi0 C.unit) q
    rw [C.unit_pi0]
    exact fun h => h (int_inSupport q)
  · intro X Y hXY
    apply Classical.byContradiction
    intro hnone
    apply hXY
    exact (C.pi0_tensor X Y q).mpr
      ⟨Classical.byContradiction fun h => hnone (Or.inl h),
       Classical.byContradiction fun h => hnone (Or.inr h)⟩

lemma primeIdeal_inj {n : Nat} (C : TruncSpectrumCat n) (q₁ q₂ : SpecZ)
    (h : ∀ X, primeIdeal C q₁ X ↔ primeIdeal C q₂ X) : q₁ = q₂ := by
  have hfg : ∀ A : FGAb, FGAb.inSupport A q₁ ↔ FGAb.inSupport A q₂ := by
    intro A
    have hEM := h (C.EM A)
    simp only [primeIdeal, C.pi0_EM] at hEM
    constructor <;> intro ha <;> apply Classical.byContradiction <;> intro hb
    · exact hEM.mpr hb ha
    · exact hEM.mp hb ha
  cases q₁ with
  | zero =>
    cases q₂ with
    | zero => rfl
    | prime p hp =>
      have hbad := (hfg (cyclicFG p (by have := hp.1; omega))).mpr
        (Or.inr ⟨p, List.mem_cons_self, Nat.dvd_refl p⟩)
      simp [FGAb.inSupport, cyclicFG] at hbad
  | prime p₁ hp₁ =>
    cases q₂ with
    | zero =>
      have hbad := (hfg (cyclicFG p₁ (by have := hp₁.1; omega))).mp
        (Or.inr ⟨p₁, List.mem_cons_self, Nat.dvd_refl p₁⟩)
      simp [FGAb.inSupport, cyclicFG] at hbad
    | prime p₂ hp₂ =>
      have hmem := (hfg (cyclicFG p₁ (by have := hp₁.1; omega))).mp
        (Or.inr ⟨p₁, List.mem_cons_self, Nat.dvd_refl p₁⟩)
      simp only [FGAb.inSupport, cyclicFG, List.mem_singleton] at hmem
      rcases hmem with hr | ⟨m, rfl, hp₂p₁⟩
      · omega
      · rcases hp₁.2 p₂ hp₂p₁ with h1 | rfl
        · have := hp₂.1; omega
        · rfl

lemma prime_isRadical {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop)
    (hP : IsPrimeThickTensorIdeal C P) : IsRadical C P := by
  intro X k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => exact fun h => h
    | succ m' =>
      intro h
      rcases hP.2.2 (iterTensor C (m' + 1) X) X h with h1 | h2
      · exact ih (by omega) h1
      · exact h2

lemma fgab_tors_list_in_Q {Q : FGAb → Prop}
    (hQ_zero : ∀ A, FGAb.IsZero A → Q A)
    (hQ_ext : ∀ A B C', AbGrp.IsExactSeq A.toAbGrp B.toAbGrp C'.toAbGrp → Q A → Q C' → Q B) :
    ∀ (l : List Nat) (hl : ∀ m ∈ l, 0 < m),
      (∀ m (hm : m ∈ l), Q (cyclicFG m (hl m hm))) → Q ⟨0, l, hl⟩
  | [], _, _ => hQ_zero _ ⟨rfl, fun _ h => nomatch h⟩
  | m :: ms, hl, hall => by
    have hm : 0 < m := hl m List.mem_cons_self
    have hms : ∀ x ∈ ms, 0 < x := fun x hx => hl x (List.mem_cons_of_mem m hx)
    have htail : Q ⟨0, ms, hms⟩ :=
      fgab_tors_list_in_Q hQ_zero hQ_ext ms hms (fun x hx => hall x (List.mem_cons_of_mem m hx))
    have hhead : Q (cyclicFG m hm) := hall m List.mem_cons_self
    exact hQ_ext ⟨0, ms, hms⟩ ⟨0, m :: ms, hl⟩ (cyclicFG m hm)
      (tors_cons_exact hm hms) htail hhead

lemma primeIdeal_surj_zero {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop)
    (hpi0 : ∀ X, P X ↔ P (C.EM (C.pi0 X)))
    (Q : FGAb → Prop) (hQ_def : ∀ A, Q A ↔ P (C.EM A))
    (hQ_iff_tors : ∀ A : FGAb,
      Q A ↔ (A.rank = 0 ∧ ∀ m (hm : m ∈ A.tors), Q (cyclicFG m (A.tors_pos m hm))))
    (hQ_one : Q (cyclicFG 1 Nat.zero_lt_one))
    (hQ_mul : ∀ a b (ha : 0 < a) (hb : 0 < b),
      Q (cyclicFG a ha) → Q (cyclicFG b hb) → Q (cyclicFG (a * b) (Nat.mul_pos ha hb)))
    (hallp : ∀ p (hp : IsPrime p), Q (cyclicFG p (by have := hp.1; omega))) :
    ∀ X, P X ↔ primeIdeal C SpecZ.zero X := by
  have hQ_all_m : ∀ m (hm : 0 < m), Q (cyclicFG m hm) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hm1 : m = 1
      · subst hm1; exact hQ_one
      · have hm2 : 2 ≤ m := by omega
        rcases exists_prime_dvd m hm2 with ⟨p, hpp, hpm⟩
        rcases hpm with ⟨k, rfl⟩
        have hp2 := hpp.1
        have hkpos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp at hm
          · exact hpos
        have hklt : k < p * k :=
          calc k = 1 * k := (Nat.one_mul k).symm
            _ < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
        exact hQ_mul p k (by omega) hkpos (hallp p hpp) (ih k hklt hkpos)
  intro X
  rw [hpi0 X, ← hQ_def (C.pi0 X), hQ_iff_tors]
  simp only [primeIdeal, FGAb.inSupport]
  constructor
  · rintro ⟨hr, _⟩; omega
  · intro hr
    have hr0 : (C.pi0 X).rank = 0 := by omega
    exact ⟨hr0, fun m hm => hQ_all_m m ((C.pi0 X).tors_pos m hm)⟩

lemma primeIdeal_surj_prime {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop)
    (hpi0 : ∀ X, P X ↔ P (C.EM (C.pi0 X)))
    (Q : FGAb → Prop) (hQ_def : ∀ A, Q A ↔ P (C.EM A))
    (hQ_iff_tors : ∀ A : FGAb,
      Q A ↔ (A.rank = 0 ∧ ∀ m (hm : m ∈ A.tors), Q (cyclicFG m (A.tors_pos m hm))))
    (hQ_one : Q (cyclicFG 1 Nat.zero_lt_one))
    (hQ_mul : ∀ a b (ha : 0 < a) (hb : 0 < b),
      Q (cyclicFG a ha) → Q (cyclicFG b hb) → Q (cyclicFG (a * b) (Nat.mul_pos ha hb)))
    (hQ_dvd : ∀ a m (ha : 0 < a) (hm : 0 < m), a ∣ m →
      Q (cyclicFG m hm) → Q (cyclicFG a ha))
    (hQ_prime_or : ∀ p q (hp : IsPrime p) (hq : IsPrime q), p ≠ q →
      Q (cyclicFG p (by have := hp.1; omega)) ∨ Q (cyclicFG q (by have := hq.1; omega)))
    (p : Nat) (hp : IsPrime p) (hnp' : ¬ Q (cyclicFG p (by have := hp.1; omega))) :
    ∀ X, P X ↔ primeIdeal C (SpecZ.prime p hp) X := by
  have hq_other : ∀ q (hq : IsPrime q), q ≠ p → Q (cyclicFG q (by have := hq.1; omega)) := by
    intro q hq hne
    rcases hQ_prime_or p q hp hq hne.symm with h1 | h2
    · exact absurd h1 hnp'
    · exact h2
  have hQ_not_dvd : ∀ m (hm : 0 < m), ¬ p ∣ m → Q (cyclicFG m hm) := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm hndvd
      by_cases hm1 : m = 1
      · subst hm1; exact hQ_one
      · have hm2 : 2 ≤ m := by omega
        rcases exists_prime_dvd m hm2 with ⟨q, hqq, hqm⟩
        have hqp : q ≠ p := by
          rintro rfl
          exact hndvd hqm
        rcases hqm with ⟨k, rfl⟩
        have hkpos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · simp at hm
          · exact hpos
        have hq2 := hqq.1
        have hklt : k < q * k :=
          calc k = 1 * k := (Nat.one_mul k).symm
            _ < q * k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
        have hkndvd : ¬ p ∣ k := fun h => hndvd (Nat.dvd_trans h (Nat.dvd_mul_left k q))
        exact hQ_mul q k (by omega) hkpos (hq_other q hqq hqp) (ih k hklt hkpos hkndvd)
  intro X
  rw [hpi0 X, ← hQ_def (C.pi0 X), hQ_iff_tors]
  simp only [primeIdeal, FGAb.inSupport]
  constructor
  · rintro ⟨hr, hall⟩ (hpos | ⟨m, hm, hpm⟩)
    · omega
    · exact hnp' (hQ_dvd p m (by have := hp.1; omega) ((C.pi0 X).tors_pos m hm) hpm (hall m hm))
  · intro hnot
    refine ⟨Classical.byContradiction (fun hne => by apply hnot; left; omega), fun m hm => ?_⟩
    apply hQ_not_dvd m ((C.pi0 X).tors_pos m hm)
    intro hpm
    exact hnot (Or.inr ⟨m, hm, hpm⟩)

lemma primeIdeal_surj {n : Nat} (C : TruncSpectrumCat n) (P : C.Obj → Prop)
    (hP : IsPrimeThickTensorIdeal C P) :
    ∃ q : SpecZ, ∀ X, P X ↔ primeIdeal C q X := by
  have hrad := prime_isRadical C P hP
  rcases hP with ⟨hP_thick, hP_unit, hP_prime⟩
  have hpi0 := (part1b n C P hP_thick hrad).2
  rcases hP_thick with ⟨hP_zero, hP_ret, hP_ext, _, hP_tl, hP_tr⟩
  let Q : FGAb → Prop := fun A => P (C.EM A)
  have hQ_zero : ∀ A, FGAb.IsZero A → Q A := fun A hA => hP_zero _ (C.EM_zero A hA)
  have hQ_retract : ∀ A B, AbGrp.IsRetract A.toAbGrp B.toAbGrp → Q B → Q A :=
    fun A B hr hB => hP_ret _ _ (C.EM_retract A B hr) hB
  have hQ_ext : ∀ A B C', AbGrp.IsExactSeq A.toAbGrp B.toAbGrp C'.toAbGrp → Q A → Q C' → Q B :=
    fun A B C' hex hA hC => hP_ext _ _ _ (C.EM_exact_cofiber A B C' hex) hA hC
  have hQ_tensor : ∀ A B, Q (FGAb.tensor A B) ↔ Q A ∨ Q B := by
    intro A B
    have hEM := C.EM_tensor A B
    constructor
    · intro h
      have ht : P (C.tensor (C.EM A) (C.EM B)) := hP_ret _ _ hEM.2 h
      exact hP_prime (C.EM A) (C.EM B) ht
    · rintro (hA | hB)
      · exact hP_ret _ _ hEM.1 (hP_tl (C.EM A) (C.EM B) hA)
      · exact hP_ret _ _ hEM.1 (hP_tr (C.EM A) (C.EM B) hB)
  have hQ_not_int : ¬ Q FGAb.int := by
    intro h
    apply hP_unit
    rw [hpi0 C.unit, C.unit_pi0]
    exact h
  have hQ_rank_zero : ∀ A, Q A → A.rank = 0 := by
    intro A hQA
    apply Classical.byContradiction
    intro hr
    have hpos : 0 < A.rank := by omega
    exact hQ_not_int (hQ_retract FGAb.int A (int_retract_of_rank_pos hpos) hQA)
  have hQ_iff_tors : ∀ A : FGAb,
      Q A ↔ (A.rank = 0 ∧ ∀ m (hm : m ∈ A.tors), Q (cyclicFG m (A.tors_pos m hm))) := by
    intro A
    constructor
    · intro hQA
      refine ⟨hQ_rank_zero A hQA, fun m hm => ?_⟩
      exact hQ_retract (cyclicFG m (A.tors_pos m hm)) A (cyclicFG_retract_of_mem _ hm) hQA
    · rintro ⟨hr, hall⟩
      rcases A with ⟨r, tors, htors⟩
      dsimp at hr
      subst hr
      exact fgab_tors_list_in_Q hQ_zero hQ_ext tors htors (fun m hm => hall m hm)
  have hQ_one : Q (cyclicFG 1 Nat.zero_lt_one) :=
    hQ_zero _ ⟨rfl, fun _ h => List.mem_singleton.mp h⟩
  have hQ_mul : ∀ a b (ha : 0 < a) (hb : 0 < b),
      Q (cyclicFG a ha) → Q (cyclicFG b hb) → Q (cyclicFG (a * b) (Nat.mul_pos ha hb)) :=
    fun a b ha hb hQa hQb => hQ_ext _ _ _ (cyclic_mul_exact ha hb) hQa hQb
  have hQ_dvd : ∀ a m (ha : 0 < a) (hm : 0 < m), a ∣ m →
      Q (cyclicFG m hm) → Q (cyclicFG a ha) := by
    intro a m ha hm hadvd hQm
    have heq := cyclic_tensor_eq ha hm
    have hgcd : Nat.gcd a m = a := Nat.gcd_eq_left hadvd
    have hfg : FGAb.tensor (cyclicFG a ha) (cyclicFG m hm) = cyclicFG a ha := by
      rw [heq]; congr 1
    rw [← hfg]
    exact (hQ_tensor _ _).mpr (Or.inr hQm)
  have hQ_prime_or : ∀ p q (hp : IsPrime p) (hq : IsPrime q), p ≠ q →
      Q (cyclicFG p (by have := hp.1; omega)) ∨ Q (cyclicFG q (by have := hq.1; omega)) := by
    intro p q hp hq hne
    have h1 : Q (FGAb.tensor (cyclicFG p (by have := hp.1; omega))
        (cyclicFG q (by have := hq.1; omega))) := by
      rw [cyclic_tensor_eq]
      have hgcd : Nat.gcd p q = 1 := prime_gcd_eq_one hp hq hne
      have hzero : FGAb.IsZero (cyclicFG (Nat.gcd p q)
          (Nat.gcd_pos_of_pos_left q (by have := hp.1; omega))) := by
        refine ⟨rfl, fun x hx => ?_⟩
        rw [List.mem_singleton.mp hx, hgcd]
      exact hQ_zero _ hzero
    exact (hQ_tensor _ _).mp h1
  rcases Classical.em (∀ p (hp : IsPrime p), Q (cyclicFG p (by have := hp.1; omega))) with
    hallp | hnotallp
  · exact ⟨SpecZ.zero,
      primeIdeal_surj_zero C P hpi0 Q (fun _ => Iff.rfl) hQ_iff_tors hQ_one hQ_mul hallp⟩
  · have hexp : ∃ p, IsPrime p ∧ ¬ ∀ (hp : IsPrime p), Q (cyclicFG p (by have := hp.1; omega)) := by
      apply Classical.byContradiction
      intro hnone
      apply hnotallp
      intro p hp
      apply Classical.byContradiction
      intro hn
      exact hnone ⟨p, hp, fun h => hn (h hp)⟩
    rcases hexp with ⟨p, hp, hnp⟩
    have hnp' : ¬ Q (cyclicFG p (by have := hp.1; omega)) := fun h => hnp (fun _ => h)
    exact ⟨SpecZ.prime p hp,
      primeIdeal_surj_prime C P hpi0 Q (fun _ => Iff.rfl) hQ_iff_tors
        hQ_one hQ_mul hQ_dvd hQ_prime_or p hp hnp'⟩

theorem part2 (n : Nat) (C : TruncSpectrumCat n) :
    (∀ q : SpecZ, IsPrimeThickTensorIdeal C (primeIdeal C q)) ∧
    (∀ q₁ q₂ : SpecZ, (∀ X, primeIdeal C q₁ X ↔ primeIdeal C q₂ X) → q₁ = q₂) ∧
    (∀ P : C.Obj → Prop, IsPrimeThickTensorIdeal C P →
      ∃ q : SpecZ, (∀ X, P X ↔ primeIdeal C q X) ∧
        ∀ q' : SpecZ, (∀ X, P X ↔ primeIdeal C q' X) → q' = q) ∧
    (∀ q₁ q₂ : SpecZ,
      (∀ X, primeIdeal C q₁ X → primeIdeal C q₂ X) ↔ SpecZ.specializes q₂ q₁) := by
  refine ⟨primeIdeal_isPrime C, primeIdeal_inj C, ?_, ?_⟩
  · intro P hP
    rcases primeIdeal_surj C P hP with ⟨q, hq⟩
    refine ⟨q, hq, fun q' hq' => ?_⟩
    exact primeIdeal_inj C q' q (fun X => (hq' X).symm.trans (hq X))
  · intro q₁ q₂
    constructor
    · intro himp
      have hfg : ∀ A : FGAb, FGAb.inSupport A q₂ → FGAb.inSupport A q₁ := by
        intro A h2
        apply Classical.byContradiction
        intro h1
        have h := himp (C.EM A)
        simp only [primeIdeal, C.pi0_EM] at h
        exact h h1 h2
      cases q₂ with
      | zero => exact Or.inr rfl
      | prime p₂ hp₂ =>
        cases q₁ with
        | zero =>
          have := hfg (cyclicFG p₂ (by have := hp₂.1; omega))
            (Or.inr ⟨p₂, List.mem_cons_self, Nat.dvd_refl p₂⟩)
          simp [FGAb.inSupport, cyclicFG] at this
        | prime p₁ hp₁ =>
          have h := hfg (cyclicFG p₂ (by have := hp₂.1; omega))
            (Or.inr ⟨p₂, List.mem_cons_self, Nat.dvd_refl p₂⟩)
          simp only [FGAb.inSupport, cyclicFG, List.mem_singleton] at h
          rcases h with hr | ⟨m, rfl, hp₁p₂⟩
          · omega
          · rcases hp₂.2 p₁ hp₁p₂ with h1 | rfl
            · have := hp₁.1; omega
            · exact Or.inl rfl
    · rintro (rfl | rfl) X hX
      · exact hX
      · intro h0
        apply hX
        cases q₁ with
        | zero => exact h0
        | prime _ _ => left; exact h0

/-! ### 5. Part 3: Concrete Realization -/

def tensorGraded (X Y : Nat → FGAb) : Nat → FGAb
  | 0 => FGAb.tensor (X 0) (Y 0)
  | k + 1 =>
    (List.range (k + 2)).foldl
      (fun acc i => FGAb.directSum acc (FGAb.tensor (X i) (Y (k + 1 - i))))
      FGAb.zero

lemma foldl_directSum_isZero {α : Type} (f : α → FGAb) :
    ∀ (l : List α) (init : FGAb), FGAb.IsZero init →
      (∀ x ∈ l, FGAb.IsZero (f x)) →
      FGAb.IsZero (l.foldl (fun acc x => FGAb.directSum acc (f x)) init)
  | [], init, hinit, _ => hinit
  | x :: xs, init, hinit, hf => by
    simp only [List.foldl_cons]
    apply foldl_directSum_isZero f xs
    · exact isZero_directSum hinit (hf x List.mem_cons_self)
    · intro y hy
      exact hf y (List.mem_cons_of_mem x hy)

def cofibGrp (X Y Z : Nat → FGAb) (k : Nat) : FGAb :=
  match k % 3 with
  | 0 => Z (k / 3)
  | 1 => Y (k / 3)
  | _ => X (k / 3)

def concreteCofiber (n : Nat) (X Y Z : Nat → FGAb) : Prop :=
  ∃ d : ∀ k, k < 3 * n + 2 →
      AbHom (cofibGrp X Y Z (k + 1)).toAbGrp (cofibGrp X Y Z k).toAbGrp,
    (∀ c, ∃ b, (d 0 (by omega)).toFun b = c) ∧
    (∀ k (hk : k < 3 * n + 1), ∀ y,
      (d k (by omega)).toFun y = (cofibGrp X Y Z k).toAbGrp.zero ↔
        ∃ x, (d (k + 1) (by omega)).toFun x = y)

def emObj (A : FGAb) : Nat → FGAb :=
  fun k => if k = 0 then A else FGAb.zero

lemma cofibGrp_em_ge_three (A B C : FGAb) (k : Nat) (hk : 3 ≤ k) :
    cofibGrp (emObj A) (emObj B) (emObj C) k = FGAb.zero := by
  have hd : ¬ k < 3 := by omega
  simp only [cofibGrp, emObj]
  rcases h : k % 3 with _ | _ | _
  · simp [if_neg hd]
  · simp [if_neg hd]
  · simp [if_neg hd]

def concreteCat (n : Nat) : TruncSpectrumCat n where
  Obj := Nat → FGAb
  zero := fun _ => FGAb.zero
  unit := emObj FGAb.int
  tensor := tensorGraded
  oplus := fun X Y k => FGAb.directSum (X k) (Y k)
  IsZero := fun X => ∀ i, i ≤ n → FGAb.IsZero (X i)
  IsRetract := fun X Y => ∀ i, i ≤ n → AbGrp.IsRetract (X i).toAbGrp (Y i).toAbGrp
  IsCofiberSeq := concreteCofiber n
  pi0 := fun X => X 0
  EM := emObj
  conn := fun k X => ∀ i, i < k → i ≤ n → FGAb.IsZero (X i)
  zero_isZero := fun _ _ => isZero_zero
  isZero_pi0 := fun X hX => hX 0 (Nat.zero_le n)
  unit_pi0 := rfl
  pi0_retract := fun X Y q hr hX => isRetract_inSupport (hr 0 (Nat.zero_le n)) hX
  pi0_cofiber_surj := by
    intro X Y Z q ⟨d, hsurj, _⟩ hZ
    exact surj_inSupport ⟨d 0 (by omega), hsurj⟩ hZ
  pi0_cofiber_ext := by
    intro X Y Z q ⟨d, _, hex⟩ hY
    exact exact_inSupport ⟨d 1 (by omega), d 0 (by omega), hex 0 (by omega)⟩ hY
  pi0_tensor := fun X Y q => inSupport_tensor
  pi0_oplus := fun X Y q => inSupport_directSum
  pi0_EM := fun _ => rfl
  EM_zero := fun A hA i _ => by
    by_cases hi : i = 0
    · subst hi; exact hA
    · simp only [emObj, hi, ↓reduceIte]; exact isZero_zero
  EM_exact_cofiber := by
    intro A B C ⟨f, g, hfinj, hgsurj, hfg⟩
    let d : ∀ k, k < 3 * n + 2 →
        AbHom (cofibGrp (emObj A) (emObj B) (emObj C) (k + 1)).toAbGrp
              (cofibGrp (emObj A) (emObj B) (emObj C) k).toAbGrp :=
      fun k _ =>
        match k with
        | 0 => g
        | 1 => f
        | _ + 2 => AbHom.zeroMap _ _
    refine ⟨d, hgsurj, fun k hk y => ?_⟩
    cases k with
    | zero => exact hfg y
    | succ k' =>
      cases k' with
      | zero =>
        change f.toFun y = B.toAbGrp.zero ↔ ∃ x, (AbHom.zeroMap _ _).toFun x = y
        constructor
        · intro hy
          have hyz : y = A.toAbGrp.zero := hfinj y A.toAbGrp.zero (hy.trans f.map_zero.symm)
          exact ⟨(cofibGrp (emObj A) (emObj B) (emObj C) 3).toAbGrp.zero, hyz.symm⟩
        · rintro ⟨_, rfl⟩
          exact f.map_zero
      | succ k'' =>
        have hzero : FGAb.IsZero (cofibGrp (emObj A) (emObj B) (emObj C) (k'' + 3)) := by
          rw [cofibGrp_em_ge_three A B C (k'' + 3) (by omega)]
          exact isZero_zero
        have hy : y = (cofibGrp (emObj A) (emObj B) (emObj C) (k'' + 3)).toAbGrp.zero :=
          (isZero_iff_all_zero _).mp hzero y
        constructor
        · intro _
          refine ⟨(cofibGrp (emObj A) (emObj B) (emObj C) (k'' + 4)).toAbGrp.zero, ?_⟩
          exact hy.symm
        · intro _
          rfl
  EM_retract := fun A B hr i _ => by
    by_cases hi : i = 0
    · subst hi; exact hr
    · simp only [emObj, hi, ↓reduceIte]; exact abRetract_refl _
  EM_tensor := fun A B => by
    constructor <;> intro i _
    · by_cases hi : i = 0
      · subst hi; exact abRetract_refl _
      · simp only [emObj, hi, ↓reduceIte]
        rcases i with _ | m
        · exact absurd rfl hi
        · apply isRetract_of_isZero isZero_zero
          apply foldl_directSum_isZero _ _ _ isZero_zero
          intro j _
          by_cases hj : j = 0
          · subst hj
            exact isZero_tensor_right isZero_zero
          · simp only [emObj, hj, ↓reduceIte]
            exact isZero_tensor_left isZero_zero
    · by_cases hi : i = 0
      · subst hi; exact abRetract_refl _
      · simp only [emObj, hi, ↓reduceIte]
        rcases i with _ | m
        · exact absurd rfl hi
        · apply isRetract_of_isZero _ isZero_zero
          apply foldl_directSum_isZero _ _ _ isZero_zero
          intro j _
          by_cases hj : j = 0
          · subst hj
            exact isZero_tensor_right isZero_zero
          · simp only [emObj, hj, ↓reduceIte]
            exact isZero_tensor_left isZero_zero
  postnikov_zero := by
    intro X
    let Y : Nat → FGAb := fun i => if i = 0 then FGAb.zero else X i
    let Z : Nat → FGAb := emObj (X 0)
    have hY1 : ∀ i, i < 1 → i ≤ n → FGAb.IsZero (Y i) := by
      intro i hi _
      have hi0 : i = 0 := by omega
      subst hi0
      exact isZero_zero
    let d : ∀ k, k < 3 * n + 2 →
        AbHom (cofibGrp Y X Z (k + 1)).toAbGrp (cofibGrp Y X Z k).toAbGrp :=
      fun k _ =>
        if h0 : k = 0 then
          AbHom.ofEq (by subst h0; rfl)
        else if hmod : k % 3 = 1 ∧ 1 ≤ k / 3 then
          AbHom.ofEq (by
            have hk1m : (k + 1) % 3 = 2 := by omega
            have hk1d : (k + 1) / 3 = k / 3 := by omega
            have hne0 : k / 3 ≠ 0 := by omega
            simp only [cofibGrp, hmod.1, hk1m, hk1d, Y, if_neg hne0])
        else
          AbHom.zeroMap _ _
    refine ⟨Y, hY1, d, ?_, ?_⟩
    · intro c
      have h0 : (0 : Nat) = 0 := rfl
      simp only [d, dif_pos h0]
      exact (ofEq_bijective _).1 c
    · intro k hk y
      by_cases hk0 : k = 0
      · subst hk0
        have h0 : (0 : Nat) = 0 := rfl
        have h1ne : (1 : Nat) ≠ 0 := by omega
        have h1not : ¬ ((1 : Nat) % 3 = 1 ∧ 1 ≤ 1 / 3) := by omega
        simp only [d, dif_pos h0, dif_neg h1ne, dif_neg h1not]
        constructor
        · intro hy
          have hyz := (ofEq_bijective _).2 y hy
          exact ⟨(cofibGrp Y X Z 2).toAbGrp.zero, hyz.symm⟩
        · rintro ⟨_, rfl⟩
          exact (AbHom.ofEq _).map_zero
      · by_cases hk1 : k = 1
        · subst hk1
          have hz : FGAb.IsZero (cofibGrp Y X Z 2) := by
            simp only [cofibGrp, Y]; exact isZero_zero
          have hy : y = (cofibGrp Y X Z 2).toAbGrp.zero :=
            (isZero_iff_all_zero _).mp hz y
          have h1ne : (1 : Nat) ≠ 0 := by omega
          have h1not : ¬ ((1 : Nat) % 3 = 1 ∧ 1 ≤ 1 / 3) := by omega
          have h2ne : (2 : Nat) ≠ 0 := by omega
          have h2not : ¬ ((2 : Nat) % 3 = 1 ∧ 1 ≤ 2 / 3) := by omega
          simp only [d, dif_neg h1ne, dif_neg h1not, dif_neg h2ne, dif_neg h2not]
          constructor
          · intro _; exact ⟨(cofibGrp Y X Z 3).toAbGrp.zero, hy.symm⟩
          · intro _; rfl
        · by_cases hk2 : k = 2
          · subst hk2
            have hz : FGAb.IsZero (cofibGrp Y X Z 3) := by
              simp only [cofibGrp, Z, emObj]; exact isZero_zero
            have hy : y = (cofibGrp Y X Z 3).toAbGrp.zero :=
              (isZero_iff_all_zero _).mp hz y
            have h2ne : (2 : Nat) ≠ 0 := by omega
            have h2not : ¬ ((2 : Nat) % 3 = 1 ∧ 1 ≤ 2 / 3) := by omega
            have h3ne : (3 : Nat) ≠ 0 := by omega
            have h3not : ¬ ((3 : Nat) % 3 = 1 ∧ 1 ≤ 3 / 3) := by omega
            simp only [d, dif_neg h2ne, dif_neg h2not, dif_neg h3ne, dif_neg h3not]
            constructor
            · intro _; exact ⟨(cofibGrp Y X Z 4).toAbGrp.zero, hy.symm⟩
            · intro _; rfl
          · have hk3 : 3 ≤ k := by omega
            rcases Nat.mod_lt k (by omega : 0 < 3) with hmodlt
            by_cases hm0 : k % 3 = 0
            · have hknot : ¬ (k % 3 = 1 ∧ 1 ≤ k / 3) := by omega
              have hk1ne : k + 1 ≠ 0 := by omega
              have hk1ok : (k + 1) % 3 = 1 ∧ 1 ≤ (k + 1) / 3 := by omega
              simp only [d, dif_neg hk0, dif_neg hknot, dif_neg hk1ne, dif_pos hk1ok]
              constructor
              · intro _; exact (ofEq_bijective _).1 y
              · intro _; rfl
            · by_cases hm1 : k % 3 = 1
              · have hkok : k % 3 = 1 ∧ 1 ≤ k / 3 := ⟨hm1, by omega⟩
                have hk1ne : k + 1 ≠ 0 := by omega
                have hk1not : ¬ ((k + 1) % 3 = 1 ∧ 1 ≤ (k + 1) / 3) := by omega
                simp only [d, dif_neg hk0, dif_pos hkok, dif_neg hk1ne, dif_neg hk1not]
                constructor
                · intro hy
                  have hyz := (ofEq_bijective _).2 y hy
                  exact ⟨(cofibGrp Y X Z (k + 2)).toAbGrp.zero, hyz.symm⟩
                · rintro ⟨_, rfl⟩
                  exact (AbHom.ofEq _).map_zero
              · have hm2 : k % 3 = 2 := by omega
                have hknot : ¬ (k % 3 = 1 ∧ 1 ≤ k / 3) := by omega
                have hk1m : (k + 1) % 3 = 0 := by omega
                have hk1d : (k + 1) / 3 ≠ 0 := by omega
                have hz : FGAb.IsZero (cofibGrp Y X Z (k + 1)) := by
                  simp only [cofibGrp, hk1m, Z, emObj, if_neg hk1d]
                  exact isZero_zero
                have hy : y = (cofibGrp Y X Z (k + 1)).toAbGrp.zero :=
                  (isZero_iff_all_zero _).mp hz y
                simp only [d, dif_neg hk0, dif_neg hknot]
                constructor
                · intro _
                  refine ⟨(cofibGrp Y X Z (k + 2)).toAbGrp.zero, ?_⟩
                  rw [(d (k + 1) (by omega)).map_zero, hy]
                · intro _; rfl
  conn_tensor := by
    intro a b X Y hX hY i hi hin
    cases i with
    | zero =>
      have ha : 0 < a ∨ 0 < b := by omega
      rcases ha with ha | hb
      · exact isZero_tensor_left (hX 0 ha hin)
      · exact isZero_tensor_right (hY 0 hb hin)
    | succ m =>
      apply foldl_directSum_isZero _ _ _ isZero_zero
      intro j hj
      rw [List.mem_range] at hj
      have hjab : j < a ∨ m + 1 - j < b := by omega
      rcases hjab with hja | hjb
      · exact isZero_tensor_left (hX j hja (by omega))
      · exact isZero_tensor_right (hY (m + 1 - j) hjb (by omega))
  trunc_vanish := fun X hX i hin => hX i (by omega) hin

lemma cofibGrp_3i (X Y Z : Nat → FGAb) (i : Nat) : cofibGrp X Y Z (3 * i) = Z i := by
  have hm : (3 * i) % 3 = 0 := by omega
  have hd : (3 * i) / 3 = i := by omega
  simp [cofibGrp, hm, hd]

lemma cofibGrp_3i_1 (X Y Z : Nat → FGAb) (i : Nat) : cofibGrp X Y Z (3 * i + 1) = Y i := by
  have hm : (3 * i + 1) % 3 = 1 := by omega
  have hd : (3 * i + 1) / 3 = i := by omega
  simp [cofibGrp, hm, hd]

lemma cofibGrp_3i_2 (X Y Z : Nat → FGAb) (i : Nat) : cofibGrp X Y Z (3 * i + 2) = X i := by
  have hm : (3 * i + 2) % 3 = 2 := by omega
  have hd : (3 * i + 2) / 3 = i := by omega
  simp [cofibGrp, hm, hd]

lemma concrete_conn_thick (n k : Nat) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    IsThickTensorIdeal (concreteCat n) (fun X => (concreteCat n).conn k X) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX i _ hin
    exact hX i hin
  · intro X Y hr hY i hik hin
    exact isRetract_isZero (hr i hin) (hY i hik hin)
  · intro X Y Z ⟨d, _, hex⟩ hX hZ i hik hin
    have hz_cof : FGAb.IsZero (cofibGrp X Y Z (3 * i + 1)) := by
      rw [isZero_iff_all_zero]
      intro y
      have hd_g : (d (3 * i) (by omega)).toFun y =
          (cofibGrp X Y Z (3 * i)).toAbGrp.zero := by
        have hzZ : FGAb.IsZero (cofibGrp X Y Z (3 * i)) := by
          rw [cofibGrp_3i X Y Z i]
          exact hZ i hik hin
        exact (isZero_iff_all_zero _).mp hzZ _
      rcases (hex (3 * i) (by omega) y).mp hd_g with ⟨x, hx⟩
      have hzX : FGAb.IsZero (cofibGrp X Y Z (3 * i + 2)) := by
        rw [cofibGrp_3i_2 X Y Z i]
        exact hX i hik hin
      have hx0 : x = (cofibGrp X Y Z (3 * i + 2)).toAbGrp.zero :=
        (isZero_iff_all_zero _).mp hzX x
      rw [hx0, (d (3 * i + 1) (by omega)).map_zero] at hx
      exact hx.symm
    rw [cofibGrp_3i_1 X Y Z i] at hz_cof
    exact hz_cof
  · intro X Y Z ⟨d, hsurj, hex⟩ hX hY i hik hin
    cases i with
    | zero =>
      rw [isZero_iff_all_zero]
      intro z
      rcases hsurj z with ⟨b, hb⟩
      have hzY : FGAb.IsZero (cofibGrp X Y Z 1) := by
        simpa [cofibGrp] using hY 0 hik hin
      have hb0 : b = (cofibGrp X Y Z 1).toAbGrp.zero :=
        (isZero_iff_all_zero _).mp hzY b
      rw [hb0, (d 0 (by omega)).map_zero] at hb
      exact hb.symm
    | succ j =>
      have hz_cof : FGAb.IsZero (cofibGrp X Y Z (3 * j + 3)) := by
        rw [isZero_iff_all_zero]
        intro z
        have hd_g : (d (3 * j + 2) (by omega)).toFun z =
            (cofibGrp X Y Z (3 * j + 2)).toAbGrp.zero := by
          have hzX : FGAb.IsZero (cofibGrp X Y Z (3 * j + 2)) := by
            rw [cofibGrp_3i_2 X Y Z j]
            exact hX j (by omega) (by omega)
          exact (isZero_iff_all_zero _).mp hzX _
        rcases (hex (3 * j + 2) (by omega) z).mp hd_g with ⟨y, hy⟩
        have hzY : FGAb.IsZero (cofibGrp X Y Z (3 * j + 4)) := by
          have h4 : 3 * j + 4 = 3 * (j + 1) + 1 := by omega
          rw [h4, cofibGrp_3i_1 X Y Z (j + 1)]
          exact hY (j + 1) hik hin
        have hy0 : y = (cofibGrp X Y Z (3 * j + 4)).toAbGrp.zero :=
          (isZero_iff_all_zero _).mp hzY y
        rw [hy0, (d (3 * j + 3) (by omega)).map_zero] at hy
        exact hy.symm
      have h3 : 3 * j + 3 = 3 * (j + 1) := by omega
      rw [h3, cofibGrp_3i X Y Z (j + 1)] at hz_cof
      exact hz_cof
  · intro X Y hX
    have h := (concreteCat n).conn_tensor k 0 X Y hX (fun _ h0 _ => by omega)
    simpa only [Nat.add_zero] using h
  · intro X Y hY
    have h := (concreteCat n).conn_tensor 0 k X Y (fun _ h0 _ => by omega) hY
    simpa only [Nat.zero_add] using h

theorem part3 (n : Nat) : ∃ C : TruncSpectrumCat n,
    (∀ k : Nat, 1 ≤ k → k ≤ n + 1 → IsThickTensorIdeal C (fun X => C.conn k X)) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ n →
      ∃ X : C.Obj, C.conn k X ∧ ¬ C.conn (k + 1) X) ∧
    (∀ k : Nat, 2 ≤ k → k ≤ n + 1 → ¬ IsRadical C (fun X => C.conn k X)) ∧
    (1 ≤ n → ∀ P : C.Obj → Prop, IsPrimeThickTensorIdeal C P → ¬ IsFiberClosed C P) := by
  refine ⟨concreteCat n, ?_, ?_, ?_, ?_⟩
  · exact concrete_conn_thick n
  · intro k hk1 hkn
    let X : (concreteCat n).Obj := fun i => if i = k then FGAb.int else FGAb.zero
    refine ⟨X, ?_, ?_⟩
    · intro i hik _
      have hne : i ≠ k := by omega
      simp only [X, if_neg hne]
      exact isZero_zero
    · intro hconn
      have hk := hconn k (by omega) hkn
      simp only [X, ↓reduceIte] at hk
      have hr := hk.1
      simp [FGAb.int] at hr
  · intro k hk2 hkn hrad
    let X : (concreteCat n).Obj := fun i => if i = 1 then FGAb.int else FGAb.zero
    have hX1 : (concreteCat n).conn 1 X := by
      intro i hi _
      have hi0 : i = 0 := by omega
      subst hi0
      simp only [X]
      exact isZero_zero
    have hzero : (concreteCat n).IsZero (iterTensor (concreteCat n) (n + 1) X) :=
      part1a n (concreteCat n) X hX1
    have hconn_iter : (concreteCat n).conn k (iterTensor (concreteCat n) (n + 1) X) :=
      fun i _ hin => hzero i hin
    have hXk := hrad X (n + 1) (by omega) hconn_iter
    have h1 := hXk 1 (by omega) (by omega)
    simp only [X, ↓reduceIte] at h1
    have hr := h1.1
    simp [FGAb.int] at hr
  · intro hn1 P hP hfc
    rcases primeIdeal_surj (concreteCat n) P hP with ⟨q, hq⟩
    let X : (concreteCat n).Obj := emObj FGAb.int
    let Y : (concreteCat n).Obj := (concreteCat n).zero
    let Z : (concreteCat n).Obj := fun i => if i = 1 then FGAb.int else FGAb.zero
    have hseq : (concreteCat n).IsCofiberSeq X Y Z := by
      let d : ∀ k, k < 3 * n + 2 →
          AbHom (cofibGrp X Y Z (k + 1)).toAbGrp (cofibGrp X Y Z k).toAbGrp :=
        fun k _ =>
          if h2 : k = 2 then
            AbHom.ofEq (by subst h2; rfl)
          else
            AbHom.zeroMap _ _
      refine ⟨d, ?_, ?_⟩
      · intro c
        have hz : FGAb.IsZero (cofibGrp X Y Z 0) := by
          simp only [cofibGrp, Z]; exact isZero_zero
        refine ⟨(cofibGrp X Y Z 1).toAbGrp.zero, ?_⟩
        exact ((isZero_iff_all_zero _).mp hz c).symm
      · intro k hk y
        by_cases hk0 : k = 0
        · subst hk0
          have hz : FGAb.IsZero (cofibGrp X Y Z 1) := by
            simp only [cofibGrp, Y]; exact isZero_zero
          have hy := (isZero_iff_all_zero _).mp hz y
          have h0ne2 : (0 : Nat) ≠ 2 := by omega
          have h1ne2 : (1 : Nat) ≠ 2 := by omega
          simp only [d, dif_neg h0ne2, dif_neg h1ne2]
          constructor
          · intro _; exact ⟨(cofibGrp X Y Z 2).toAbGrp.zero, hy.symm⟩
          · intro _; rfl
        · by_cases hk1 : k = 1
          · subst hk1
            have h1ne2 : (1 : Nat) ≠ 2 := by omega
            have h2eq2 : (2 : Nat) = 2 := rfl
            simp only [d, dif_neg h1ne2, dif_pos h2eq2]
            constructor
            · intro _; exact (ofEq_bijective _).1 y
            · intro _; rfl
          · by_cases hk2 : k = 2
            · subst hk2
              have h2eq2 : (2 : Nat) = 2 := rfl
              have h3ne2 : (3 : Nat) ≠ 2 := by omega
              simp only [d, dif_pos h2eq2, dif_neg h3ne2]
              constructor
              · intro hy
                have hyz := (ofEq_bijective _).2 y hy
                exact ⟨(cofibGrp X Y Z 4).toAbGrp.zero, hyz.symm⟩
              · rintro ⟨_, rfl⟩
                exact (AbHom.ofEq _).map_zero
            · have hk3 : 3 ≤ k := by omega
              have hz : FGAb.IsZero (cofibGrp X Y Z (k + 1)) := by
                have hd : (k + 1) / 3 ≥ 1 := by omega
                have hne0 : (k + 1) / 3 ≠ 0 := by omega
                rcases hmod : (k + 1) % 3 with _ | _ | _
                · have hne1 : (k + 1) / 3 ≠ 1 := by omega
                  simp only [cofibGrp, hmod, Z, if_neg hne1]
                  exact isZero_zero
                · simp only [cofibGrp, hmod, Y]
                  exact isZero_zero
                · simp only [cofibGrp, hmod, X, emObj, if_neg hne0]
                  exact isZero_zero
              have hy := (isZero_iff_all_zero _).mp hz y
              have hkne2 : k ≠ 2 := hk2
              have hk1ne2 : k + 1 ≠ 2 := by omega
              simp only [d, dif_neg hkne2, dif_neg hk1ne2]
              constructor
              · intro _; exact ⟨(cofibGrp X Y Z (k + 2)).toAbGrp.zero, hy.symm⟩
              · intro _; rfl
    have hPY : P Y := (hq Y).mpr (isZero_not_inSupport isZero_zero q)
    have hPZ : P Z := (hq Z).mpr (isZero_not_inSupport isZero_zero q)
    have hPX : P X := hfc X Y Z hseq hPY hPZ
    have hnot : ¬ FGAb.inSupport FGAb.int q := (hq X).mp hPX
    exact hnot (int_inSupport q)

/-! ### 6. Part 4: Non-connective [-n, n] obstruction -/

lemma foldl_directSum_rank_ge {α : Type} (f : α → FGAb) :
    ∀ (l : List α) (init : FGAb),
      init.rank ≤ (l.foldl (fun acc x => FGAb.directSum acc (f x)) init).rank
  | [], _ => Nat.le_refl _
  | x :: xs, init => by
    simp only [List.foldl_cons]
    have h1 : init.rank ≤ (FGAb.directSum init (f x)).rank := by
      show init.rank ≤ init.rank + (f x).rank
      omega
    exact Nat.le_trans h1 (foldl_directSum_rank_ge f xs (FGAb.directSum init (f x)))

lemma foldl_directSum_rank_mem {α : Type} (f : α → FGAb) :
    ∀ (l : List α) (init : FGAb) (a : α), a ∈ l →
      (f a).rank ≤ (l.foldl (fun acc x => FGAb.directSum acc (f x)) init).rank
  | [], _, _, ha => nomatch ha
  | x :: xs, init, a, ha => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · have h1 : (f a).rank ≤ (FGAb.directSum init (f a)).rank := by
        show (f a).rank ≤ init.rank + (f a).rank
        omega
      exact Nat.le_trans h1 (foldl_directSum_rank_ge f xs (FGAb.directSum init (f a)))
    · exact foldl_directSum_rank_mem f xs (FGAb.directSum init (f x)) a hxs

lemma mem_finRangeInt_n (n : Nat) : (n : Int) ∈ finRangeInt n := by
  simp only [finRangeInt, List.mem_map, List.mem_range]
  refine ⟨2 * n, by omega, by omega⟩

theorem part4 (n : Nat) (hn : 1 ≤ n) :
    let X := shiftNC n FGAb.int
    let Z := shiftNC (-(n : Int)) FGAb.int
    FGAb.IsZero ((tensorNC n (tensorNC n X X) Z) (n : Int)) ∧
    ¬ FGAb.IsZero ((tensorNC n X (tensorNC n X Z)) (n : Int)) := by
  intro X Z
  have hXX_zero : ∀ k : Int, FGAb.IsZero ((tensorNC n X X) k) := by
    intro k
    simp only [tensorNC]
    split
    · next hk =>
      apply foldl_directSum_isZero _ _ _ isZero_zero
      intro i hi
      rw [List.mem_filter] at hi
      by_cases hin : i = (n : Int)
      · have hkne : k - i ≠ (n : Int) := by omega
        have hzero : X (k - i) = FGAb.zero := by simp [X, shiftNC, hkne]
        rw [hzero]
        exact isZero_tensor_right isZero_zero
      · have hzero : X i = FGAb.zero := by simp [X, shiftNC, hin]
        rw [hzero]
        exact isZero_tensor_left isZero_zero
    · exact isZero_zero
  constructor
  · simp only [tensorNC]
    split
    · apply foldl_directSum_isZero _ _ _ isZero_zero
      intro i _
      exact isZero_tensor_left (hXX_zero i)
    · exact isZero_zero
  · have hXZ_rank : 1 ≤ ((tensorNC n X Z) 0).rank := by
      have hcond : -(n : Int) ≤ 0 ∧ 0 ≤ (n : Int) := by omega
      simp only [tensorNC, if_pos hcond]
      have hmem : (n : Int) ∈ (finRangeInt n).filter
          (fun i => decide (-(n : Int) ≤ 0 - i ∧ 0 - i ≤ (n : Int))) := by
        rw [List.mem_filter]
        refine ⟨mem_finRangeInt_n n, ?_⟩
        simp only [decide_eq_true_eq]
        omega
      have hterm : (FGAb.tensor (X (n : Int)) (Z (0 - (n : Int)))).rank = 1 := by
        have hsub : 0 - (n : Int) = -(n : Int) := by omega
        simp [X, Z, shiftNC, hsub, FGAb.tensor, FGAb.int]
      have hle := foldl_directSum_rank_mem
        (fun i => FGAb.tensor (X i) (Z (0 - i))) _ FGAb.zero (n : Int) hmem
      omega
    have hfull_rank : 1 ≤ ((tensorNC n X (tensorNC n X Z)) (n : Int)).rank := by
      have hcond : -(n : Int) ≤ (n : Int) ∧ (n : Int) ≤ (n : Int) := by omega
      simp only [tensorNC, if_pos hcond]
      have hmem : (n : Int) ∈ (finRangeInt n).filter
          (fun i => decide (-(n : Int) ≤ (n : Int) - i ∧ (n : Int) - i ≤ (n : Int))) := by
        rw [List.mem_filter]
        refine ⟨mem_finRangeInt_n n, ?_⟩
        simp only [decide_eq_true_eq]
        omega
      have hterm : (FGAb.tensor (X (n : Int)) ((tensorNC n X Z) ((n : Int) - (n : Int)))).rank =
          ((tensorNC n X Z) 0).rank := by
        have hsub : (n : Int) - (n : Int) = 0 := by omega
        simp [X, shiftNC, hsub, FGAb.tensor, FGAb.int]
      refine Nat.le_trans (by omega)
        (foldl_directSum_rank_mem
          (fun i => FGAb.tensor (X i) ((tensorNC n X Z) ((n : Int) - i)))
          _ FGAb.zero (n : Int) hmem)
    intro hzero
    have := hzero.1
    omega

end OMA.P_mo_266862

theorem OMA.solution : type_of% @OMA.S_mo_266862.main :=
  ⟨OMA.P_mo_266862.part1a,
   OMA.P_mo_266862.part1b,
   OMA.P_mo_266862.part2,
   OMA.P_mo_266862.part3,
   OMA.P_mo_266862.part4⟩
