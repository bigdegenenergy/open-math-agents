import OMAStatements.S_oeis_a000373

open OMA.S_oeis_a000373

namespace OMA.P_oeis_a000373

-- 1. Field F3 and bridge to ZMod 3
inductive F3 | z0 | z1 | z2 deriving DecidableEq

def F3.add : F3 → F3 → F3
  | .z0, x => x | x, .z0 => x
  | .z1, .z1 => .z2 | .z1, .z2 => .z0
  | .z2, .z1 => .z0 | .z2, .z2 => .z1

def F3.neg : F3 → F3 | .z0 => .z0 | .z1 => .z2 | .z2 => .z1

def F3.mul : F3 → F3 → F3
  | .z0, _ => .z0 | _, .z0 => .z0
  | .z1, x => x | x, .z1 => x
  | .z2, .z2 => .z1

def F3.beq : F3 → F3 → Bool
  | .z0, .z0 | .z1, .z1 | .z2, .z2 => true | _, _ => false

instance : BEq F3 := ⟨F3.beq⟩

def F3.toZMod : F3 → ZMod 3
  | .z0 => 0 | .z1 => 1 | .z2 => 2

@[simp] lemma toZMod_z0 : F3.z0.toZMod = 0 := rfl
@[simp] lemma toZMod_z1 : F3.z1.toZMod = 1 := rfl
@[simp] lemma toZMod_z2 : F3.z2.toZMod = 2 := rfl

lemma toZMod_add (a b : F3) : (F3.add a b).toZMod = a.toZMod + b.toZMod := by
  cases a <;> cases b <;> decide

lemma toZMod_neg (a : F3) : (F3.neg a).toZMod = - a.toZMod := by
  cases a <;> decide

lemma toZMod_mul (a b : F3) : (F3.mul a b).toZMod = a.toZMod * b.toZMod := by
  cases a <;> cases b <;> decide

lemma toZMod_inj {a b : F3} (h : a.toZMod = b.toZMod) : a = b := by
  cases a <;> cases b <;> simp_all <;> revert h <;> decide

lemma F3.beq_iff (a b : F3) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

-- 2. Grassmann algebra G on 21 generators over ZMod 3
abbrev Mono := Finset (Fin 21)
abbrev G := Mono → ZMod 3

def single (s : Mono) (c : ZMod 3) : G := fun t => if t = s then c else 0
def gOne : G := single ∅ 1

lemma single_zero (s : Mono) : single s 0 = 0 := by ext t; simp [single]
lemma single_add (s : Mono) (a b : ZMod 3) : single s (a + b) = single s a + single s b := by
  ext t; by_cases h : t = s <;> simp [single, h]
lemma smul_single (s : Mono) (a b : ZMod 3) : a • single s b = single s (a * b) := by
  ext t; by_cases h : t = s <;> simp [single, h]

def invCount (a b : Mono) : ℕ := ∑ x ∈ a, ∑ y ∈ b, if y < x then 1 else 0
lemma invCount_empty_left (b : Mono) : invCount ∅ b = 0 := by simp [invCount]
lemma invCount_empty_right (a : Mono) : invCount a ∅ = 0 := by simp [invCount]
lemma invCount_union_left {a1 a2 b : Mono} (hd : Disjoint a1 a2) :
    invCount (a1 ∪ a2) b = invCount a1 b + invCount a2 b := by
  simp [invCount, Finset.sum_union hd]
lemma invCount_union_right {a b1 b2 : Mono} (hd : Disjoint b1 b2) :
    invCount a (b1 ∪ b2) = invCount a b1 + invCount a b2 := by
  simp only [invCount]
  calc ∑ x ∈ a, ∑ y ∈ b1 ∪ b2, (if y < x then 1 else 0)
      = ∑ x ∈ a, ((∑ y ∈ b1, if y < x then 1 else 0) + ∑ y ∈ b2, if y < x then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_union hd
    _ = _ := Finset.sum_add_distrib

lemma invCount_add_comm {a b : Mono} (hd : Disjoint a b) :
    invCount a b + invCount b a = a.card * b.card := by
  simp only [invCount]
  rw [Finset.sum_comm (s := b) (t := a), ← Finset.sum_add_distrib]
  have hterm : ∀ x ∈ a, ∑ y ∈ b, ((if y < x then 1 else 0) + if x < y then 1 else 0) = b.card := by
    intro x hx
    calc ∑ y ∈ b, ((if y < x then 1 else 0) + if x < y then 1 else 0)
        = ∑ _y ∈ b, 1 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hne : x ≠ y := fun h => Finset.disjoint_left.mp hd hx (h ▸ hy)
          rcases lt_trichotomy y x with h1 | rfl | h2
          · simp [h1, not_lt.mpr (le_of_lt h1)]
          · exact False.elim (hne rfl)
          · simp [not_lt.mpr (le_of_lt h2), h2]
      _ = b.card := by simp
  calc ∑ x ∈ a, (∑ y ∈ b, (if y < x then 1 else 0) + ∑ y ∈ b, (if x < y then 1 else 0))
      = ∑ x ∈ a, ∑ y ∈ b, ((if y < x then 1 else 0) + if x < y then 1 else 0) :=
        Finset.sum_congr rfl fun x _ => (Finset.sum_add_distrib).symm
    _ = ∑ _x ∈ a, b.card := Finset.sum_congr rfl hterm
    _ = a.card * b.card := by simp

def sgn (a b : Mono) : ZMod 3 := (-1 : ZMod 3) ^ invCount a b
lemma neg_one_sq_zmod : (-1 : ZMod 3) ^ 2 = 1 := by decide
lemma sgn_empty_left (b : Mono) : sgn ∅ b = 1 := by simp [sgn, invCount_empty_left]
lemma sgn_empty_right (a : Mono) : sgn a ∅ = 1 := by simp [sgn, invCount_empty_right]
lemma sgn_union_left {a1 a2 b : Mono} (hd : Disjoint a1 a2) :
    sgn (a1 ∪ a2) b = sgn a1 b * sgn a2 b := by simp [sgn, invCount_union_left hd, pow_add]
lemma sgn_union_right {a b1 b2 : Mono} (hd : Disjoint b1 b2) :
    sgn a (b1 ∪ b2) = sgn a b1 * sgn a b2 := by simp [sgn, invCount_union_right hd, pow_add]
lemma sgn_swap {a b : Mono} (hd : Disjoint a b) :
    sgn a b = (-1 : ZMod 3) ^ (a.card * b.card) * sgn b a := by
  have h1 : (-1 : ZMod 3) ^ (invCount a b + invCount b a) = (-1 : ZMod 3) ^ (a.card * b.card) := by
    rw [invCount_add_comm hd]
  have h2 : sgn b a * sgn b a = 1 := by
    simp only [sgn, ← pow_add, ← two_mul, pow_mul, neg_one_sq_zmod, one_pow]
  calc sgn a b = sgn a b * (sgn b a * sgn b a) := by rw [h2, mul_one]
    _ = (sgn a b * sgn b a) * sgn b a := by ring
    _ = (-1 : ZMod 3) ^ (invCount a b + invCount b a) * sgn b a := by simp [sgn, pow_add]
    _ = (-1 : ZMod 3) ^ (a.card * b.card) * sgn b a := by rw [h1]

def gmul (f g : G) : G := fun s => ∑ t ∈ s.powerset, sgn t (s \ t) * f t * g (s \ t)

lemma gmul_eq_sum (f g : G) (s : Mono) :
    gmul f g s = ∑ a : Mono, ∑ b : Mono, if Disjoint a b ∧ a ∪ b = s then sgn a b * f a * g b else 0 := by
  simp only [gmul]
  have hinner : ∀ a : Mono, (∑ b : Mono, if Disjoint a b ∧ a ∪ b = s then sgn a b * f a * g b else 0) =
      if a ⊆ s then sgn a (s \ a) * f a * g (s \ a) else 0 := by
    intro a
    by_cases has : a ⊆ s
    · rw [if_pos has, Finset.sum_eq_single (s \ a)]
      · simp [disjoint_sdiff_self_right, Finset.union_sdiff_of_subset has]
      · intro b _ hne; rw [if_neg]; intro ⟨hd, hun⟩; apply hne; subst hun
        exact (Finset.union_sdiff_cancel_left hd).symm
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · rw [if_neg has]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg]; intro ⟨_, hun⟩; apply has; rw [← hun]; exact Finset.subset_union_left
  simp_rw [hinner]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a; simp [Finset.mem_powerset]

lemma gmul_add (f g h : G) : gmul f (g + h) = gmul f g + gmul f h := by
  ext s; simp only [gmul, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma add_gmul (f g h : G) : gmul (f + g) h = gmul f h + gmul g h := by
  ext s; simp only [gmul, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
lemma gmul_zero (f : G) : gmul f 0 = 0 := by ext s; simp [gmul]
lemma zero_gmul (f : G) : gmul 0 f = 0 := by ext s; simp [gmul]
lemma gmul_smul (c : ZMod 3) (f g : G) : gmul f (c • g) = c • gmul f g := by
  ext s; simp only [gmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring
lemma smul_gmul (c : ZMod 3) (f g : G) : gmul (c • f) g = c • gmul f g := by
  ext s; simp only [gmul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => by ring
lemma gmul_neg (f g : G) : gmul f (-g) = -gmul f g := by
  have h : -g = (-1 : ZMod 3) • g := by ext s; simp
  rw [h, gmul_smul]; ext s; simp
lemma neg_gmul (f g : G) : gmul (-f) g = -gmul f g := by
  have h : -f = (-1 : ZMod 3) • f := by ext s; simp
  rw [h, smul_gmul]; ext s; simp
lemma gmul_sub (f g h : G) : gmul f (g - h) = gmul f g - gmul f h := by
  rw [sub_eq_add_neg, gmul_add, gmul_neg, sub_eq_add_neg]
lemma sub_gmul (f g h : G) : gmul (f - g) h = gmul f h - gmul g h := by
  rw [sub_eq_add_neg, add_gmul, neg_gmul, sub_eq_add_neg]

lemma gmul_one_left (f : G) : gmul gOne f = f := by
  ext s; rw [gmul_eq_sum, Finset.sum_eq_single ∅]
  · simp [gOne, single, sgn_empty_left]
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_; simp [gOne, single, ha]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma gmul_one_right (f : G) : gmul f gOne = f := by
  ext s; rw [gmul_eq_sum]
  calc ∑ a : Mono, ∑ b : Mono, (if Disjoint a b ∧ a ∪ b = s then sgn a b * f a * gOne b else 0)
      = ∑ a : Mono, (if Disjoint a ∅ ∧ a ∪ ∅ = s then sgn a ∅ * f a * gOne ∅ else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single ∅]
        · intro b _ hb; simp [gOne, single, hb]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    _ = f s := by
      rw [Finset.sum_eq_single s]
      · simp [gOne, single, sgn_empty_right]
      · intro a _ ha; simp [ha]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma gmul_single (a b : Mono) (x y : ZMod 3) :
    gmul (single a x) (single b y) = if Disjoint a b then single (a ∪ b) (sgn a b * x * y) else 0 := by
  ext s; rw [gmul_eq_sum, Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · by_cases hd : Disjoint a b
      · rw [if_pos hd]; by_cases hs : s = a ∪ b
        · subst hs; simp [single, hd]
        · simp [single, hs, Ne.symm hs]
      · rw [if_neg hd]; simp [single, hd]
    · intro b' _ hb'; simp [single, hb']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => ?_; simp [single, ha']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

lemma gmul_assoc (f g h : G) : gmul (gmul f g) h = gmul f (gmul g h) := by
  ext s; simp only [gmul_eq_sum]
  have hL : (∑ ab : Mono, ∑ c : Mono, if Disjoint ab c ∧ ab ∪ c = s then
      sgn ab c * (∑ a : Mono, ∑ b : Mono, if Disjoint a b ∧ a ∪ b = ab then sgn a b * f a * g b else 0) * h c else 0) =
      ∑ a : Mono, ∑ b : Mono, ∑ c : Mono,
        if Disjoint a b ∧ Disjoint b c ∧ Disjoint a c ∧ (a ∪ b) ∪ c = s then
          sgn (a ∪ b) c * sgn a b * f a * g b * h c else 0 := by
    have step1 : ∀ ab c : Mono,
        (if Disjoint ab c ∧ ab ∪ c = s then
          sgn ab c * (∑ a : Mono, ∑ b : Mono, if Disjoint a b ∧ a ∪ b = ab then sgn a b * f a * g b else 0) * h c else 0) =
        ∑ a : Mono, ∑ b : Mono,
          if Disjoint a b ∧ a ∪ b = ab ∧ Disjoint ab c ∧ ab ∪ c = s then
            sgn ab c * sgn a b * f a * g b * h c else 0 := by
      intro ab c; by_cases hc : Disjoint ab c ∧ ab ∪ c = s
      · rw [if_pos hc, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : Disjoint a b ∧ a ∪ b = ab
        · rw [if_pos hab, if_pos ⟨hab.1, hab.2, hc.1, hc.2⟩]; ring
        · rw [if_neg hab, if_neg (fun h' => hab ⟨h'.1, h'.2.1⟩)]; ring
      · rw [if_neg hc]; symm
        exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
          by rw [if_neg (fun h' => hc ⟨h'.2.2.1, h'.2.2.2⟩)]
    simp_rw [step1]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    calc ∑ c : Mono, ∑ ab : Mono, ∑ a : Mono, ∑ b : Mono,
          (if Disjoint a b ∧ a ∪ b = ab ∧ Disjoint ab c ∧ ab ∪ c = s then sgn ab c * sgn a b * f a * g b * h c else 0)
        = ∑ c : Mono, ∑ a : Mono, ∑ b : Mono, ∑ ab : Mono,
          (if Disjoint a b ∧ a ∪ b = ab ∧ Disjoint ab c ∧ ab ∪ c = s then sgn ab c * sgn a b * f a * g b * h c else 0) := by
          refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Mono, ∑ b : Mono, ∑ c : Mono, ∑ ab : Mono,
          (if Disjoint a b ∧ a ∪ b = ab ∧ Disjoint ab c ∧ ab ∪ c = s then sgn ab c * sgn a b * f a * g b * h c else 0) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ a : Mono, ∑ b : Mono, ∑ c : Mono,
          if Disjoint a b ∧ Disjoint b c ∧ Disjoint a c ∧ (a ∪ b) ∪ c = s then
            sgn (a ∪ b) c * sgn a b * f a * g b * h c else 0 := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single (a ∪ b)]
          · have hcond : ∀ p q : Prop, (Disjoint a b ∧ a ∪ b = a ∪ b ∧ Disjoint (a ∪ b) c ∧ (a ∪ b) ∪ c = s) ↔
                (Disjoint a b ∧ Disjoint b c ∧ Disjoint a c ∧ (a ∪ b) ∪ c = s) := by
              intro _ _; rw [Finset.disjoint_union_left]; tauto
            by_cases h1 : Disjoint a b ∧ Disjoint b c ∧ Disjoint a c ∧ (a ∪ b) ∪ c = s
            · have h2 : Disjoint a b ∧ a ∪ b = a ∪ b ∧ Disjoint (a ∪ b) c ∧ (a ∪ b) ∪ c = s := (hcond True True).mpr h1
              rw [if_pos h2, if_pos h1]
            · have h2 : ¬(Disjoint a b ∧ a ∪ b = a ∪ b ∧ Disjoint (a ∪ b) c ∧ (a ∪ b) ∪ c = s) :=
                fun h => h1 ((hcond True True).mp h)
              rw [if_neg h2, if_neg h1]
          · intro ab _ hab; rw [if_neg]; intro h'; exact hab h'.2.1.symm
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hR : (∑ a : Mono, ∑ bc : Mono, if Disjoint a bc ∧ a ∪ bc = s then
      sgn a bc * f a * (∑ b : Mono, ∑ c : Mono, if Disjoint b c ∧ b ∪ c = bc then sgn b c * g b * h c else 0) else 0) =
      ∑ a : Mono, ∑ b : Mono, ∑ c : Mono,
        if Disjoint a b ∧ Disjoint b c ∧ Disjoint a c ∧ (a ∪ b) ∪ c = s then
          sgn a (b ∪ c) * sgn b c * f a * g b * h c else 0 := by
    have step1 : ∀ a bc : Mono,
        (if Disjoint a bc ∧ a ∪ bc = s then
          sgn a bc * f a * (∑ b : Mono, ∑ c : Mono, if Disjoint b c ∧ b ∪ c = bc then sgn b c * g b * h c else 0) else 0) =
        ∑ b : Mono, ∑ c : Mono,
          if Disjoint b c ∧ b ∪ c = bc ∧ Disjoint a bc ∧ a ∪ bc = s then
            sgn a bc * sgn b c * f a * g b * h c else 0 := by
      intro a bc; by_cases ha : Disjoint a bc ∧ a ∪ bc = s
      · rw [if_pos ha, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hbc : Disjoint b c ∧ b ∪ c = bc
        · rw [if_pos hbc, if_pos ⟨hbc.1, hbc.2, ha.1, ha.2⟩]; ring
        · rw [if_neg hbc, if_neg (fun h' => hbc ⟨h'.1, h'.2.1⟩)]; ring
      · rw [if_neg ha]; symm
        exact Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          by rw [if_neg (fun h' => ha ⟨h'.2.2.1, h'.2.2.2⟩)]
    simp_rw [step1]
    refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_comm]
    calc ∑ b : Mono, ∑ bc : Mono, ∑ c : Mono,
          (if Disjoint b c ∧ b ∪ c = bc ∧ Disjoint a bc ∧ a ∪ bc = s then sgn a bc * sgn b c * f a * g b * h c else 0)
        = ∑ b : Mono, ∑ c : Mono, ∑ bc : Mono,
          (if Disjoint b c ∧ b ∪ c = bc ∧ Disjoint a bc ∧ a ∪ bc = s then sgn a bc * sgn b c * f a * g b * h c else 0) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_comm
      _ = ∑ b : Mono, ∑ c : Mono,
          if Disjoint a b ∧ Disjoint b c ∧ Disjoint a c ∧ (a ∪ b) ∪ c = s then
            sgn a (b ∪ c) * sgn b c * f a * g b * h c else 0 := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single (b ∪ c)]
          · have hcond : (Disjoint b c ∧ b ∪ c = b ∪ c ∧ Disjoint a (b ∪ c) ∧ a ∪ (b ∪ c) = s) ↔
                (Disjoint a b ∧ Disjoint b c ∧ Disjoint a c ∧ (a ∪ b) ∪ c = s) := by
              rw [Finset.disjoint_union_right, ← Finset.union_assoc]
              exact ⟨fun ⟨hbc, _, ⟨hab, hac⟩, hs⟩ => ⟨hab, hbc, hac, hs⟩,
                     fun ⟨hab, hbc, hac, hs⟩ => ⟨hbc, rfl, ⟨hab, hac⟩, hs⟩⟩
            by_cases h1 : Disjoint a b ∧ Disjoint b c ∧ Disjoint a c ∧ (a ∪ b) ∪ c = s
            · have h2 : Disjoint b c ∧ b ∪ c = b ∪ c ∧ Disjoint a (b ∪ c) ∧ a ∪ (b ∪ c) = s := hcond.mpr h1
              rw [if_pos h2, if_pos h1]
            · have h2 : ¬(Disjoint b c ∧ b ∪ c = b ∪ c ∧ Disjoint a (b ∪ c) ∧ a ∪ (b ∪ c) = s) :=
                fun h => h1 (hcond.mp h)
              rw [if_neg h2, if_neg h1]
          · intro bc _ hbc; rw [if_neg]; intro h'; exact hbc h'.2.1.symm
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hL, hR]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : Disjoint a b ∧ Disjoint b c ∧ Disjoint a c ∧ (a ∪ b) ∪ c = s
  · rw [if_pos hc, if_pos hc]; rcases hc with ⟨hab, hbc, _, _⟩
    rw [sgn_union_left hab, sgn_union_right hbc]; ring
  · rw [if_neg hc, if_neg hc]

def evenPart (f : G) : G := fun s => if s.card % 2 = 0 then f s else 0
def oddPart (f : G) : G := fun s => if s.card % 2 = 1 then f s else 0

lemma evenPart_add_oddPart (f : G) : evenPart f + oddPart f = f := by
  ext s; simp only [Pi.add_apply, evenPart, oddPart]
  rcases Nat.mod_two_eq_zero_or_one s.card with h | h <;> simp [h]
lemma evenPart_eq_self {f : G} (hf : ∀ s, s.card % 2 ≠ 0 → f s = 0) : evenPart f = f := by
  ext s; simp only [evenPart]; split_ifs with h; rfl; exact (hf s h).symm
lemma oddPart_eq_self {f : G} (hf : ∀ s, s.card % 2 ≠ 1 → f s = 0) : oddPart f = f := by
  ext s; simp only [oddPart]; split_ifs with h; rfl; exact (hf s h).symm
lemma evenPart_spec (f : G) : ∀ s, s.card % 2 ≠ 0 → evenPart f s = 0 := fun s hs => by simp [evenPart, hs]
lemma oddPart_spec (f : G) : ∀ s, s.card % 2 ≠ 1 → oddPart f s = 0 := fun s hs => by simp [oddPart, hs]
lemma evenPart_add (f g : G) : evenPart (f + g) = evenPart f + evenPart g := by
  ext s; simp only [evenPart, Pi.add_apply]; split_ifs <;> simp
lemma oddPart_add (f g : G) : oddPart (f + g) = oddPart f + oddPart g := by
  ext s; simp only [oddPart, Pi.add_apply]; split_ifs <;> simp

lemma gmul_even_comm {f : G} (hf : ∀ s, s.card % 2 ≠ 0 → f s = 0) (g : G) : gmul f g = gmul g f := by
  ext s; simp only [gmul_eq_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : Disjoint a b ∧ a ∪ b = s
  · have hc' : Disjoint b a ∧ b ∪ a = s := ⟨hc.1.symm, by rw [Finset.union_comm, hc.2]⟩
    rw [if_pos hc, if_pos hc']
    by_cases ha : a.card % 2 = 0
    · have hsgn : sgn a b = sgn b a := by
        rw [sgn_swap hc.1]; rcases Nat.even_iff.mpr ha with ⟨k, hk⟩
        rw [hk, ← two_mul, mul_assoc, pow_mul, neg_one_sq_zmod, one_pow, one_mul]
      rw [hsgn]; ring
    · simp [hf a ha]
  · have hc' : ¬(Disjoint b a ∧ b ∪ a = s) := fun ⟨h1, h2⟩ => hc ⟨h1.symm, by rw [Finset.union_comm, h2]⟩
    rw [if_neg hc, if_neg hc']

lemma gmul_odd_anticomm {f g : G} (hf : ∀ s, s.card % 2 ≠ 1 → f s = 0)
    (hg : ∀ s, s.card % 2 ≠ 1 → g s = 0) : gmul f g = -gmul g f := by
  apply eq_neg_of_add_eq_zero_left
  ext s
  simp only [Pi.add_apply, Pi.zero_apply, gmul_eq_sum]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hc : Disjoint a b ∧ a ∪ b = s
  · have hc' : Disjoint b a ∧ b ∪ a = s := ⟨hc.1.symm, by rw [Finset.union_comm, hc.2]⟩
    rw [if_pos hc, if_pos hc']
    by_cases ha : a.card % 2 = 1
    · by_cases hb : b.card % 2 = 1
      · have hsgn : sgn a b = -sgn b a := by
          rw [sgn_swap hc.1]; have hodd : (a.card * b.card) % 2 = 1 := by simp [Nat.mul_mod, ha, hb]
          rw [← Nat.div_add_mod (a.card * b.card) 2, hodd, pow_add, pow_mul, neg_one_sq_zmod, one_pow]
          ring
        rw [hsgn]; ring
      · simp [hg b hb]
    · simp [hf a ha]
  · have hc' : ¬(Disjoint b a ∧ b ∪ a = s) := fun ⟨h1, h2⟩ => hc ⟨h1.symm, by rw [Finset.union_comm, h2]⟩
    rw [if_neg hc, if_neg hc', add_zero]

lemma gmul_odd_self {f : G} (hf : ∀ s, s.card % 2 ≠ 1 → f s = 0) : gmul f f = 0 := by
  have h := gmul_odd_anticomm hf hf
  ext s; have hs := congr_fun h s; simp only [Pi.neg_apply] at hs
  have h2 : (2 : ZMod 3) * gmul f f s = 0 := by
    calc (2 : ZMod 3) * gmul f f s = gmul f f s + gmul f f s := by ring
      _ = gmul f f s + (-gmul f f s) := by conv_lhs => rhs; rw [hs]
      _ = 0 := add_neg_cancel _
  have h1 : (4 : ZMod 3) = 1 := by decide
  calc gmul f f s = (4 : ZMod 3) * gmul f f s := by rw [h1, one_mul]
    _ = 2 * ((2 : ZMod 3) * gmul f f s) := by ring
    _ = 0 := by rw [h2, mul_zero]

lemma gmul_parity_even_even {f g : G} (hf : ∀ s, s.card % 2 ≠ 0 → f s = 0)
    (hg : ∀ s, s.card % 2 ≠ 0 → g s = 0) : ∀ s, s.card % 2 ≠ 0 → gmul f g s = 0 := by
  intro s hs; rw [gmul_eq_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hc
  · by_cases ha : a.card % 2 = 0
    · by_cases hb : b.card % 2 = 0
      · exfalso; apply hs; rw [← hc.2, Finset.card_union_of_disjoint hc.1]; omega
      · simp [hg b hb]
    · simp [hf a ha]
  · rfl

lemma gmul_parity_odd_odd {f g : G} (hf : ∀ s, s.card % 2 ≠ 1 → f s = 0)
    (hg : ∀ s, s.card % 2 ≠ 1 → g s = 0) : ∀ s, s.card % 2 ≠ 0 → gmul f g s = 0 := by
  intro s hs; rw [gmul_eq_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hc
  · by_cases ha : a.card % 2 = 1
    · by_cases hb : b.card % 2 = 1
      · exfalso; apply hs; rw [← hc.2, Finset.card_union_of_disjoint hc.1]; omega
      · simp [hg b hb]
    · simp [hf a ha]
  · rfl

lemma gmul_parity_even_odd {f g : G} (hf : ∀ s, s.card % 2 ≠ 0 → f s = 0)
    (hg : ∀ s, s.card % 2 ≠ 1 → g s = 0) : ∀ s, s.card % 2 ≠ 1 → gmul f g s = 0 := by
  intro s hs; rw [gmul_eq_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  split_ifs with hc
  · by_cases ha : a.card % 2 = 0
    · by_cases hb : b.card % 2 = 1
      · exfalso; apply hs; rw [← hc.2, Finset.card_union_of_disjoint hc.1]; omega
      · simp [hg b hb]
    · simp [hf a ha]
  · rfl

lemma gmul_parity_odd_even {f g : G} (hf : ∀ s, s.card % 2 ≠ 1 → f s = 0)
    (hg : ∀ s, s.card % 2 ≠ 0 → g s = 0) : ∀ s, s.card % 2 ≠ 1 → gmul f g s = 0 := by
  intro s hs; rw [← gmul_even_comm hg f]; exact gmul_parity_even_odd hg hf s hs

def dFin (i : Fin 21) : Option (Fin 21) :=
  if h : i.val + 7 < 21 then some ⟨i.val + 7, h⟩ else none

def derivMonoG (s : Mono) : G :=
  ∑ i ∈ s, match dFin i with
  | none => 0
  | some j =>
    if j ∈ s.erase i then 0
    else ((-1 : ZMod 3) ^ ((s.filter (· < i)).card + ((s.erase i).filter (· < j)).card)) •
      single (insert j (s.erase i)) 1

def deriv (f : G) : G := ∑ s : Mono, f s • derivMonoG s

lemma deriv_single (s : Mono) (c : ZMod 3) : deriv (single s c) = c • derivMonoG s := by
  simp only [deriv]; rw [Finset.sum_eq_single s]
  · simp [single]
  · intro t _ ht; simp [single, ht]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma deriv_add (f g : G) : deriv (f + g) = deriv f + deriv g := by
  simp only [deriv, Pi.add_apply, add_smul, Finset.sum_add_distrib]
lemma deriv_smul (c : ZMod 3) (f : G) : deriv (c • f) = c • deriv f := by
  simp only [deriv, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
lemma deriv_zero : deriv 0 = 0 := by simp [deriv]
lemma deriv_gOne : deriv gOne = 0 := by simp [gOne, deriv_single, derivMonoG]

lemma deriv_parity_even {f : G} (hf : ∀ s, s.card % 2 ≠ 0 → f s = 0) :
    ∀ s, s.card % 2 ≠ 0 → deriv f s = 0 := by
  intro t ht; simp only [deriv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s.card % 2 = 0
  · suffices h : derivMonoG s t = 0 by simp [h]
    simp only [derivMonoG, Finset.sum_apply]; refine Finset.sum_eq_zero fun i hi => ?_
    cases hd : dFin i with
    | none => simp
    | some j =>
      simp only []; split_ifs with hj
      · simp
      · simp only [Pi.smul_apply, smul_eq_mul, single]; split_ifs with hts
        · exfalso; apply ht; rw [hts, Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hi]
          have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩; omega
        · simp
  · simp [hf s hs]

lemma deriv_parity_odd {f : G} (hf : ∀ s, s.card % 2 ≠ 1 → f s = 0) :
    ∀ s, s.card % 2 ≠ 1 → deriv f s = 0 := by
  intro t ht; simp only [deriv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s.card % 2 = 1
  · suffices h : derivMonoG s t = 0 by simp [h]
    simp only [derivMonoG, Finset.sum_apply]; refine Finset.sum_eq_zero fun i hi => ?_
    cases hd : dFin i with
    | none => simp
    | some j =>
      simp only []; split_ifs with hj
      · simp
      · simp only [Pi.smul_apply, smul_eq_mul, single]; split_ifs with hts
        · exfalso; apply ht; rw [hts, Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hi]
          have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩; omega
        · simp
  · simp [hf s hs]

def eFin (x : Fin 21) : G := single {x} 1

lemma invCount_singleton_left (x : Fin 21) (s : Mono) :
    invCount {x} s = (s.filter (· < x)).card := by
  simp only [invCount, Finset.sum_singleton, Finset.card_filter]

lemma deriv_eFin (x : Fin 21) :
    deriv (eFin x) = match dFin x with | none => 0 | some j => eFin j := by
  simp only [eFin, deriv_single, derivMonoG, Finset.sum_singleton, one_smul]
  cases hd : dFin x with
  | none => simp
  | some j =>
    have h1 : (({x} : Mono).erase x) = ∅ := by simp
    have h2 : (({x} : Mono).filter (· < x)).card = 0 := by simp
    simp [h1, h2]

lemma neg_one_pow_eq_iff (a b : ℕ) :
    (-1 : ZMod 3) ^ a = (-1 : ZMod 3) ^ b ↔ a % 2 = b % 2 := by
  have hmod : ∀ n : ℕ, (-1 : ZMod 3) ^ n = (-1 : ZMod 3) ^ (n % 2) := by
    intro n; conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, neg_one_sq_zmod, one_pow, one_mul]
  rw [hmod a, hmod b]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb] <;> decide

lemma neg_one_pow_add_eq_zero_iff (a b : ℕ) :
    (-1 : ZMod 3) ^ a + (-1 : ZMod 3) ^ b = 0 ↔ a % 2 ≠ b % 2 := by
  have hmod : ∀ n : ℕ, (-1 : ZMod 3) ^ n = (-1 : ZMod 3) ^ (n % 2) := by
    intro n; conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul, neg_one_sq_zmod, one_pow, one_mul]
  rw [hmod a, hmod b]
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb] <;> decide

lemma filter_lt_insert {x i : Fin 21} {s : Mono} (hx : x ∉ s) :
    ((insert x s).filter (· < i)).card = (s.filter (· < i)).card + if x < i then 1 else 0 := by
  rw [Finset.filter_insert]
  split_ifs with hxi
  · rw [Finset.card_insert_of_notMem (by simp [hx])]
  · rfl

lemma filter_lt_erase {x i : Fin 21} {s : Mono} (hx : x ∈ s) (hlt : x < i) :
    (s.filter (· < i)).card = ((s.erase x).filter (· < i)).card + 1 := by
  have h : s.filter (· < i) = insert x ((s.erase x).filter (· < i)) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hy, hyi⟩; by_cases hxy : y = x
      · exact Or.inl hxy
      · exact Or.inr ⟨⟨hxy, hy⟩, hyi⟩
    · rintro (rfl | ⟨⟨_, hy⟩, hyi⟩)
      · exact ⟨hx, hlt⟩
      · exact ⟨hy, hyi⟩
  rw [h, Finset.card_insert_of_notMem (by simp)]

lemma filter_lt_erase_self (x : Fin 21) (s : Mono) :
    ((s.erase x).filter (· < x)).card = (s.filter (· < x)).card := by
  congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨ne_of_lt h2, h1⟩, h2⟩⟩

lemma gmul_sum_right {ι : Type} (f : G) (t : Finset ι) (F : ι → G) :
    gmul f (∑ a ∈ t, F a) = ∑ a ∈ t, gmul f (F a) := by
  classical
  induction t using Finset.induction with
  | empty => simp [gmul_zero]
  | @insert a t ha ih => simp [Finset.sum_insert ha, gmul_add, ih]

lemma gmul_sum_left {ι : Type} (t : Finset ι) (F : ι → G) (g : G) :
    gmul (∑ a ∈ t, F a) g = ∑ a ∈ t, gmul (F a) g := by
  classical
  induction t using Finset.induction with
  | empty => simp [zero_gmul]
  | @insert a t ha ih => simp [Finset.sum_insert ha, add_gmul, ih]

lemma deriv_sum {ι : Type} (t : Finset ι) (F : ι → G) :
    deriv (∑ a ∈ t, F a) = ∑ a ∈ t, deriv (F a) := by
  classical
  induction t using Finset.induction with
  | empty => simp [deriv_zero]
  | @insert a t ha ih => simp [Finset.sum_insert ha, deriv_add, ih]

lemma deriv_eFin_gmul_single (x : Fin 21) (s : Mono) :
    deriv (gmul (eFin x) (single s 1)) =
      gmul (deriv (eFin x)) (single s 1) + gmul (eFin x) (deriv (single s 1)) := by
  by_cases hxs : x ∈ s
  · have hL : deriv (gmul (eFin x) (single s 1)) = 0 := by
      simp [eFin, gmul_single, hxs, deriv_zero]
    rw [hL]; symm
    have hR2 : gmul (eFin x) (deriv (single s 1)) =
        match dFin x with
        | none => 0
        | some j =>
          if j ∈ s.erase x then 0
          else ((-1 : ZMod 3) ^ ((s.filter (· < x)).card + ((s.erase x).filter (· < j)).card)) •
            gmul (eFin x) (single (insert j (s.erase x)) 1) := by
      rw [deriv_single, one_smul, derivMonoG, gmul_sum_right]
      rw [Finset.sum_eq_single x]
      · cases dFin x with
        | none => simp [gmul_zero]
        | some j => by_cases hj : j ∈ s.erase x <;> simp [hj, gmul_zero, gmul_smul]
      · intro i hi hix
        cases hdi : dFin i with
        | none => simp [gmul_zero]
        | some j =>
          simp only []; split_ifs with hj
          · simp [gmul_zero]
          · rw [gmul_smul]
            have hmem : x ∈ insert j (s.erase i) :=
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hix.symm, hxs⟩)
            simp [eFin, gmul_single, hmem]
      · intro hm; exact False.elim (hm hxs)
    rw [hR2, deriv_eFin]
    cases hdx : dFin x with
    | none => simp [zero_gmul]
    | some j =>
      have hjne : j ≠ x := by
        simp only [dFin] at hdx; split_ifs at hdx with hlt
        cases hdx; intro heq; have := congrArg Fin.val heq; simp at this
      have hxltj : x < j := by
        simp only [dFin] at hdx; split_ifs at hdx with hlt
        cases hdx; exact Nat.lt_add_of_pos_right (by omega)
      have hjmem : j ∈ s.erase x ↔ j ∈ s := by simp [Finset.mem_erase, hjne]
      by_cases hjs : j ∈ s
      · have hjs' : j ∈ s.erase x := hjmem.mpr hjs
        simp [eFin, gmul_single, hjs, hjs']
      · have hjs' : j ∉ s.erase x := fun h => hjs (hjmem.mp h)
        simp only [if_neg hjs']
        have hdj : Disjoint ({j} : Mono) s := by simp [hjs]
        have hdx' : Disjoint ({x} : Mono) (insert j (s.erase x)) := by
          simp [Finset.disjoint_singleton_left, hjne.symm]
        simp only [eFin, gmul_single, if_pos hdj, if_pos hdx', smul_single]
        have hins : insert x (insert j (s.erase x)) = insert j s := by
          ext y; simp [Finset.mem_erase]; by_cases hy : y = x <;> simp [hy, hxs]
        rw [Finset.singleton_union, Finset.singleton_union, hins]
        have hsum : sgn {j} s * 1 * 1 +
            ((-1 : ZMod 3) ^ ((s.filter (· < x)).card + ((s.erase x).filter (· < j)).card)) *
              (sgn {x} (insert j (s.erase x)) * 1 * 1) = 0 := by
          simp only [mul_one, sgn, invCount_singleton_left, ← pow_add]
          rw [neg_one_pow_add_eq_zero_iff]
          rw [filter_lt_insert (by simp [hjs']), if_neg (not_lt.mpr (le_of_lt hxltj)), add_zero,
              filter_lt_erase_self, filter_lt_erase hxs hxltj]
          omega
        ext t; by_cases ht : t = insert j s
        · simp only [single, ht, ↓reduceIte, Pi.add_apply, Pi.zero_apply]
          simpa only [mul_one] using hsum
        · simp [single, ht]
  · have hds : Disjoint ({x} : Mono) s := by simp [hxs]
    have hgL : gmul (eFin x) (single s 1) = sgn {x} s • single (insert x s) 1 := by
      simp [eFin, gmul_single, hxs, Finset.singleton_union, smul_single]
    rw [hgL, deriv_smul, deriv_single, one_smul, derivMonoG, Finset.sum_insert hxs]
    rw [deriv_single, one_smul, derivMonoG, gmul_sum_right, deriv_eFin, smul_add, Finset.smul_sum]
    have hhead : sgn {x} s • (match dFin x with
        | none => (0 : G)
        | some j => if j ∈ (insert x s).erase x then 0
          else ((-1 : ZMod 3) ^ (((insert x s).filter (· < x)).card + (((insert x s).erase x).filter (· < j)).card)) •
            single (insert j ((insert x s).erase x)) 1) =
        gmul (match dFin x with | none => 0 | some j => eFin j) (single s 1) := by
      cases hdx : dFin x with
      | none => simp [zero_gmul]
      | some j =>
        rw [Finset.erase_insert hxs]
        by_cases hjs : j ∈ s
        · have hnd : ¬Disjoint ({j} : Mono) s := by simp [hjs]
          simp [eFin, gmul_single, hnd, hjs]
        · have hdj : Disjoint ({j} : Mono) s := by simp [hjs]
          simp only [if_neg hjs, eFin, gmul_single, if_pos hdj, Finset.singleton_union, smul_single]
          rw [filter_lt_insert hxs, if_neg (lt_irrefl x), add_zero]
          simp only [sgn, invCount_singleton_left, mul_one]
          congr 1
          calc (-1 : ZMod 3) ^ (s.filter (· < x)).card * (-1 : ZMod 3) ^ ((s.filter (· < x)).card + (s.filter (· < j)).card)
              = ((-1 : ZMod 3) ^ (s.filter (· < x)).card * (-1 : ZMod 3) ^ (s.filter (· < x)).card) * (-1 : ZMod 3) ^ (s.filter (· < j)).card := by ring
            _ = (-1 : ZMod 3) ^ (2 * (s.filter (· < x)).card) * (-1 : ZMod 3) ^ (s.filter (· < j)).card := by rw [two_mul, pow_add]
            _ = (-1 : ZMod 3) ^ (s.filter (· < j)).card := by rw [pow_mul, neg_one_sq_zmod, one_pow, one_mul]
    rw [hhead]; congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hxi : x ≠ i := fun h => hxs (h ▸ hi)
    have herase : (insert x s).erase i = insert x (s.erase i) := Finset.erase_insert_of_ne hxi
    cases hdi : dFin i with
    | none => simp [gmul_zero]
    | some j =>
      simp only []; rw [herase]
      by_cases hjx : j = x
      · subst hjx
        have hmem1 : j ∈ insert j (s.erase i) := Finset.mem_insert_self _ _
        by_cases hjs : j ∈ s.erase i
        · simp [hmem1, hjs, gmul_zero]
        · have hnd : ¬Disjoint ({j} : Mono) (insert j (s.erase i)) := by simp
          simp [hmem1, hjs, gmul_smul, eFin, gmul_single, hnd]
      · have hjmem : j ∈ insert x (s.erase i) ↔ j ∈ s.erase i := by simp [hjx]
        by_cases hjs : j ∈ s.erase i
        · simp [hjmem.mpr hjs, hjs, gmul_zero]
        · have hjmem' : j ∉ insert x (s.erase i) := fun h => hjs (hjmem.mp h)
          have hdxj : Disjoint ({x} : Mono) (insert j (s.erase i)) := by
            simp [Finset.disjoint_singleton_left, hxs, Ne.symm hjx]
          rw [if_neg hjmem', if_neg hjs, gmul_smul, eFin, gmul_single, if_pos hdxj]
          have hins : insert j (insert x (s.erase i)) = {x} ∪ insert j (s.erase i) := by
            rw [Finset.singleton_union, Finset.insert_comm]
          rw [hins]; simp only [smul_single, mul_one]; congr 1
          simp only [sgn, invCount_singleton_left, mul_one]
          rw [← pow_add, ← pow_add, neg_one_pow_eq_iff]
          rw [filter_lt_insert hxs, filter_lt_insert (by simp [hxs]), filter_lt_insert (by simp [hjs])]
          by_cases hix : i < x
          · have hxi' : ¬(x < i) := not_lt.mpr (le_of_lt hix)
            rw [filter_lt_erase hi hix]
            by_cases hjx' : j < x
            · have hxj' : ¬(x < j) := not_lt.mpr (le_of_lt hjx')
              simp [hix, hxi', hjx', hxj']; omega
            · have hxj' : x < j := lt_of_le_of_ne (not_lt.mp hjx') (Ne.symm hjx)
              simp [hix, hxi', hjx', hxj']; omega
          · have hxi' : x < i := lt_of_le_of_ne (not_lt.mp hix) hxi
            have heq : (s.filter (· < x)).card = ((s.erase i).filter (· < x)).card := by
              congr 1; ext y; simp [Finset.mem_erase]; intro hy _ heq; subst heq; exact hix hy
            rw [heq]
            by_cases hjx' : j < x
            · have hxj' : ¬(x < j) := not_lt.mpr (le_of_lt hjx')
              simp [hix, hxi', hjx', hxj']; omega
            · have hxj' : x < j := lt_of_le_of_ne (not_lt.mp hjx') (Ne.symm hjx)
              simp [hix, hxi', hjx', hxj']; omega

lemma eq_sum_single (f : G) : f = ∑ s : Mono, f s • single s 1 := by
  ext t; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, single]
  rw [Finset.sum_eq_single t]
  · simp
  · intro s _ hst; simp [Ne.symm hst]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma deriv_eFin_gmul (x : Fin 21) (g : G) :
    deriv (gmul (eFin x) g) = gmul (deriv (eFin x)) g + gmul (eFin x) (deriv g) := by
  conv_lhs => rw [eq_sum_single g]
  conv_rhs => rw [eq_sum_single g]
  rw [gmul_sum_right, deriv_sum, deriv_sum, gmul_sum_right, gmul_sum_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [gmul_smul, deriv_smul, gmul_smul, deriv_smul, gmul_smul, deriv_eFin_gmul_single, smul_add]

lemma deriv_single_gmul (s : Mono) (g : G) :
    deriv (gmul (single s 1) g) = gmul (deriv (single s 1)) g + gmul (single s 1) (deriv g) := by
  induction s using Finset.induction with
  | empty =>
    have h1 : single (∅ : Mono) 1 = gOne := rfl
    rw [h1, gmul_one_left, gmul_one_left, deriv_gOne, zero_gmul, zero_add]
  | @insert x s hxs ih =>
    have hdx : Disjoint ({x} : Mono) s := by simp [hxs]
    have hg : gmul (eFin x) (single s 1) = sgn {x} s • single (insert x s) 1 := by
      rw [eFin, gmul_single, if_pos hdx, Finset.singleton_union]; ext t; simp [single]
    have hsq : sgn {x} s * sgn {x} s = (1 : ZMod 3) := by
      simp only [sgn]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hs_eq : single (insert x s) 1 = sgn {x} s • gmul (eFin x) (single s 1) := by
      rw [hg, smul_smul, hsq, one_smul]
    have hmain : deriv (gmul (gmul (eFin x) (single s 1)) g) =
        gmul (deriv (gmul (eFin x) (single s 1))) g + gmul (gmul (eFin x) (single s 1)) (deriv g) := by
      rw [gmul_assoc, deriv_eFin_gmul, ih, deriv_eFin_gmul, add_gmul, gmul_add]
      rw [gmul_assoc (deriv (eFin x)), gmul_assoc (eFin x) (deriv (single s 1)), gmul_assoc (eFin x) (single s 1)]
      ext t; simp only [Pi.add_apply]; ring
    rw [hs_eq, smul_gmul, deriv_smul, hmain, deriv_smul, smul_gmul, smul_gmul, smul_add]

lemma deriv_gmul (f g : G) : deriv (gmul f g) = gmul (deriv f) g + gmul f (deriv g) := by
  conv_lhs => rw [eq_sum_single f]
  conv_rhs => rw [eq_sum_single f]
  rw [gmul_sum_left, deriv_sum, deriv_sum, gmul_sum_left, gmul_sum_left, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_gmul, deriv_smul, deriv_smul, smul_gmul, smul_gmul, deriv_single_gmul s g, smul_add]

-- 4. Shestakov product and CML
def smul (f g : G) : G :=
  gmul (evenPart f) g + gmul (oddPart f) (evenPart g) +
    (gmul (oddPart f) (deriv (oddPart g)) - gmul (deriv (oddPart f)) (oddPart g))

lemma smul_add (f g h : G) : smul f (g + h) = smul f g + smul f h := by
  simp only [smul, evenPart_add, oddPart_add, deriv_add, gmul_add]; abel
lemma add_smul (f g h : G) : smul (f + g) h = smul f h + smul g h := by
  simp only [smul, evenPart_add, oddPart_add, deriv_add, add_gmul]; abel
lemma smul_smul_left (c : ZMod 3) (f g : G) : smul (c • f) g = c • smul f g := by
  have he : evenPart (c • f) = c • evenPart f := by ext s; simp [evenPart]
  have ho : oddPart (c • f) = c • oddPart f := by ext s; simp [oddPart]
  simp only [smul, he, ho, deriv_smul, smul_gmul]
  ext s; simp; ring
lemma smul_smul_right (c : ZMod 3) (f g : G) : smul f (c • g) = c • smul f g := by
  have he : evenPart (c • g) = c • evenPart g := by ext s; simp [evenPart]
  have ho : oddPart (c • g) = c • oddPart g := by ext s; simp [oddPart]
  simp only [smul, he, ho, deriv_smul, gmul_smul]
  ext s; simp; ring
lemma smul_sub_right (f g h : G) : smul f (g - h) = smul f g - smul f h := by
  rw [sub_eq_add_neg, smul_add]; have hneg : -h = (-1 : ZMod 3) • h := by ext s; simp
  rw [hneg, smul_smul_right]; ext s; simp [sub_eq_add_neg]
lemma smul_sub_left (f g h : G) : smul (f - g) h = smul f h - smul g h := by
  rw [sub_eq_add_neg, add_smul]; have hneg : -g = (-1 : ZMod 3) • g := by ext s; simp
  rw [hneg, smul_smul_left]; ext s; simp [sub_eq_add_neg]
lemma smul_zero_right (f : G) : smul f 0 = 0 := by
  have h : (0 : G) = (0 : ZMod 3) • f := by ext s; simp
  rw [h, smul_smul_right]; simp
lemma smul_zero_left (f : G) : smul 0 f = 0 := by
  have h : (0 : G) = (0 : ZMod 3) • f := by ext s; simp
  rw [h, smul_smul_left]; simp

lemma smul_one_left (f : G) : smul gOne f = f := by
  have he : evenPart gOne = gOne := by
    apply evenPart_eq_self; intro s hs; by_cases h0 : s = ∅
    · subst h0; simp at hs
    · simp [gOne, single, h0]
  have ho : oddPart gOne = 0 := by
    ext s; simp only [oddPart, gOne, single]; split_ifs with h1 h2
    · subst h2; simp at h1
    · rfl
    · rfl
  simp [smul, he, ho, gmul_one_left, zero_gmul, deriv_zero]

lemma smul_comm (f g : G) : smul f g = smul g f := by
  have h1 : gmul (evenPart f) g + gmul (oddPart f) (evenPart g) =
      gmul (evenPart g) f + gmul (oddPart g) (evenPart f) := by
    conv_lhs => lhs; rw [← evenPart_add_oddPart g, gmul_add]
    conv_rhs => lhs; rw [← evenPart_add_oddPart f, gmul_add]
    rw [gmul_even_comm (evenPart_spec f) (evenPart g)]
    rw [gmul_even_comm (evenPart_spec f) (oddPart g)]
    rw [gmul_even_comm (evenPart_spec g) (oddPart f)]
    abel
  have h2 : gmul (oddPart f) (deriv (oddPart g)) - gmul (deriv (oddPart f)) (oddPart g) =
      gmul (oddPart g) (deriv (oddPart f)) - gmul (deriv (oddPart g)) (oddPart f) := by
    rw [gmul_odd_anticomm (oddPart_spec f) (deriv_parity_odd (oddPart_spec g))]
    rw [gmul_odd_anticomm (deriv_parity_odd (oddPart_spec f)) (oddPart_spec g)]
    abel
  simp only [smul, h1, h2]

lemma smul_one_right (f : G) : smul f gOne = f := by rw [smul_comm, smul_one_left]

lemma smul_even_left {f : G} (hf : ∀ s, s.card % 2 ≠ 0 → f s = 0) (g : G) : smul f g = gmul f g := by
  have ho : oddPart f = 0 := by ext s; simp only [oddPart]; split_ifs with h; exact hf s (by omega); rfl
  simp [smul, evenPart_eq_self hf, ho, zero_gmul, deriv_zero]

lemma smul_even_right (f : G) {g : G} (hg : ∀ s, s.card % 2 ≠ 0 → g s = 0) : smul f g = gmul f g := by
  rw [smul_comm, smul_even_left hg, gmul_even_comm hg]

lemma smul_odd_odd {f g : G} (hf : ∀ s, s.card % 2 ≠ 1 → f s = 0)
    (hg : ∀ s, s.card % 2 ≠ 1 → g s = 0) : smul f g = gmul f (deriv g) - gmul (deriv f) g := by
  have he1 : evenPart f = 0 := by ext s; simp only [evenPart]; split_ifs with h; exact hf s (by omega); rfl
  have he2 : evenPart g = 0 := by ext s; simp only [evenPart]; split_ifs with h; exact hg s (by omega); rfl
  simp [smul, he1, he2, oddPart_eq_self hf, oddPart_eq_self hg, zero_gmul, gmul_zero]

lemma smul_left_alt_even (a b x0 : G)
    (ha : ∀ s, s.card % 2 ≠ 0 → a s = 0) (hb : ∀ s, s.card % 2 ≠ 1 → b s = 0)
    (hx0 : ∀ s, s.card % 2 ≠ 0 → x0 s = 0) :
    smul (smul (a + b) (a + b)) x0 = smul (a + b) (smul (a + b) x0) := by
  have hbb : gmul b b = 0 := gmul_odd_self hb
  have hab : smul (a + b) (a + b) = gmul a a + (2 : ZMod 3) • gmul b (deriv b) + (2 : ZMod 3) • gmul a b := by
    rw [smul_add, add_smul, add_smul, smul_even_left ha, smul_even_left ha, smul_even_right b ha,
        smul_odd_odd hb hb, gmul_even_comm ha b, gmul_odd_anticomm (deriv_parity_odd hb) hb]
    ext s; simp; ring
  rw [hab, smul_even_right _ hx0, add_gmul, add_gmul, smul_gmul, smul_gmul]
  have hbx0 : smul (a + b) x0 = gmul a x0 + gmul b x0 := by
    rw [add_smul, smul_even_left ha, smul_even_right b hx0]
  rw [hbx0, add_smul, smul_add, smul_add, smul_even_left ha, smul_even_left ha]
  rw [smul_even_right b (gmul_parity_even_even ha hx0)]
  rw [smul_odd_odd hb (gmul_parity_odd_even hb hx0)]
  rw [deriv_gmul, gmul_add, ← gmul_assoc b b (deriv x0), hbb, zero_gmul, add_zero]
  rw [← gmul_assoc (deriv b) b x0, gmul_odd_anticomm (deriv_parity_odd hb) hb, neg_gmul, gmul_assoc b (deriv b) x0, sub_neg_eq_add]
  rw [gmul_assoc a a x0, gmul_assoc a b x0, ← gmul_assoc b a x0, ← gmul_even_comm ha b, gmul_assoc a b x0]
  ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma smul_left_alt_odd (a b x1 : G)
    (ha : ∀ s, s.card % 2 ≠ 0 → a s = 0) (hb : ∀ s, s.card % 2 ≠ 1 → b s = 0)
    (hx1 : ∀ s, s.card % 2 ≠ 1 → x1 s = 0) :
    smul (smul (a + b) (a + b)) x1 = smul (a + b) (smul (a + b) x1) := by
  have hbb : gmul b b = 0 := gmul_odd_self hb
  have hab : smul (a + b) (a + b) = (gmul a a + (2 : ZMod 3) • gmul b (deriv b)) + (2 : ZMod 3) • gmul a b := by
    rw [smul_add, add_smul, add_smul, smul_even_left ha, smul_even_left ha, smul_even_right b ha,
        smul_odd_odd hb hb, gmul_even_comm ha b, gmul_odd_anticomm (deriv_parity_odd hb) hb]
    ext s; simp; ring
  have hev : ∀ s, s.card % 2 ≠ 0 → (gmul a a + (2 : ZMod 3) • gmul b (deriv b)) s = 0 := by
    intro s hs; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [gmul_parity_even_even ha ha s hs, gmul_parity_odd_odd hb (deriv_parity_odd hb) s hs]; simp
  have h2ab : ∀ s, s.card % 2 ≠ 1 → ((2 : ZMod 3) • gmul a b) s = 0 := by
    intro s hs; simp [gmul_parity_even_odd ha hb s hs]
  have hL : smul (smul (a + b) (a + b)) x1 =
      gmul (gmul a a) x1 + (2 : ZMod 3) • gmul (gmul b (deriv b)) x1 +
      (2 : ZMod 3) • gmul (gmul a b) (deriv x1) -
      (2 : ZMod 3) • gmul (gmul (deriv a) b) x1 - (2 : ZMod 3) • gmul (gmul a (deriv b)) x1 := by
    rw [hab, add_smul, smul_even_left hev, smul_odd_odd h2ab hx1]
    rw [add_gmul, smul_gmul, smul_gmul, deriv_smul, deriv_gmul, smul_gmul, add_gmul]
    ext s; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hbx : smul (a + b) x1 = (gmul b (deriv x1) - gmul (deriv b) x1) + gmul a x1 := by
    rw [add_smul, smul_even_left ha, smul_odd_odd hb hx1]; abel
  have hev2 : ∀ s, s.card % 2 ≠ 0 → (gmul b (deriv x1) - gmul (deriv b) x1) s = 0 := by
    intro s hs; simp only [Pi.sub_apply]
    rw [gmul_parity_odd_odd hb (deriv_parity_odd hx1) s hs,
        gmul_parity_odd_odd (deriv_parity_odd hb) hx1 s hs]; simp
  have hax1 : ∀ s, s.card % 2 ≠ 1 → (gmul a x1) s = 0 := gmul_parity_even_odd ha hx1
  have hR : smul (a + b) (smul (a + b) x1) =
      gmul a (gmul b (deriv x1)) - gmul a (gmul (deriv b) x1) + gmul a (gmul a x1) -
      gmul b (gmul (deriv b) x1) + gmul b (gmul (deriv a) x1) + gmul b (gmul a (deriv x1)) -
      gmul (deriv b) (gmul a x1) := by
    rw [hbx, add_smul, smul_add, smul_add, smul_even_left ha, smul_even_left ha,
        smul_even_right b hev2, smul_odd_odd hb hax1]
    rw [gmul_sub, gmul_sub, ← gmul_assoc b b (deriv x1), hbb, zero_gmul, zero_sub]
    rw [deriv_gmul, gmul_add]
    ext s; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]; ring
  rw [hL, hR]
  rw [gmul_assoc a a x1, gmul_assoc b (deriv b) x1, gmul_assoc a b (deriv x1)]
  rw [gmul_assoc (deriv a) b x1, gmul_assoc a (deriv b) x1]
  rw [← gmul_assoc b a (deriv x1), ← gmul_even_comm ha b, gmul_assoc a b (deriv x1)]
  rw [← gmul_assoc (deriv b) a x1, ← gmul_even_comm ha (deriv b), gmul_assoc a (deriv b) x1]
  rw [← gmul_assoc b (deriv a) x1, ← gmul_even_comm (deriv_parity_even ha) b, gmul_assoc (deriv a) b x1]
  apply sub_eq_zero.mp
  ext s; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply]
  have h3 : (3 : ZMod 3) = 0 := by decide
  calc gmul a (gmul a x1) s + 2 * gmul b (gmul (deriv b) x1) s + 2 * gmul a (gmul b (deriv x1)) s -
          2 * gmul (deriv a) (gmul b x1) s - 2 * gmul a (gmul (deriv b) x1) s -
          (gmul a (gmul b (deriv x1)) s - gmul a (gmul (deriv b) x1) s + gmul a (gmul a x1) s -
            gmul b (gmul (deriv b) x1) s + gmul (deriv a) (gmul b x1) s + gmul a (gmul b (deriv x1)) s -
            gmul a (gmul (deriv b) x1) s)
      = (3 : ZMod 3) * (gmul b (gmul (deriv b) x1) s - gmul (deriv a) (gmul b x1) s) := by ring
    _ = 0 := by rw [h3, zero_mul]

lemma smul_left_alt (f g : G) : smul (smul f f) g = smul f (smul f g) := by
  have hf := (evenPart_add_oddPart f).symm
  have hg := (evenPart_add_oddPart g).symm
  conv_lhs => rw [hf, hg, smul_add]
  conv_rhs => rw [hf, hg, smul_add (evenPart f + oddPart f), smul_add (evenPart f + oddPart f)]
  rw [smul_left_alt_even _ _ _ (evenPart_spec f) (oddPart_spec f) (evenPart_spec g)]
  rw [smul_left_alt_odd _ _ _ (evenPart_spec f) (oddPart_spec f) (oddPart_spec g)]

lemma gmul_cube_zero_finset (S : Finset Mono) (hS : ∀ s ∈ S, s ≠ ∅ ∧ s.card % 2 = 0) (f : Mono → ZMod 3) :
    let x := ∑ s ∈ S, f s • single s 1
    gmul x (gmul x x) = 0 := by
  induction S using Finset.induction with
  | empty => simp [gmul_zero]
  | @insert s T hs ih =>
    intro x
    have hT : ∀ t ∈ T, t ≠ ∅ ∧ t.card % 2 = 0 := fun t ht => hS t (Finset.mem_insert_of_mem ht)
    have ihT := ih hT
    set y : G := ∑ t ∈ T, f t • single t 1
    have hx : x = f s • single s 1 + y := Finset.sum_insert hs
    have hsne : s ≠ ∅ := (hS s (Finset.mem_insert_self s T)).1
    have hsev : s.card % 2 = 0 := (hS s (Finset.mem_insert_self s T)).2
    have hss : gmul (single s 1) (single s 1) = 0 := by
      rw [gmul_single, if_neg]; simp [hsne]
    have hsc : ∀ g : G, gmul (single s 1) g = gmul g (single s 1) := by
      apply gmul_even_comm; intro t ht; by_cases hts : t = s
      · subst hts; exact False.elim (ht hsev)
      · simp [single, hts]
    have hfs2 : gmul (f s • single s 1) (f s • single s 1) = 0 := by
      rw [smul_gmul, gmul_smul, hss, smul_zero, smul_zero]
    set a := f s • single s 1
    have hya : gmul y a = gmul a y := by rw [gmul_smul, smul_gmul, hsc]
    have hsq : gmul a (gmul a y) = 0 := by rw [← gmul_assoc, hfs2, zero_gmul]
    have hya2 : gmul y (gmul a a) = 0 := by rw [hfs2, gmul_zero]
    have hyya : gmul y (gmul y a) = gmul a (gmul y y) := by
      rw [hya, ← gmul_assoc, hya, gmul_assoc]
    have hyay : gmul y (gmul a y) = gmul a (gmul y y) := by
      rw [← gmul_assoc, hya, gmul_assoc]
    have hayay : gmul a (gmul y a) = 0 := by rw [hya, hsq]
    rw [hx]
    simp only [gmul_add, add_gmul]
    rw [hfs2, gmul_zero, gmul_zero, hsq, hayay, hyya, hyay, ihT]
    ext t
    simp only [Pi.add_apply, Pi.zero_apply]
    have hc3 : (3 : ZMod 3) = 0 := by decide
    calc 0 + 0 + (0 + gmul a (gmul y y) t) + (0 + gmul a (gmul y y) t + (gmul a (gmul y y) t + 0))
        = (3 : ZMod 3) * gmul a (gmul y y) t := by ring
      _ = 0 := by rw [hc3, zero_mul]

lemma smul_cube_zero {f : G} (hf0 : f ∅ = 0) : smul f (smul f f) = 0 := by
  have ha0 : evenPart f ∅ = 0 := by simp [evenPart, hf0]
  set a := evenPart f
  set b := oddPart f
  have ha : ∀ s, s.card % 2 ≠ 0 → a s = 0 := evenPart_spec f
  have hb : ∀ s, s.card % 2 ≠ 1 → b s = 0 := oddPart_spec f
  have hbb : gmul b b = 0 := gmul_odd_self hb
  have hf : f = a + b := (evenPart_add_oddPart f).symm
  have hab : smul (a + b) (a + b) = (gmul a a + (2 : ZMod 3) • gmul b (deriv b)) + (2 : ZMod 3) • gmul a b := by
    rw [smul_add, add_smul, add_smul, smul_even_left ha, smul_even_left ha, smul_even_right b ha,
        smul_odd_odd hb hb, gmul_even_comm ha b, gmul_odd_anticomm (deriv_parity_odd hb) hb]
    ext s; simp; ring
  have hev : ∀ s, s.card % 2 ≠ 0 → (gmul a a + (2 : ZMod 3) • gmul b (deriv b)) s = 0 := by
    intro s hs; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [gmul_parity_even_even ha ha s hs, gmul_parity_odd_odd hb (deriv_parity_odd hb) s hs]; simp
  have h2ab : ∀ s, s.card % 2 ≠ 1 → ((2 : ZMod 3) • gmul a b) s = 0 := by
    intro s hs; simp [gmul_parity_even_odd ha hb s hs]
  rw [hf, hab, smul_add, add_smul, add_smul]
  rw [smul_even_left ha, smul_even_left ha, smul_even_right b hev, smul_odd_odd hb h2ab]
  rw [gmul_add, gmul_add, gmul_smul, gmul_smul, ← gmul_assoc b b (deriv b), hbb, zero_gmul, smul_zero]
  rw [deriv_smul, deriv_gmul, gmul_smul, gmul_smul, gmul_smul, gmul_add]
  rw [← gmul_assoc b (deriv a) b, ← gmul_even_comm (deriv_parity_even ha) b, gmul_assoc (deriv a) b b, hbb, gmul_zero, zero_add]
  rw [← gmul_assoc b a (deriv b), ← gmul_even_comm ha b, gmul_assoc a b (deriv b)]
  rw [← gmul_assoc (deriv b) a b, ← gmul_even_comm ha (deriv b), gmul_assoc a (deriv b) b]
  rw [gmul_odd_anticomm (deriv_parity_odd hb) hb, gmul_neg]
  have ha_cube : gmul a (gmul a a) = 0 := by
    set S := Finset.univ.filter (fun s : Mono => s ≠ ∅ ∧ s.card % 2 = 0)
    have hS : ∀ s ∈ S, s ≠ ∅ ∧ s.card % 2 = 0 := fun s hs => (Finset.mem_filter.mp hs).2
    have ha_eq : a = ∑ s ∈ S, a s • single s 1 := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, single]
      by_cases ht : t ∈ S
      · rw [Finset.sum_eq_single t]
        · simp
        · intro s _ hst; simp [Ne.symm hst]
        · intro hm; exact False.elim (hm ht)
      · rw [Finset.sum_eq_zero]
        · have ht' : ¬(t ≠ ∅ ∧ t.card % 2 = 0) := fun h => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          by_cases h0 : t = ∅
          · subst h0; exact ha0
          · exact ha t (fun hc => ht' ⟨h0, hc⟩)
        · intro s hs; have hst : t ≠ s := fun h => ht (h ▸ hs); simp [hst]
    rw [ha_eq]
    exact gmul_cube_zero_finset S hS a
  rw [ha_cube]
  have hcomm_ab : gmul b (gmul a a) = gmul (gmul a a) b :=
    (gmul_even_comm (gmul_parity_even_even ha ha) b).symm
  rw [hcomm_ab, ← gmul_assoc a a b]
  ext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Pi.zero_apply]
  have h3 : (3 : ZMod 3) = 0 := by decide
  calc 0 + 2 * gmul a (gmul b (deriv b)) s + (gmul (gmul a a) b s + 2 * 0) +
          (2 * gmul (gmul a a) b s + (2 * gmul a (gmul b (deriv b)) s - 2 * -gmul a (gmul b (deriv b)) s))
      = (3 : ZMod 3) * (gmul (gmul a a) b s + 2 * gmul a (gmul b (deriv b)) s) := by ring
    _ = 0 := by rw [h3, zero_mul]

def algAssoc (x y z : G) : G := smul x (smul y z) - smul (smul x y) z

lemma algAssoc_self_left (x z : G) : algAssoc x x z = 0 := by
  simp [algAssoc, smul_left_alt]
lemma algAssoc_add_left (x1 x2 y z : G) :
    algAssoc (x1 + x2) y z = algAssoc x1 y z + algAssoc x2 y z := by
  simp only [algAssoc, add_smul, smul_add]; abel
lemma algAssoc_add_mid (x y1 y2 z : G) :
    algAssoc x (y1 + y2) z = algAssoc x y1 z + algAssoc x y2 z := by
  simp only [algAssoc, add_smul, smul_add]; abel
lemma algAssoc_add_right (x y z1 z2 : G) :
    algAssoc x y (z1 + z2) = algAssoc x y z1 + algAssoc x y z2 := by
  simp only [algAssoc, add_smul, smul_add]; abel

lemma algAssoc_antisymm_12 (x y z : G) : algAssoc x y z = -algAssoc y x z := by
  have h := algAssoc_self_left (x + y) z
  rw [algAssoc_add_left, algAssoc_add_mid, algAssoc_add_mid,
      algAssoc_self_left, algAssoc_self_left] at h
  have h' : algAssoc x y z + algAssoc y x z = 0 := by
    calc algAssoc x y z + algAssoc y x z = 0 + algAssoc x y z + (algAssoc y x z + 0) := by abel
      _ = 0 := h
  exact eq_neg_of_add_eq_zero_left h'

lemma algAssoc_antisymm_13 (x y z : G) : algAssoc x y z = -algAssoc z y x := by
  simp only [algAssoc]
  rw [smul_comm x (smul y z), smul_comm y z, smul_comm (smul x y) z, smul_comm x y]
  abel

lemma algAssoc_self_mid (x y : G) : algAssoc x y x = 0 := by
  have h1 := algAssoc_antisymm_13 x y x
  ext s
  have hs := congr_fun h1 s
  simp only [Pi.neg_apply] at hs
  have h2 : (2 : ZMod 3) * algAssoc x y x s = 0 := by
    calc (2 : ZMod 3) * algAssoc x y x s = algAssoc x y x s + algAssoc x y x s := by ring
      _ = algAssoc x y x s + (-algAssoc x y x s) := by conv_lhs => rhs; rw [hs]
      _ = 0 := add_neg_cancel _
  have h4 : (4 : ZMod 3) = 1 := by decide
  calc algAssoc x y x s = (4 : ZMod 3) * algAssoc x y x s := by rw [h4, one_mul]
    _ = 2 * ((2 : ZMod 3) * algAssoc x y x s) := by ring
    _ = 0 := by rw [h2, mul_zero]

lemma teichmuller (w x y z : G) :
    smul w (algAssoc x y z) + smul (algAssoc w x y) z =
      algAssoc (smul w x) y z - algAssoc w (smul x y) z + algAssoc w x (smul y z) := by
  simp only [algAssoc, smul_sub_right, smul_sub_left]; abel

lemma algAssoc_mul_mid (x y z : G) : algAssoc x (smul x y) z = smul x (algAssoc x y z) := by
  have ha := teichmuller x x y z
  rw [algAssoc_self_left, smul_zero_left, add_zero, algAssoc_self_left, add_zero] at ha
  have hb := teichmuller y x x z
  have hyxx : algAssoc y x x = 0 := by rw [algAssoc_antisymm_13, algAssoc_self_left, neg_zero]
  rw [algAssoc_self_left, smul_zero_right, hyxx, smul_zero_left, zero_add] at hb
  rw [smul_comm y x, algAssoc_antisymm_12 (smul x y) x z,
      algAssoc_antisymm_12 y (smul x x) z, algAssoc_antisymm_12 y x (smul x z)] at hb
  have h3 : algAssoc x y (smul x z) = smul x (algAssoc x y z) := by
    calc algAssoc x y (smul x z)
        = (algAssoc (smul x x) y z - algAssoc x (smul x y) z) -
          (-algAssoc x (smul x y) z - -algAssoc (smul x x) y z + -algAssoc x y (smul x z)) := by abel
      _ = smul x (algAssoc x y z) - 0 := by rw [← ha, ← hb]
      _ = smul x (algAssoc x y z) := sub_zero _
  have h4 := teichmuller x y x z
  rw [algAssoc_self_mid, smul_zero_left, add_zero] at h4
  have h4a : algAssoc y x z = -algAssoc x y z := algAssoc_antisymm_12 y x z
  have h4b : algAssoc (smul x y) x z = -algAssoc x (smul x y) z := algAssoc_antisymm_12 _ x z
  have h4c : algAssoc x (smul y x) z = algAssoc x (smul x y) z := by rw [smul_comm y x]
  rw [h4a, h4b, h4c, h3] at h4
  have hneg : smul x (-algAssoc x y z) = -smul x (algAssoc x y z) := by
    have h := smul_smul_right (-1 : ZMod 3) x (algAssoc x y z)
    have hm1 : (-1 : ZMod 3) • algAssoc x y z = -algAssoc x y z := by ext s; simp
    have hm2 : (-1 : ZMod 3) • smul x (algAssoc x y z) = -smul x (algAssoc x y z) := by ext s; simp
    rw [hm1, hm2] at h; exact h
  rw [hneg] at h4
  ext s
  have hs := congr_fun h4 s
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply] at hs
  have h41 : (4 : ZMod 3) = 1 := by decide
  have hs' : 2 * algAssoc x (smul x y) z s = 2 * smul x (algAssoc x y z) s := by
    linear_combination hs
  calc algAssoc x (smul x y) z s = (4 : ZMod 3) * algAssoc x (smul x y) z s := by rw [h41, one_mul]
    _ = 2 * (2 * algAssoc x (smul x y) z s) := by ring
    _ = 2 * (2 * smul x (algAssoc x y z) s) := by rw [hs']
    _ = (4 : ZMod 3) * smul x (algAssoc x y z) s := by ring
    _ = smul x (algAssoc x y z) s := by rw [h41, one_mul]

lemma smul_moufang (x y z : G) :
    smul x (smul y (smul x z)) = smul (smul (smul x y) x) z := by
  have ha := teichmuller x x y z
  rw [algAssoc_self_left, smul_zero_left, add_zero, algAssoc_self_left, add_zero] at ha
  have hb := teichmuller y x x z
  have hyxx : algAssoc y x x = 0 := by rw [algAssoc_antisymm_13, algAssoc_self_left, neg_zero]
  rw [algAssoc_self_left, smul_zero_right, hyxx, smul_zero_left, zero_add] at hb
  rw [smul_comm y x, algAssoc_antisymm_12 (smul x y) x z,
      algAssoc_antisymm_12 y (smul x x) z, algAssoc_antisymm_12 y x (smul x z)] at hb
  have h1 : algAssoc x y (smul x z) = smul x (algAssoc x y z) := by
    calc algAssoc x y (smul x z)
        = (algAssoc (smul x x) y z - algAssoc x (smul x y) z) -
          (-algAssoc x (smul x y) z - -algAssoc (smul x x) y z + -algAssoc x y (smul x z)) := by abel
      _ = smul x (algAssoc x y z) - 0 := by rw [← ha, ← hb]
      _ = smul x (algAssoc x y z) := sub_zero _
  have h2 : algAssoc x z (smul x y) = smul x (algAssoc x z y) := by
    have ha' := teichmuller x x z y
    rw [algAssoc_self_left, smul_zero_left, add_zero, algAssoc_self_left, add_zero] at ha'
    have hb' := teichmuller z x x y
    have hzxx : algAssoc z x x = 0 := by rw [algAssoc_antisymm_13, algAssoc_self_left, neg_zero]
    rw [algAssoc_self_left, smul_zero_right, hzxx, smul_zero_left, zero_add] at hb'
    rw [smul_comm z x, algAssoc_antisymm_12 (smul x z) x y,
        algAssoc_antisymm_12 z (smul x x) y, algAssoc_antisymm_12 z x (smul x y)] at hb'
    calc algAssoc x z (smul x y)
        = (algAssoc (smul x x) z y - algAssoc x (smul x z) y) -
          (-algAssoc x (smul x z) y - -algAssoc (smul x x) z y + -algAssoc x z (smul x y)) := by abel
      _ = smul x (algAssoc x z y) - 0 := by rw [← ha', ← hb']
      _ = smul x (algAssoc x z y) := sub_zero _
  have hanti : algAssoc x z y = -algAssoc x y z := by
    rw [algAssoc_antisymm_13 x z y, algAssoc_antisymm_12 y z x, algAssoc_antisymm_13 z y x]
    simp only [neg_neg]
  have hneg : smul x (-algAssoc x y z) = -smul x (algAssoc x y z) := by
    have h := smul_smul_right (-1 : ZMod 3) x (algAssoc x y z)
    have hm1 : (-1 : ZMod 3) • algAssoc x y z = -algAssoc x y z := by ext s; simp
    have hm2 : (-1 : ZMod 3) • smul x (algAssoc x y z) = -smul x (algAssoc x y z) := by ext s; simp
    rw [hm1, hm2] at h; exact h
  have hstep1 : smul x (smul y (smul x z)) - smul (smul x y) (smul x z) = algAssoc x y (smul x z) := rfl
  have hstep2 : smul (smul x z) (smul x y) - smul x (smul z (smul x y)) = -algAssoc x z (smul x y) := by
    simp only [algAssoc]; abel
  have hstep3 : smul x (smul (smul x y) z) - smul (smul x (smul x y)) z = algAssoc x (smul x y) z := rfl
  have hdiff : smul x (smul y (smul x z)) - smul (smul (smul x y) x) z =
      algAssoc x y (smul x z) - algAssoc x z (smul x y) + algAssoc x (smul x y) z := by
    simp only [algAssoc]
    rw [smul_comm (smul x y) x, smul_comm (smul x y) (smul x z), smul_comm z (smul x y)]
    abel
  apply sub_eq_zero.mp
  rw [hdiff, h1, h2, hanti, hneg, algAssoc_mul_mid]
  ext s; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
  have h3 : (3 : ZMod 3) = 0 := by decide
  calc smul x (algAssoc x y z) s - -smul x (algAssoc x y z) s + smul x (algAssoc x y z) s
      = (3 : ZMod 3) * smul x (algAssoc x y z) s := by ring
    _ = 0 := by rw [h3, zero_mul]

lemma smul_empty_coeff (f g : G) : smul f g ∅ = f ∅ * g ∅ := by
  have hd : ∀ h : G, deriv h ∅ = 0 := by
    intro h; simp only [deriv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun s _ => ?_
    suffices h0 : derivMonoG s ∅ = 0 by simp [h0]
    simp only [derivMonoG, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    cases dFin i with
    | none => simp
    | some j =>
      simp only []; split_ifs
      · simp
      · have hne : (∅ : Mono) ≠ insert j (s.erase i) := (Finset.insert_ne_empty _ _).symm
        simp [single, hne]
  have h3 : gmul (oddPart f) (deriv (oddPart g)) ∅ = 0 := by
    rw [gmul_eq_sum]; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hc
    · have ha0 : a = ∅ := (Finset.union_eq_empty.mp hc.2).1
      subst ha0; simp [oddPart]
    · rfl
  have h4 : gmul (deriv (oddPart f)) (oddPart g) ∅ = 0 := by
    rw [gmul_eq_sum]; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hc
    · have hb0 : b = ∅ := (Finset.union_eq_empty.mp hc.2).2
      subst hb0; simp [oddPart]
    · rfl
  have h2 : gmul (oddPart f) (evenPart g) ∅ = 0 := by
    rw [gmul_eq_sum]; refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hc
    · have ha0 : a = ∅ := (Finset.union_eq_empty.mp hc.2).1
      subst ha0; simp [oddPart]
    · rfl
  simp only [smul, Pi.add_apply, Pi.sub_apply, h2, h3, h4, sub_self, add_zero]
  rw [gmul_eq_sum, Finset.sum_eq_single ∅]
  · rw [Finset.sum_eq_single ∅]
    · simp [evenPart, sgn_empty_left]
    · intro b _ hb; simp [hb]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro a _ ha; refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hc
    · exfalso; apply ha; exact (Finset.union_eq_empty.mp hc.2).1
    · rfl
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

lemma smul_assoc_one_mid (u v : G) (hu : u ∅ = 1) :
    smul u (smul (smul u u) v) = v := by
  have h1 : u = gOne + (u - gOne) := by abel
  have hsub0 : (u - gOne) ∅ = 0 := by simp [gOne, single, hu]
  have hcube : smul (u - gOne) (smul (u - gOne) (u - gOne)) = 0 := smul_cube_zero hsub0
  have hu3 : smul u (smul u u) = gOne := by
    set d := u - gOne
    have hdu : u = gOne + d := h1
    conv_lhs => rw [hdu]
    rw [smul_add, add_smul, add_smul, smul_one_left, smul_one_right]
    rw [add_smul, smul_add, smul_add, smul_add, smul_one_left, smul_one_right]
    rw [hcube]
    ext s; simp only [Pi.add_apply, Pi.zero_apply]
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc gOne s + d s + (d s + smul d d s) + (d s + smul d d s + (smul d d s + 0))
        = gOne s + (3 : ZMod 3) * (d s + smul d d s) := by ring
      _ = gOne s := by rw [h3, zero_mul, add_zero]
  have hmid : algAssoc u (smul u u) v = 0 := by
    rw [algAssoc_mul_mid, algAssoc_self_left, smul_zero_right]
  have heq : smul u (smul (smul u u) v) = smul (smul u (smul u u)) v :=
    sub_eq_zero.mp hmid
  rw [heq, hu3, smul_one_left]

lemma smul_cube_one {u : G} (hu : u ∅ = 1) : smul (smul u u) u = gOne := by
  have h1 := smul_assoc_one_mid u gOne hu
  rw [smul_one_right, smul_comm u (smul u u)] at h1
  exact h1

-- 5. CML instance and degree / leading-term lemmas
def L : Type := {f : G // f ∅ = 1}

lemma smul_mem_L {x y : G} (hx : x ∅ = 1) (hy : y ∅ = 1) : smul x y ∅ = 1 := by
  rw [smul_empty_coeff, hx, hy, mul_one]

def shestakovCML : CML L where
  e := ⟨gOne, rfl⟩
  mul x y := ⟨smul x.1 y.1, smul_mem_L x.2 y.2⟩
  div x y := ⟨smul (smul x.1 x.1) y.1, smul_mem_L (smul_mem_L x.2 x.2) y.2⟩
  unit x := Subtype.ext (smul_one_left x.1)
  comm x y := Subtype.ext (smul_comm x.1 y.1)
  solve x y := Subtype.ext (smul_assoc_one_mid x.1 y.1 x.2)
  cancel x y := Subtype.ext <| by
    change smul (smul x.1 x.1) (smul x.1 y.1) = y.1
    have h1 : algAssoc x.1 x.1 (smul x.1 y.1) = 0 := algAssoc_self_left _ _
    have h2 : algAssoc x.1 x.1 y.1 = 0 := algAssoc_self_left _ _
    have h1' : smul (smul x.1 x.1) (smul x.1 y.1) = smul x.1 (smul x.1 (smul x.1 y.1)) :=
      (sub_eq_zero.mp h1).symm
    have h2' : smul x.1 (smul x.1 y.1) = smul (smul x.1 x.1) y.1 := sub_eq_zero.mp h2
    rw [h1', h2', smul_assoc_one_mid x.1 y.1 x.2]
  moufang x y z := Subtype.ext (smul_moufang x.1 y.1 z.1)

def Homog (d : ℕ) (f : G) : Prop := ∀ s : Mono, s.card ≠ d → f s = 0
def AtLeastDeg (d : ℕ) (f : G) : Prop := ∀ s : Mono, s.card < d → f s = 0

lemma Homog.atLeastDeg {d : ℕ} {f : G} (h : Homog d f) : AtLeastDeg d f :=
  fun s hs => h s (Nat.ne_of_lt hs)

lemma AtLeastDeg.mono {d d' : ℕ} {f : G} (h : AtLeastDeg d' f) (hd : d ≤ d') : AtLeastDeg d f :=
  fun s hs => h s (lt_of_lt_of_le hs hd)

lemma AtLeastDeg.add {d : ℕ} {f g : G} (hf : AtLeastDeg d f) (hg : AtLeastDeg d g) :
    AtLeastDeg d (f + g) := by
  intro s hs; simp [hf s hs, hg s hs]

lemma AtLeastDeg.neg {d : ℕ} {f : G} (hf : AtLeastDeg d f) : AtLeastDeg d (-f) := by
  intro s hs; simp [hf s hs]

lemma AtLeastDeg.sub {d : ℕ} {f g : G} (hf : AtLeastDeg d f) (hg : AtLeastDeg d g) :
    AtLeastDeg d (f - g) := by
  intro s hs; simp [hf s hs, hg s hs]

lemma AtLeastDeg.smul_scalar {d : ℕ} (c : ZMod 3) {f : G} (hf : AtLeastDeg d f) :
    AtLeastDeg d (c • f) := by
  intro s hs; simp [hf s hs]

lemma AtLeastDeg.zero (d : ℕ) : AtLeastDeg d 0 := fun _ _ => rfl

lemma Homog.add {d : ℕ} {f g : G} (hf : Homog d f) (hg : Homog d g) : Homog d (f + g) := by
  intro s hs; simp [hf s hs, hg s hs]

lemma Homog.smul_scalar {d : ℕ} (c : ZMod 3) {f : G} (hf : Homog d f) : Homog d (c • f) := by
  intro s hs; simp [hf s hs]

lemma Homog.single_of_card {s : Mono} {d : ℕ} (hc : s.card = d) (c : ZMod 3) :
    Homog d (single s c) := by
  intro t ht; by_cases hts : t = s
  · subst hts; exact False.elim (ht hc)
  · simp [single, hts]

lemma AtLeastDeg.evenPart {d : ℕ} {f : G} (hf : AtLeastDeg d f) : AtLeastDeg d (evenPart f) := by
  intro s hs; dsimp only [OMA.P_oeis_a000373.evenPart]; split_ifs
  · exact hf s hs
  · rfl

lemma AtLeastDeg.oddPart {d : ℕ} {f : G} (hf : AtLeastDeg d f) : AtLeastDeg d (oddPart f) := by
  intro s hs; dsimp only [OMA.P_oeis_a000373.oddPart]; split_ifs
  · exact hf s hs
  · rfl

lemma AtLeastDeg.gmul {a b : ℕ} {f g : G} (hf : AtLeastDeg a f) (hg : AtLeastDeg b g) :
    AtLeastDeg (a + b) (gmul f g) := by
  intro s hs
  rw [gmul_eq_sum]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  split_ifs with hc
  · have hcard : x.card + y.card = s.card := by
      rw [← hc.2, Finset.card_union_of_disjoint hc.1]
    have hor : x.card < a ∨ y.card < b := by omega
    rcases hor with hx | hy
    · simp [hf x hx]
    · simp [hg y hy]
  · rfl

lemma derivMonoG_card_ne {s t : Mono} (h : derivMonoG s t ≠ 0) : t.card = s.card := by
  simp only [derivMonoG, Finset.sum_apply] at h
  by_contra hne
  apply h
  refine Finset.sum_eq_zero fun i hi => ?_
  cases hdi : dFin i with
  | none => rfl
  | some j =>
    simp only []
    split_ifs with hj
    · rfl
    · by_cases ht : t = insert j (s.erase i)
      · subst ht
        rw [Finset.card_insert_of_notMem hj, Finset.card_erase_of_mem hi] at hne
        have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      · simp [single, ht]

lemma AtLeastDeg.deriv {a : ℕ} {f : G} (hf : AtLeastDeg a f) : AtLeastDeg a (deriv f) := by
  intro t ht
  unfold OMA.P_oeis_a000373.deriv
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h0 : derivMonoG s t = 0
  · simp [h0]
  · have hc : t.card = s.card := derivMonoG_card_ne h0
    rw [hf s (hc ▸ ht), zero_mul]

lemma AtLeastDeg.smul {a b : ℕ} {f g : G} (hf : AtLeastDeg a f) (hg : AtLeastDeg b g) :
    AtLeastDeg (a + b) (smul f g) := by
  unfold OMA.P_oeis_a000373.smul
  exact ((hf.evenPart.gmul hg).add (hf.oddPart.gmul hg.evenPart)).add
    ((hf.oddPart.gmul hg.oddPart.deriv).sub (hf.oddPart.deriv.gmul hg.oddPart))

lemma AtLeastDeg.algAssoc {a b c : ℕ} {x y z : G}
    (hx : AtLeastDeg a x) (hy : AtLeastDeg b y) (hz : AtLeastDeg c z) :
    AtLeastDeg (a + b + c) (algAssoc x y z) := by
  unfold OMA.P_oeis_a000373.algAssoc
  have h1 : AtLeastDeg (a + b + c) (OMA.P_oeis_a000373.smul x (OMA.P_oeis_a000373.smul y z)) := by
    have h' := AtLeastDeg.smul hx (AtLeastDeg.smul hy hz)
    rwa [← add_assoc] at h'
  have h2 : AtLeastDeg (a + b + c) (OMA.P_oeis_a000373.smul (OMA.P_oeis_a000373.smul x y) z) :=
    AtLeastDeg.smul (AtLeastDeg.smul hx hy) hz
  exact h1.sub h2

lemma algAssoc_one_left (y z : G) : algAssoc gOne y z = 0 := by
  simp [algAssoc, smul_one_left]

lemma algAssoc_one_mid (x z : G) : algAssoc x gOne z = 0 := by
  simp [algAssoc, smul_one_left, smul_one_right]

lemma algAssoc_one_right (x y : G) : algAssoc x y gOne = 0 := by
  simp [algAssoc, smul_one_right]

lemma algAssoc_shift_one (x y z : G) :
    algAssoc (gOne + x) (gOne + y) (gOne + z) = algAssoc x y z := by
  rw [algAssoc_add_left, algAssoc_add_mid, algAssoc_add_mid, algAssoc_add_right,
      algAssoc_add_right, algAssoc_add_right, algAssoc_add_right]
  simp only [algAssoc_one_left, algAssoc_one_mid, algAssoc_one_right, zero_add, add_zero]

lemma L_div_expand {P Q : L} {d : ℕ} (hd : 1 ≤ d) (hQ : AtLeastDeg d (Q.1 - P.1)) :
    ∃ err, AtLeastDeg (d + 1) err ∧ (shestakovCML.div P Q).1 = gOne + (Q.1 - P.1) + err := by
  set p := P.1 - gOne
  set δ := Q.1 - P.1
  have hp1 : AtLeastDeg 1 p := by
    intro s hs; have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hs0; simp [p, gOne, single, P.2]
  have hP : P.1 = gOne + p := by ext s; simp [p]
  have hQeq : Q.1 = P.1 + δ := by ext s; simp [δ]
  have hPP : smul P.1 P.1 = gOne + ((2 : ZMod 3) • p + smul p p) := by
    conv_lhs => rw [hP]
    simp only [smul_add, add_smul, smul_one_left, smul_one_right]
    ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hpp1 : AtLeastDeg 1 ((2 : ZMod 3) • p + smul p p) :=
    (hp1.smul_scalar 2).add ((hp1.smul hp1).mono (by omega))
  refine ⟨smul ((2 : ZMod 3) • p + smul p p) δ, (hpp1.smul hQ).mono (by omega), ?_⟩
  change smul (smul P.1 P.1) Q.1 = gOne + δ + smul ((2 : ZMod 3) • p + smul p p) δ
  rw [hQeq, smul_add, smul_cube_one P.2, hPP, add_smul, smul_one_left, add_assoc]

lemma eval_assoc_leading (x : Fin 7 → L) (hx : ∀ i, AtLeastDeg 1 ((x i).1 - gOne))
    (u v w : Word 7) {a0 a_err : G} {da db dc : ℕ}
    (hda : 1 ≤ da) (hdb : 1 ≤ db) (hdc : 1 ≤ dc)
    (ha0 : AtLeastDeg da a0) (ha_err : AtLeastDeg (da + 1) a_err)
    (hu : (eval shestakovCML x u).1 = gOne + a0 + a_err)
    (hv : AtLeastDeg db ((eval shestakovCML x v).1 - gOne))
    (hw : AtLeastDeg dc ((eval shestakovCML x w).1 - gOne)) :
    ∃ err, AtLeastDeg (da + db + dc + 1) err ∧
      (eval shestakovCML x (assoc u v w)).1 =
        gOne - algAssoc a0 ((eval shestakovCML x v).1 - gOne) ((eval shestakovCML x w).1 - gOne) + err := by
  let _ := hx
  set A := eval shestakovCML x u
  set B := eval shestakovCML x v
  set C := eval shestakovCML x w
  set a := A.1 - gOne
  set b := B.1 - gOne
  set c := C.1 - gOne
  have ha_eq : a = a0 + a_err := by simp only [a, hu]; abel
  have ha_deg : AtLeastDeg da a := by rw [ha_eq]; exact ha0.add (ha_err.mono (by omega))
  set P := shestakovCML.mul A (shestakovCML.mul B C)
  set Q := shestakovCML.mul (shestakovCML.mul A B) C
  have hQP : Q.1 - P.1 = -algAssoc a b c := by
    have hA : A.1 = gOne + a := by ext s; simp [a]
    have hB : B.1 = gOne + b := by ext s; simp [b]
    have hC : C.1 = gOne + c := by ext s; simp [c]
    change smul (smul A.1 B.1) C.1 - smul A.1 (smul B.1 C.1) = -algAssoc a b c
    rw [← algAssoc_shift_one a b c, ← hA, ← hB, ← hC]
    simp [algAssoc]
  have hQP_expand : Q.1 - P.1 = -algAssoc a0 b c - algAssoc a_err b c := by
    rw [hQP, ha_eq, algAssoc_add_left]; abel
  have hdeg_main : AtLeastDeg (da + db + dc) (-algAssoc a0 b c) := (ha0.algAssoc hv hw).neg
  have hdeg_err : AtLeastDeg (da + db + dc + 1) (algAssoc a_err b c) := by
    have h := ha_err.algAssoc hv hw
    rwa [show da + 1 + db + dc = da + db + dc + 1 by omega] at h
  have hQP_deg : AtLeastDeg (da + db + dc) (Q.1 - P.1) := by
    rw [hQP_expand]; exact hdeg_main.sub (hdeg_err.mono (by omega))
  obtain ⟨err_div, herr_div, hdiv⟩ := L_div_expand (by omega : 1 ≤ da + db + dc) hQP_deg
  have hW : eval shestakovCML x (assoc u v w) = shestakovCML.div P Q := rfl
  refine ⟨err_div - algAssoc a_err b c, herr_div.sub hdeg_err, ?_⟩
  rw [hW, hdiv, hQP_expand]
  abel

-- 6. Fast SVec, MVec, BTrie and bridge lemmas
def cmpList : List ℕ → List ℕ → Ordering
  | [], [] => .eq | [], _ => .lt | _, [] => .gt
  | x :: xs, y :: ys => match compare x y with | .eq => cmpList xs ys | o => o

abbrev SVec := List (List ℕ × F3)
abbrev MVec := List (ℕ × F3)

def insertTermS (m : List ℕ) (c : F3) : SVec → SVec
  | [] => match c with | .z0 => [] | _ => [(m, c)]
  | (m1, c1) :: rest =>
    match cmpList m m1 with
    | .lt => match c with | .z0 => (m1, c1) :: rest | _ => (m, c) :: (m1, c1) :: rest
    | .eq =>
      let c2 := F3.add c c1
      match c2 with | .z0 => rest | _ => (m1, c2) :: rest
    | .gt => (m1, c1) :: insertTermS m c rest

def insertMono (x : ℕ) : List ℕ → Option (List ℕ × Bool)
  | [] => some ([x], false)
  | y :: ys =>
    if x = y then none
    else if x < y then some (x :: y :: ys, false)
    else (insertMono x ys).map fun (zs, p) => (y :: zs, !p)

def dNat (i : ℕ) : Option ℕ := if i + 7 < 21 then some (i + 7) else none

def derivMono : List ℕ → List (List ℕ × Bool)
  | [] => []
  | x :: xs =>
    let tail := (derivMono xs).filterMap fun (ys, q) =>
      (insertMono x ys).map fun (zs, p) => (zs, xor p q)
    match dNat x with
    | none => tail
    | some j =>
      match insertMono j xs with
      | none => tail
      | some (zs, p) => (zs, p) :: tail

def insertTwo (i j : ℕ) (m : List ℕ) : Option (List ℕ × Bool) :=
  match insertMono j m with
  | none => none
  | some (m1, p1) =>
    match insertMono i m1 with
    | none => none
    | some (m2, p2) => some (m2, xor p1 p2)

def assocOddGenS (a : SVec) (u v : ℕ) : SVec :=
  let t1 := a.foldl (fun acc (m, c) =>
    let acc1 := match insertTwo u (v + 7) m with
      | none => acc | some (m1, s) => insertTermS m1 (if s then F3.neg c else c) acc
    let acc2 := match insertTwo v (u + 7) m with
      | none => acc1 | some (m2, s) => insertTermS m2 (if s then c else F3.neg c) acc1
    acc2) []
  let da := a.foldl (fun acc (m, c) =>
    (derivMono m).foldl (fun acc2 (m3, s) =>
      insertTermS m3 (if s then F3.neg c else c) acc2) acc) []
  da.foldl (fun acc (m, c) =>
    match insertTwo u v m with
    | none => acc | some (m4, s) => insertTermS m4 (if s then F3.neg c else c) acc) t1

def decodeMaskAux : ℕ → ℕ → List ℕ
  | 0, _ => []
  | b + 1, m =>
    let rest := decodeMaskAux b (m / 2)
    if m % 2 == 1 then (20 - b) :: rest else rest

def decodeMask (m : ℕ) : List ℕ := decodeMaskAux 21 m

def pow2 (x : ℕ) : ℕ := match x with
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16 | 5 => 32 | 6 => 64
  | 7 => 128 | 8 => 256 | 9 => 512 | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192
  | 14 => 16384 | 15 => 32768 | 16 => 65536 | 17 => 131072 | 18 => 262144 | 19 => 524288 | 20 => 1048576
  | _ => 0

def encodeMask (m : List ℕ) : ℕ := m.foldl (fun acc x => acc + pow2 x) 0
def decodeMVec (v : MVec) : SVec := v.map fun (m, c) => (decodeMask m, c)
def insSort (k : ℕ) (c : F3) : MVec → MVec
  | [] => [(k, c)]
  | (k1, c1) :: rest => if k < k1 then (k, c) :: (k1, c1) :: rest else (k1, c1) :: insSort k c rest
def encodeSVec (v : SVec) : MVec :=
  v.foldl (fun acc (m, c) => insSort (encodeMask m) c acc) []

def mvecEq : MVec → MVec → Bool
  | [], [] => true
  | (m1, c1) :: t1, (m2, c2) :: t2 => m1 == m2 && c1 == c2 && mvecEq t1 t2
  | _, _ => false

def listMVecEq : List MVec → List MVec → Bool
  | [], [] => true
  | x :: xs, y :: ys => mvecEq x y && listMVecEq xs ys
  | _, _ => false

def stepGrouped : List MVec → List (List (ℕ × ℕ)) → List MVec
  | [], _ => []
  | _, [] => []
  | pv :: pvs, ps :: pss =>
    if ps.isEmpty then stepGrouped pvs pss
    else
      let dpv := decodeMVec pv
      (ps.map fun (u, v) => encodeSVec (assocOddGenS dpv u v)) ++ stepGrouped pvs pss

inductive BTrie (α : Type) where
  | empty | node (v : Option α) (l r : BTrie α)

def BTrie.get {α} : ℕ → ℕ → BTrie α → Option α
  | _, _, .empty => none
  | 0, _, .node v _ _ => v
  | d + 1, k, .node _ l r => if k % 2 == 0 then BTrie.get d (k / 2) l else BTrie.get d (k / 2) r

def BTrie.modify {α} (d : ℕ) (k : ℕ) (f : Option α → α) : BTrie α → BTrie α :=
  match d with
  | 0 => fun t => match t with
    | .empty => .node (some (f none)) .empty .empty
    | .node v l r => .node (some (f v)) l r
  | d + 1 => fun t => match t with
    | .empty => if k % 2 == 0 then .node none (BTrie.modify d (k / 2) f .empty) .empty else .node none .empty (BTrie.modify d (k / 2) f .empty)
    | .node v l r => if k % 2 == 0 then .node v (BTrie.modify d (k / 2) f l) r else .node v l (BTrie.modify d (k / 2) f r)

abbrev Bucket := List (ℕ × List (ℕ × F3))
def addToBucketList (m : ℕ) (j : ℕ) (c : F3) : Bucket → Bucket
  | [] => [(m, [(j, c)])]
  | (m1, js) :: rest => if m == m1 then (m1, (j, c) :: js) :: rest else (m1, js) :: addToBucketList m j c rest
def addToBucket (m : ℕ) (j : ℕ) (c : F3) : Option Bucket → Bucket
  | none => [(m, [(j, c)])] | some b => addToBucketList m j c b
def getFromBucket (m : ℕ) : Bucket → List (ℕ × F3)
  | [] => [] | (m1, js) :: rest => if m == m1 then js else getFromBucket m rest
def hashMask (m : ℕ) : ℕ := m / 128 + m
def buildVT (vs : List MVec) : BTrie Bucket :=
  (vs.zipIdx).foldl (fun t (v, j) =>
    v.foldl (fun t2 (m, c) =>
      BTrie.modify 7 (hashMask m) (addToBucket m j c) t2) t) .empty
def lookupVT (vt : BTrie Bucket) (m : ℕ) : List (ℕ × F3) :=
  match BTrie.get 7 (hashMask m) vt with | none => [] | some b => getFromBucket m b
def insertIdx (j : ℕ) (c : F3) : List (ℕ × F3) → List (ℕ × F3)
  | [] => match c with | .z0 => [] | _ => [(j, c)]
  | (j1, c1) :: rest =>
    if j < j1 then match c with | .z0 => (j1, c1) :: rest | _ => (j, c) :: (j1, c1) :: rest
    else if j == j1 then let c2 := F3.add c c1; match c2 with | .z0 => rest | _ => (j1, c2) :: rest
    else (j1, c1) :: insertIdx j c rest
def rowProd (vt : BTrie Bucket) (u : MVec) : List (ℕ × F3) :=
  u.foldl (fun acc (m, cu) =>
    (lookupVT vt m).foldl (fun acc2 (j, cv) => insertIdx j (F3.mul cu cv) acc2) acc) []
def eqIdxList : List (ℕ × F3) → ℕ → Bool | [(j, .z1)], i => j == i | _, _ => false
def checkDualFast (vs us : List MVec) : Bool :=
  let vt := buildVT vs
  (us.zipIdx).all fun (u, i) => eqIdxList (rowProd vt u) i

def checkMVecDeg (d : ℕ) (xs : List MVec) : Bool :=
  xs.all fun v => v.all fun (m, _) => m < 2097152 && (decodeMask m).length == d

-- Semantics of SVec / MVec in G
def natToG (x : ℕ) : G := if h : x < 21 then eFin ⟨x, h⟩ else 0
def listToG : List ℕ → G
  | [] => gOne
  | x :: xs => gmul (natToG x) (listToG xs)
def toGS (s : SVec) : G := (s.map fun (ms, c) => c.toZMod • listToG ms).sum

def maskToMono (m : ℕ) : Mono :=
  ((decodeMask m).filterMap fun x => if h : x < 21 then some ⟨x, h⟩ else none).toFinset

def toGM (v : MVec) : G := (v.map fun (m, c) => c.toZMod • single (maskToMono m) 1).sum

abbrev ValidMono (m : List ℕ) : Prop := m.Pairwise (· < ·) ∧ ∀ x ∈ m, x < 21

lemma pow2_eq (x : ℕ) (hx : x < 21) : pow2 x = 2 ^ x := by
  interval_cases x <;> decide

lemma decodeMaskAux_props (b m : ℕ) (hb : b ≤ 21) :
    (decodeMaskAux b m).Pairwise (· < ·) ∧
    (∀ x ∈ decodeMaskAux b m, 21 - b ≤ x ∧ x < 21) := by
  induction b generalizing m with
  | zero => simp [decodeMaskAux]
  | @succ b ih =>
    have hb' : b ≤ 21 := by omega
    obtain ⟨hpw, hbd⟩ := ih (m / 2) hb'
    simp only [decodeMaskAux]
    split_ifs
    · constructor
      · rw [List.pairwise_cons]
        refine ⟨fun y hy => ?_, hpw⟩
        have hy' := (hbd y hy).1
        omega
      · intro y hy; rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · omega
        · have hy' := hbd y hy; omega
    · refine ⟨hpw, fun y hy => ?_⟩
      have hy' := hbd y hy; omega

lemma decodeMask_valid (m : ℕ) : ValidMono (decodeMask m) := by
  have h := decodeMaskAux_props 21 m (le_refl 21)
  exact ⟨h.1, fun x hx => (h.2 x hx).2⟩

lemma listToG_valid {l : List ℕ} (hl : ValidMono l) :
    listToG l = single (l.filterMap fun x => if h : x < 21 then some ⟨x, h⟩ else none).toFinset 1 := by
  induction l with
  | nil => simp [listToG, gOne]
  | @cons x xs ih =>
    have hx21 : x < 21 := hl.2 x (by simp)
    have hxs_valid : ValidMono xs := ⟨(List.pairwise_cons.mp hl.1).2, fun y hy => hl.2 y (by simp [hy])⟩
    have ih' := ih hxs_valid
    simp only [listToG, natToG, dif_pos hx21, ih', List.filterMap_cons, dif_pos hx21,
      Option.toList_some, List.toFinset_cons]
    simp only [eFin, gmul_single]
    have hx_not : (⟨x, hx21⟩ : Fin 21) ∉
        (xs.filterMap fun y => if h : y < 21 then some ⟨y, h⟩ else none).toFinset := by
      simp only [List.mem_toFinset, List.mem_filterMap, not_exists, not_and]
      intro y hy; split_ifs with hy21
      · intro hfin
        have hlt := (List.pairwise_cons.mp hl.1).1 y hy
        cases hfin
        omega
      · simp
    have hdj : Disjoint ({⟨x, hx21⟩} : Mono)
        (xs.filterMap fun y => if h : y < 21 then some ⟨y, h⟩ else none).toFinset := by simp [hx_not]
    have hinv : invCount ({⟨x, hx21⟩} : Mono)
        (xs.filterMap fun y => if h : y < 21 then some ⟨y, h⟩ else none).toFinset = 0 := by
      rw [invCount_singleton_left, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro z hz; simp only [List.mem_toFinset, List.mem_filterMap] at hz
      rcases hz with ⟨y, hy, hyf⟩
      split_ifs at hyf with hy21
      cases hyf
      have hlt := (List.pairwise_cons.mp hl.1).1 y hy
      exact not_lt.mpr (le_of_lt hlt)
    rw [if_pos hdj, Finset.singleton_union]
    simp [sgn, hinv]

lemma listToG_decodeMask (m : ℕ) : listToG (decodeMask m) = single (maskToMono m) 1 :=
  listToG_valid (decodeMask_valid m)

lemma toGS_decodeMVec (v : MVec) : toGS (decodeMVec v) = toGM v := by
  induction v with
  | nil => rfl
  | @cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [decodeMVec, toGS, toGM, List.map_cons, List.sum_cons] at *
    rw [listToG_decodeMask, ih]

lemma decodeMaskAux_foldl_pow2 (b m acc : ℕ) (hb : b ≤ 21) (hm : m < 2 ^ b) :
    (decodeMaskAux b m).foldl (fun a x => a + pow2 x) acc = acc + m * 2 ^ (21 - b) := by
  induction b generalizing m acc with
  | zero =>
    have hm0 : m = 0 := by simp at hm; exact hm
    subst hm0; simp [decodeMaskAux]
  | @succ b ih =>
    have hb' : b ≤ 21 := by omega
    have hm2 : m / 2 < 2 ^ b := by
      rw [pow_succ'] at hm; omega
    simp only [decodeMaskAux]
    have hpow : pow2 (20 - b) = 2 ^ (20 - b) := pow2_eq (20 - b) (by omega)
    split_ifs with hmod
    · simp only [List.foldl_cons]
      rw [ih (m / 2) (acc + pow2 (20 - b)) hb' hm2, hpow]
      have hdiv : m % 2 = 1 := by simpa using hmod
      have hexp : 2 ^ (21 - b) = 2 * 2 ^ (20 - b) := by
        rw [show 21 - b = (20 - b) + 1 by omega, pow_succ']
      have hexp2 : 2 ^ (21 - (b + 1)) = 2 ^ (20 - b) := by
        congr 1; omega
      rw [hexp, hexp2]
      calc acc + 2 ^ (20 - b) + (m / 2) * (2 * 2 ^ (20 - b))
          = acc + (2 * (m / 2) + 1) * 2 ^ (20 - b) := by ring
        _ = acc + m * 2 ^ (20 - b) := by rw [← hdiv, Nat.div_add_mod]
    · rw [ih (m / 2) acc hb' hm2]
      simp at hmod
      have hdiv : m % 2 = 0 := by omega
      have hexp : 2 ^ (21 - b) = 2 * 2 ^ (20 - b) := by
        rw [show 21 - b = (20 - b) + 1 by omega, pow_succ']
      have hexp2 : 2 ^ (21 - (b + 1)) = 2 ^ (20 - b) := by
        congr 1; omega
      rw [hexp, hexp2]
      calc acc + (m / 2) * (2 * 2 ^ (20 - b))
          = acc + (2 * (m / 2) + m % 2) * 2 ^ (20 - b) := by rw [hdiv]; ring
        _ = acc + m * 2 ^ (20 - b) := by rw [Nat.div_add_mod]

lemma encodeMask_decodeMask {m : ℕ} (hm : m < 2097152) : encodeMask (decodeMask m) = m := by
  have hm' : m < 2 ^ 21 := by simpa using hm
  unfold encodeMask decodeMask
  rw [decodeMaskAux_foldl_pow2 21 m 0 (le_refl 21) hm']
  simp

lemma foldl_add_shift {α : Type} (f : α → ℕ) (l : List α) (acc : ℕ) :
    l.foldl (fun a x => a + f x) acc = acc + l.foldl (fun a x => a + f x) 0 := by
  induction l generalizing acc with
  | nil => simp
  | @cons x xs ih =>
    simp only [List.foldl_cons, zero_add]
    rw [ih (acc + f x), ih (f x)]
    omega

lemma encodeMask_cons (x : ℕ) (xs : List ℕ) : encodeMask (x :: xs) = pow2 x + encodeMask xs := by
  unfold encodeMask
  simp only [List.foldl_cons, zero_add]
  exact foldl_add_shift pow2 xs (pow2 x)

def shiftMask (k : ℕ) (l : List ℕ) : ℕ :=
  l.foldl (fun acc x => acc + 2 ^ (x - k)) 0

lemma shiftMask_cons (k x : ℕ) (xs : List ℕ) :
    shiftMask k (x :: xs) = 2 ^ (x - k) + shiftMask k xs := by
  unfold shiftMask; simp only [List.foldl_cons, zero_add]
  exact foldl_add_shift (fun y => 2 ^ (y - k)) xs (2 ^ (x - k))

lemma shiftMask_two_mul (k : ℕ) (l : List ℕ) (hl : ∀ y ∈ l, k + 1 ≤ y) :
    shiftMask k l = 2 * shiftMask (k + 1) l := by
  induction l with
  | nil => simp [shiftMask]
  | @cons y ys ih =>
    rw [shiftMask_cons, shiftMask_cons, ih (fun z hz => hl z (by simp [hz]))]
    have hy : k + 1 ≤ y := hl y (by simp)
    have hexp : 2 ^ (y - k) = 2 * 2 ^ (y - (k + 1)) := by
      rw [show y - k = (y - (k + 1)) + 1 by omega, pow_succ']
    rw [hexp]; ring

lemma decodeMaskAux_shiftMask (b : ℕ) (hb : b ≤ 21) (l : List ℕ)
    (hpw : l.Pairwise (· < ·)) (hbd : ∀ x ∈ l, 21 - b ≤ x ∧ x < 21) :
    decodeMaskAux b (shiftMask (21 - b) l) = l ∧ shiftMask (21 - b) l < 2 ^ b := by
  induction b generalizing l with
  | zero =>
    have hnil : l = [] := by
      cases l with
      | nil => rfl
      | cons x _ => have := hbd x (by simp); omega
    subst hnil; simp [decodeMaskAux, shiftMask]
  | @succ b ih =>
    have hb' : b ≤ 21 := by omega
    cases l with
    | nil =>
      have ih' := ih hb' [] List.Pairwise.nil (fun _ h => False.elim (by simp at h))
      simp only [shiftMask, List.foldl_nil] at ih' ⊢
      simp [decodeMaskAux, ih'.1]
    | @cons x xs =>
      have hx_bd := hbd x (by simp)
      have hxs_pw : xs.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      by_cases hxk : x = 21 - (b + 1)
      · subst hxk
        have hxs_bd : ∀ y ∈ xs, 21 - b ≤ y ∧ y < 21 := by
          intro y hy
          have hlt := (List.pairwise_cons.mp hpw).1 y hy
          have hy21 := (hbd y (by simp [hy])).2
          omega
        obtain ⟨ih_d, ih_lt⟩ := ih hb' xs hxs_pw hxs_bd
        have hsm : shiftMask (21 - (b + 1)) ((21 - (b + 1)) :: xs) =
            1 + 2 * shiftMask (21 - b) xs := by
          rw [shiftMask_cons, Nat.sub_self, pow_zero]
          have heq : 21 - (b + 1) + 1 = 21 - b := by omega
          rw [shiftMask_two_mul _ xs (fun y hy => by have := (hxs_bd y hy).1; omega), heq]
        have hmod : shiftMask (21 - (b + 1)) ((21 - (b + 1)) :: xs) % 2 = 1 := by
          rw [hsm]; omega
        have hdiv : shiftMask (21 - (b + 1)) ((21 - (b + 1)) :: xs) / 2 = shiftMask (21 - b) xs := by
          rw [hsm]; omega
        constructor
        · simp only [decodeMaskAux, hmod, hdiv, beq_self_eq_true, ite_true, ih_d]
          have h20 : 20 - b = 21 - (b + 1) := by omega
          rw [h20]
        · rw [hsm, pow_succ']; omega
      · have hxs_bd : ∀ y ∈ x :: xs, 21 - b ≤ y ∧ y < 21 := by
          intro y hy; rw [List.mem_cons] at hy
          rcases hy with rfl | hy
          · omega
          · have hlt := (List.pairwise_cons.mp hpw).1 y hy
            have hy21 := (hbd y (by simp [hy])).2
            omega
        obtain ⟨ih_d, ih_lt⟩ := ih hb' (x :: xs) hpw hxs_bd
        have hsm : shiftMask (21 - (b + 1)) (x :: xs) = 2 * shiftMask (21 - b) (x :: xs) := by
          have heq : 21 - (b + 1) + 1 = 21 - b := by omega
          rw [shiftMask_two_mul _ (x :: xs) (fun y hy => by have := (hxs_bd y hy).1; omega), heq]
        have hmod : shiftMask (21 - (b + 1)) (x :: xs) % 2 = 0 := by rw [hsm]; omega
        have hdiv : shiftMask (21 - (b + 1)) (x :: xs) / 2 = shiftMask (21 - b) (x :: xs) := by
          rw [hsm]; omega
        constructor
        · simp only [decodeMaskAux, hmod, hdiv]
          rw [if_neg (by decide : ¬((0 == 1) = true))]
          exact ih_d
        · rw [hsm, pow_succ']; omega

lemma foldl_congr_step {α β : Type} (f g : β → α → β) (l : List α) (b : β)
    (h : ∀ acc, ∀ x ∈ l, f acc x = g acc x) :
    l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | @cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h b x (by simp)]
    exact ih (g b x) fun acc y hy => h acc y (by simp [hy])

lemma encodeMask_spec {l : List ℕ} (hl : ValidMono l) :
    decodeMask (encodeMask l) = l ∧ encodeMask l < 2097152 := by
  have heq : encodeMask l = shiftMask (21 - 21) l := by
    unfold encodeMask shiftMask
    simp only [Nat.sub_self, Nat.sub_zero]
    exact foldl_congr_step _ _ l 0 fun acc x hx => by rw [pow2_eq x (hl.2 x hx)]
  have h := decodeMaskAux_shiftMask 21 (le_refl 21) l hl.1 (fun x hx => ⟨by omega, hl.2 x hx⟩)
  unfold decodeMask
  rw [heq]
  exact ⟨h.1, by simpa using h.2⟩

lemma toGM_insSort (k : ℕ) (c : F3) (acc : MVec) :
    toGM (insSort k c acc) = toGM acc + c.toZMod • single (maskToMono k) 1 := by
  induction acc with
  | nil => simp [insSort, toGM]
  | @cons hd tl ih =>
    rcases hd with ⟨k1, c1⟩
    simp only [insSort]
    split_ifs
    · simp only [toGM, List.map_cons, List.sum_cons]; abel
    · simp only [toGM, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; abel

lemma toGM_foldl_insSort (s : SVec) (acc : MVec)
    (hs : ∀ p ∈ s, ValidMono p.1) :
    toGM (s.foldl (fun a (m, c) => insSort (encodeMask m) c a) acc) =
      toGM acc + toGS s := by
  induction s generalizing acc with
  | nil => simp [toGS]
  | @cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    have hm : ValidMono m := hs (m, c) (by simp)
    have htl : ∀ p ∈ tl, ValidMono p.1 := fun p hp => hs p (by simp [hp])
    simp only [List.foldl_cons]
    rw [ih _ htl, toGM_insSort]
    have hdec := (encodeMask_spec hm).1
    have hmono : maskToMono (encodeMask m) =
        (m.filterMap fun x => if h : x < 21 then some ⟨x, h⟩ else none).toFinset := by
      simp [maskToMono, hdec]
    rw [hmono, ← listToG_valid hm]
    simp only [toGS, List.map_cons, List.sum_cons]
    abel

lemma toGM_encodeSVec (s : SVec) (hs : ∀ p ∈ s, ValidMono p.1) :
    toGM (encodeSVec s) = toGS s := by
  unfold encodeSVec
  rw [toGM_foldl_insSort s [] hs]
  simp [toGM]

lemma toGS_insertTermS (m : List ℕ) (c : F3) (s : SVec) :
    toGS (insertTermS m c s) = toGS s + c.toZMod • listToG m := by
  induction s with
  | nil =>
    cases c <;> simp [insertTermS, toGS]
  | @cons hd tl ih =>
    rcases hd with ⟨m1, c1⟩
    simp only [insertTermS]
    cases hcmp : cmpList m m1 with
    | lt =>
      cases c <;> simp only [toGS, List.map_cons, List.sum_cons, F3.toZMod] <;>
        (ext t; simp; try ring)
    | eq =>
      have hm : m = m1 := by
        have haux : ∀ a b : List ℕ, cmpList a b = .eq → a = b := by
          intro a
          induction a with
          | nil => intro b hb; cases b <;> simp [cmpList] at hb ⊢
          | @cons x xs iha =>
            intro b hb; cases b with
            | nil => simp [cmpList] at hb
            | @cons y ys =>
              simp only [cmpList] at hb
              cases hxy : compare x y <;> rw [hxy] at hb <;> simp at hb ⊢
              · exact ⟨Nat.compare_eq_eq.mp hxy, iha ys hb⟩
        exact haux m m1 hcmp
      subst hm
      have hadd : (F3.add c c1).toZMod = c.toZMod + c1.toZMod := by cases c <;> cases c1 <;> decide
      have hz0 : ∀ d : F3, toGS (match d with | .z0 => tl | _ => (m, d) :: tl) =
          toGS tl + d.toZMod • listToG m := by
        intro d; cases d <;> simp only [toGS, List.map_cons, List.sum_cons, F3.toZMod] <;>
          (ext t; simp; try ring)
      rw [hz0 (F3.add c c1), hadd]
      simp only [toGS, List.map_cons, List.sum_cons]
      ext t; simp; ring
    | gt =>
      simp only [toGS, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; abel

lemma insertTermS_preserves {P : List ℕ → Prop} (m : List ℕ) (c : F3) (s : SVec)
    (hm : P m) (hs : ∀ p ∈ s, P p.1) : ∀ p ∈ insertTermS m c s, P p.1 := by
  induction s with
  | nil =>
    cases c <;> intro p hp <;> simp [insertTermS] at hp
    · rcases hp with rfl; exact hm
    · rcases hp with rfl; exact hm
  | @cons hd tl ih =>
    rcases hd with ⟨m1, c1⟩
    simp only [insertTermS]
    cases cmpList m m1
    · cases c <;> intro p hp <;> simp at hp <;> rcases hp with rfl | hp
      · exact hs (m1, c1) (by simp)
      · exact hs p (by simp [hp])
      · exact hm
      · rcases hp with rfl | hp
        · exact hs (m1, c1) (by simp)
        · exact hs p (by simp [hp])
      · exact hm
      · rcases hp with rfl | hp
        · exact hs (m1, c1) (by simp)
        · exact hs p (by simp [hp])
    · cases F3.add c c1 <;> intro p hp <;> simp at hp
      · exact hs p (by simp [hp])
      · rcases hp with rfl | hp
        · exact hs (m1, c1) (by simp)
        · exact hs p (by simp [hp])
      · rcases hp with rfl | hp
        · exact hs (m1, c1) (by simp)
        · exact hs p (by simp [hp])
    · intro p hp; simp at hp; rcases hp with rfl | hp
      · exact hs (m1, c1) (by simp)
      · exact ih (fun q hq => hs q (by simp [hq])) p hp

lemma listToG_odd_of_length {m : List ℕ} (hm : ValidMono m) (ho : m.length % 2 = 1) :
    ∀ s : Mono, s.card % 2 ≠ 1 → listToG m s = 0 := by
  rw [listToG_valid hm]
  intro s hs
  by_cases heq : s = (m.filterMap fun x => if h : x < 21 then some ⟨x, h⟩ else none).toFinset
  · subst heq
    exfalso; apply hs
    have hcard : (m.filterMap fun x => if h : x < 21 then some (⟨x, h⟩ : Fin 21) else none).toFinset.card = m.length := by
      clear hs ho
      induction m with
      | nil => simp
      | @cons x xs ih =>
        have hx21 : x < 21 := hm.2 x (by simp)
        have hxs : ValidMono xs := ⟨(List.pairwise_cons.mp hm.1).2, fun y hy => hm.2 y (by simp [hy])⟩
        have hnot : (⟨x, hx21⟩ : Fin 21) ∉
            (xs.filterMap fun y => if h : y < 21 then some (⟨y, h⟩ : Fin 21) else none).toFinset := by
          simp only [List.mem_toFinset, List.mem_filterMap, not_exists, not_and]
          intro y hy; split_ifs with hy21
          · intro hf; have := (List.pairwise_cons.mp hm.1).1 y hy
            cases hf; omega
          · simp
        simp [List.filterMap_cons, dif_pos hx21, Finset.card_insert_of_notMem hnot, ih hxs]
    rw [hcard]; exact ho
  · simp [single, heq]

lemma gmul_eFin_self (x : Fin 21) (g : G) : gmul (eFin x) (gmul (eFin x) g) = 0 := by
  rw [← gmul_assoc]
  have hx : ∀ s, s.card % 2 ≠ 1 → eFin x s = 0 := by
    intro s hs; by_cases h : s = {x}
    · subst h; simp at hs
    · simp [eFin, single, h]
  rw [gmul_odd_self hx, zero_gmul]

lemma eFin_odd (x : Fin 21) : ∀ s : Mono, s.card % 2 ≠ 1 → eFin x s = 0 := by
  intro s hs; by_cases h : s = {x}
  · subst h; simp at hs
  · simp [eFin, single, h]

lemma insertMono_mem (x : ℕ) (m zs : List ℕ) (p : Bool)
    (h : insertMono x m = some (zs, p)) : ∀ z ∈ zs, z = x ∨ z ∈ m := by
  induction m generalizing zs p with
  | nil =>
    simp [insertMono] at h; rcases h with ⟨rfl, _⟩; intro z hz; simp at hz; exact Or.inl hz
  | @cons w ws ih =>
    by_cases heq : x = w
    · simp [insertMono, heq] at h
    · by_cases hlt : x < w
      · simp [insertMono, heq, hlt] at h; rcases h with ⟨rfl, _⟩
        intro z hz; simp only [List.mem_cons] at hz
        rcases hz with rfl | rfl | hz
        · exact Or.inl rfl
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem w hz)
      · simp only [insertMono, if_neg heq, if_neg hlt] at h
        cases hw' : insertMono x ws with
        | none => simp [hw'] at h
        | some res =>
          rcases res with ⟨zs', p'⟩
          simp only [hw', Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, _⟩
          intro z hz; simp at hz
          rcases hz with rfl | hz
          · exact Or.inr (by simp)
          · rcases ih zs' p' hw' z hz with rfl | hzw
            · exact Or.inl rfl
            · exact Or.inr (by simp [hzw])

lemma insertMono_spec (x : ℕ) (hx : x < 21) (m : List ℕ) (hm : ValidMono m) :
    match insertMono x m with
    | none => gmul (eFin ⟨x, hx⟩) (listToG m) = 0
    | some (zs, p) => ValidMono zs ∧ zs.length = m.length + 1 ∧
        (if p then (-1 : ZMod 3) else 1) • listToG zs = gmul (eFin ⟨x, hx⟩) (listToG m) := by
  induction m with
  | nil =>
    refine ⟨⟨List.pairwise_singleton _ _, fun z hz => by simp at hz; subst hz; exact hx⟩, rfl, ?_⟩
    simp [insertMono, listToG, natToG, hx, gmul_one_right]
  | @cons y ys ih =>
    have hy : y < 21 := hm.2 y (by simp)
    have hys : ValidMono ys := ⟨(List.pairwise_cons.mp hm.1).2, fun z hz => hm.2 z (by simp [hz])⟩
    have ih' := ih hys
    simp only [insertMono]
    split_ifs with heq hlt
    · subst heq; simp only [listToG, natToG, dif_pos hx]; exact gmul_eFin_self _ _
    · refine ⟨⟨List.pairwise_cons.mpr ⟨fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hlt
          · exact lt_trans hlt ((List.pairwise_cons.mp hm.1).1 z hz), hm.1⟩,
        fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hx
          · exact hm.2 z hz⟩, rfl, ?_⟩
      simp [listToG, natToG, dif_pos hx, dif_pos hy]
    · cases him : insertMono x ys with
      | none =>
        simp only [him] at ih'
        simp only [Option.map_none, listToG, natToG, dif_pos hy]
        have hanti : gmul (eFin ⟨x, hx⟩) (gmul (eFin ⟨y, hy⟩) (listToG ys)) =
            -gmul (eFin ⟨y, hy⟩) (gmul (eFin ⟨x, hx⟩) (listToG ys)) := by
          rw [← gmul_assoc, ← gmul_assoc, gmul_odd_anticomm (eFin_odd ⟨x, hx⟩) (eFin_odd ⟨y, hy⟩), neg_gmul]
        rw [hanti, ih', gmul_zero, neg_zero]
      | some res =>
        rcases res with ⟨zs, p⟩
        simp only [him] at ih'
        rcases ih' with ⟨hzs_v, hzs_len, hzs_eq⟩
        simp only [Option.map_some]
        have hpw : (y :: zs).Pairwise (· < ·) := by
          rw [List.pairwise_cons]
          refine ⟨fun z hz => ?_, hzs_v.1⟩
          rcases insertMono_mem x ys zs p him z hz with rfl | hzy
          · exact Nat.lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          · exact (List.pairwise_cons.mp hm.1).1 z hzy
        refine ⟨⟨hpw, fun z hz => by simp at hz; rcases hz with rfl | hz; exact hy; exact hzs_v.2 z hz⟩,
          by simp [hzs_len], ?_⟩
        simp only [listToG, natToG, dif_pos hy]
        have hneg : (if !p then (-1 : ZMod 3) else 1) = -(if p then (-1 : ZMod 3) else 1) := by
          cases p <;> decide
        have hanti : gmul (eFin ⟨x, hx⟩) (gmul (eFin ⟨y, hy⟩) (listToG ys)) =
            -gmul (eFin ⟨y, hy⟩) (gmul (eFin ⟨x, hx⟩) (listToG ys)) := by
          rw [← gmul_assoc, ← gmul_assoc, gmul_odd_anticomm (eFin_odd ⟨x, hx⟩) (eFin_odd ⟨y, hy⟩), neg_gmul]
        rw [hanti, ← hzs_eq, gmul_smul, hneg, neg_smul]

lemma insertTwo_spec (i j : ℕ) (hi : i < 21) (hj : j < 21) (m : List ℕ) (hm : ValidMono m) :
    match insertTwo i j m with
    | none => gmul (eFin ⟨i, hi⟩) (gmul (eFin ⟨j, hj⟩) (listToG m)) = 0
    | some (zs, p) => ValidMono zs ∧ zs.length = m.length + 2 ∧
        (if p then (-1 : ZMod 3) else 1) • listToG zs =
          gmul (eFin ⟨i, hi⟩) (gmul (eFin ⟨j, hj⟩) (listToG m)) := by
  have h1 := insertMono_spec j hj m hm
  simp only [insertTwo]
  cases hm1 : insertMono j m with
  | none =>
    simp only [hm1] at h1 ⊢
    rw [h1, gmul_zero]
  | some r1 =>
    rcases r1 with ⟨m1, p1⟩
    simp only [hm1] at h1 ⊢
    rcases h1 with ⟨hm1_v, hm1_len, hm1_eq⟩
    have h2 := insertMono_spec i hi m1 hm1_v
    cases hm2 : insertMono i m1 with
    | none =>
      simp only [hm2] at h2 ⊢
      have : gmul (eFin ⟨i, hi⟩) (gmul (eFin ⟨j, hj⟩) (listToG m)) =
          (if p1 then (-1 : ZMod 3) else 1) • gmul (eFin ⟨i, hi⟩) (listToG m1) := by
        rw [← hm1_eq, gmul_smul]
      rw [this, h2, smul_zero]
    | some r2 =>
      rcases r2 with ⟨m2, p2⟩
      simp only [hm2] at h2 ⊢
      rcases h2 with ⟨hm2_v, hm2_len, hm2_eq⟩
      refine ⟨hm2_v, by omega, ?_⟩
      have hsign : (if xor p1 p2 then (-1 : ZMod 3) else 1) =
          (if p1 then (-1 : ZMod 3) else 1) * (if p2 then (-1 : ZMod 3) else 1) := by
        cases p1 <;> cases p2 <;> decide
      rw [hsign, mul_smul, hm2_eq, ← gmul_smul, hm1_eq]

lemma gmul_list_sum_right (f : G) (l : List G) :
    gmul f l.sum = (l.map (gmul f)).sum := by
  induction l with
  | nil => simp [gmul_zero]
  | @cons x xs ih => simp only [List.sum_cons, List.map_cons, gmul_add, ih]

lemma derivMono_tail_eq (x : ℕ) (hx : x < 21) (l : List (List ℕ × Bool))
    (hl : ∀ p ∈ l, ValidMono p.1) :
    ((l.filterMap fun (ys, q) =>
      (insertMono x ys).map fun (zs, p) => (zs, xor p q)).map fun (zs, q) =>
        (if q then (-1 : ZMod 3) else 1) • listToG zs).sum =
      gmul (eFin ⟨x, hx⟩) ((l.map fun (zs, q) => (if q then (-1 : ZMod 3) else 1) • listToG zs).sum) := by
  induction l with
  | nil => simp [gmul_zero]
  | @cons hd tl ihtl =>
    rcases hd with ⟨ys, q⟩
    have hys := hl (ys, q) (by simp)
    have ihtl' := ihtl (fun p hp => hl p (by simp [hp]))
    have hins := insertMono_spec x hx ys hys
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons, gmul_add] at ihtl' ⊢
    cases him : insertMono x ys with
    | none =>
      simp only [him] at hins
      simp only [Option.map_none]
      rw [ihtl', gmul_smul, hins, smul_zero, zero_add]
    | some res =>
      rcases res with ⟨zs, p⟩
      simp only [him] at hins
      simp only [Option.map_some, List.map_cons, List.sum_cons]
      rw [ihtl']
      have hsign : (if xor p q then (-1 : ZMod 3) else 1) =
          (if q then (-1 : ZMod 3) else 1) * (if p then (-1 : ZMod 3) else 1) := by
        cases p <;> cases q <;> decide
      rw [hsign, mul_smul, hins.2.2, gmul_smul]

lemma derivMono_spec (m : List ℕ) (hm : ValidMono m) :
    (∀ p ∈ derivMono m, ValidMono p.1 ∧ p.1.length = m.length) ∧
    ((derivMono m).map fun (zs, q) => (if q then (-1 : ZMod 3) else 1) • listToG zs).sum =
      deriv (listToG m) := by
  induction m with
  | nil =>
    simp [derivMono, listToG, deriv_gOne]
  | @cons x xs ih =>
    have hx : x < 21 := hm.2 x (by simp)
    have hxs : ValidMono xs := ⟨(List.pairwise_cons.mp hm.1).2, fun z hz => hm.2 z (by simp [hz])⟩
    obtain ⟨ih_v, ih_eq⟩ := ih hxs
    simp only [derivMono]
    set tail := (derivMono xs).filterMap fun (ys, q) =>
      (insertMono x ys).map fun (zs, p) => (zs, xor p q)
    have htail_v : ∀ p ∈ tail, ValidMono p.1 ∧ p.1.length = xs.length + 1 := by
      intro r hr
      simp only [tail, List.mem_filterMap] at hr
      rcases hr with ⟨⟨ys, q⟩, hmem, hr⟩
      have hys := ih_v (ys, q) hmem
      have hins := insertMono_spec x hx ys hys.1
      cases him : insertMono x ys with
      | none => simp [him] at hr
      | some res =>
        rcases res with ⟨zs, p⟩
        simp only [him, Option.map_some] at hr
        cases hr; simp only [him] at hins
        rcases hins with ⟨hzs_v, hzs_len, _⟩
        have hlen_ys : ys.length = xs.length := hys.2
        dsimp only
        exact ⟨hzs_v, by omega⟩
    have htail_eq : (tail.map fun (zs, q) => (if q then (-1 : ZMod 3) else 1) • listToG zs).sum =
        gmul (eFin ⟨x, hx⟩) (deriv (listToG xs)) := by
      rw [← ih_eq]
      exact derivMono_tail_eq x hx (derivMono xs) (fun p hp => (ih_v p hp).1)
    have hderiv_step : deriv (listToG (x :: xs)) =
        gmul (deriv (eFin ⟨x, hx⟩)) (listToG xs) + gmul (eFin ⟨x, hx⟩) (deriv (listToG xs)) := by
      simp only [listToG, natToG, dif_pos hx]
      exact deriv_gmul (eFin ⟨x, hx⟩) (listToG xs)
    have hderiv_e : deriv (eFin ⟨x, hx⟩) =
        match dNat x with | none => 0 | some j => natToG j := by
      rw [deriv_eFin]
      simp only [dNat, dFin]
      split_ifs with hlt
      · simp [natToG, hlt]
      · rfl
    rw [hderiv_step, hderiv_e, ← htail_eq]
    cases hd : dNat x with
    | none =>
      constructor
      · simp only [hd]; exact htail_v
      · simp only [hd, zero_gmul, zero_add]
    | some j =>
      have hj : j < 21 := by simp [dNat] at hd; omega
      have hj_eq : natToG j = eFin ⟨j, hj⟩ := by simp [natToG, hj]
      have hinsj := insertMono_spec j hj xs hxs
      cases himj : insertMono j xs with
      | none =>
        simp only [hd, himj] at hinsj ⊢
        rw [hj_eq, hinsj, zero_add]
        exact ⟨htail_v, rfl⟩
      | some res =>
        rcases res with ⟨zs, p⟩
        simp only [hd, himj] at hinsj ⊢
        constructor
        · intro r hr; simp at hr; rcases hr with rfl | hr
          · exact ⟨hinsj.1, by simp [hinsj.2.1]⟩
          · exact htail_v r hr
        · simp only [List.map_cons, List.sum_cons]
          rw [hj_eq, ← hinsj.2.2]

lemma foldl_toGS {α : Type} {Inv : List ℕ → Prop} (l : List α) (init : SVec)
    (step : SVec → α → SVec) (fn : α → G)
    (hinit : ∀ p ∈ init, Inv p.1)
    (hstep : ∀ acc, ∀ x ∈ l, (∀ p ∈ acc, Inv p.1) →
      (∀ p ∈ step acc x, Inv p.1) ∧ toGS (step acc x) = toGS acc + fn x) :
    (∀ p ∈ l.foldl step init, Inv p.1) ∧
    toGS (l.foldl step init) = toGS init + (l.map fn).sum := by
  induction l generalizing init with
  | nil => exact ⟨fun p hp => hinit p hp, by simp⟩
  | @cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hx := hstep init x (by simp) hinit
    obtain ⟨h1, h2⟩ := ih (step init x) hx.1 fun acc y hy => hstep acc y (by simp [hy])
    refine ⟨h1, ?_⟩
    rw [h2, hx.2, add_assoc]

lemma F3_toZMod_neg (c : F3) : c.neg.toZMod = -c.toZMod := by cases c <;> decide

lemma assocOddGenS_spec (a : SVec) (u v : ℕ) (hu : u < 7) (hv : v < 7)
    (ha_v : ∀ p ∈ a, ValidMono p.1 ∧ p.1.length % 2 = 1) :
    (∀ p ∈ assocOddGenS a u v, ValidMono p.1 ∧ p.1.length % 2 = 1) ∧
    toGS (assocOddGenS a u v) = algAssoc (toGS a) (eFin ⟨u, by omega⟩) (eFin ⟨v, by omega⟩) := by
  set U : Fin 21 := ⟨u, by omega⟩
  set V : Fin 21 := ⟨v, by omega⟩
  set U7 : Fin 21 := ⟨u + 7, by omega⟩
  set V7 : Fin 21 := ⟨v + 7, by omega⟩
  have ha_odd : ∀ s, s.card % 2 ≠ 1 → toGS a s = 0 := by
    intro s hs
    clear hu hv U V U7 V7
    induction a with
    | nil => rfl
    | @cons p ps ih =>
      rcases p with ⟨m, c⟩
      have hm := ha_v (m, c) (by simp)
      simp only [toGS, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ih ⊢
      rw [listToG_odd_of_length hm.1 hm.2 s hs, ih (fun q hq => ha_v q (by simp [hq]))]
      simp
  have ht1 := @foldl_toGS _ (fun m => ValidMono m ∧ m.length % 2 = 1) a ([] : SVec)
    (fun acc (m, c) =>
      let acc1 := match insertTwo u (v + 7) m with
        | none => acc | some (m1, s) => insertTermS m1 (if s then F3.neg c else c) acc
      match insertTwo v (u + 7) m with
      | none => acc1 | some (m2, s) => insertTermS m2 (if s then c else F3.neg c) acc1)
    (fun (m, c) => c.toZMod • gmul (eFin U) (gmul (eFin V7) (listToG m)) -
      c.toZMod • gmul (eFin V) (gmul (eFin U7) (listToG m)))
    (by simp)
    (by
      intro acc ⟨m, c⟩ hmem hacc
      dsimp only
      have hm := ha_v (m, c) hmem
      have huv7 := insertTwo_spec u (v + 7) (by omega) (by omega) m hm.1
      have hvu7 := insertTwo_spec v (u + 7) (by omega) (by omega) m hm.1
      have hacc1_inv : ∀ p ∈ (match insertTwo u (v + 7) m with
          | none => acc | some (m1, s) => insertTermS m1 (if s then F3.neg c else c) acc),
          ValidMono p.1 ∧ p.1.length % 2 = 1 := by
        cases hm1 : insertTwo u (v + 7) m with
        | none => exact hacc
        | some r1 =>
          rcases r1 with ⟨m1, s1⟩; simp only [hm1] at huv7
          have hlen_m : m.length % 2 = 1 := hm.2
          have hlen_m1 : m1.length = m.length + 2 := huv7.2.1
          have h_inv1 : ValidMono m1 ∧ m1.length % 2 = 1 := ⟨huv7.1, by omega⟩
          exact @insertTermS_preserves (fun m => ValidMono m ∧ m.length % 2 = 1) m1 _ acc h_inv1 hacc
      have hacc1_eq : toGS (match insertTwo u (v + 7) m with
          | none => acc | some (m1, s) => insertTermS m1 (if s then F3.neg c else c) acc) =
          toGS acc + c.toZMod • gmul (eFin U) (gmul (eFin V7) (listToG m)) := by
        cases hm1 : insertTwo u (v + 7) m with
        | none => simp only [hm1] at huv7; rw [huv7, smul_zero, add_zero]
        | some r1 =>
          rcases r1 with ⟨m1, s1⟩; simp only [hm1] at huv7
          rw [toGS_insertTermS]
          have hsc : (if s1 then F3.neg c else c).toZMod = c.toZMod * (if s1 then (-1 : ZMod 3) else 1) := by
            cases s1 <;> simp [F3_toZMod_neg]
          rw [hsc, mul_smul, huv7.2.2]
      refine ⟨?_, ?_⟩
      · cases hm2 : insertTwo v (u + 7) m with
        | none => exact hacc1_inv
        | some r2 =>
          rcases r2 with ⟨m2, s2⟩; simp only [hm2] at hvu7
          have hlen_m : m.length % 2 = 1 := hm.2
          have hlen_m2 : m2.length = m.length + 2 := hvu7.2.1
          have h_inv2 : ValidMono m2 ∧ m2.length % 2 = 1 := ⟨hvu7.1, by omega⟩
          exact @insertTermS_preserves (fun m => ValidMono m ∧ m.length % 2 = 1) m2 _ _ h_inv2 hacc1_inv
      · cases hm2 : insertTwo v (u + 7) m with
        | none =>
          simp only [hm2] at hvu7; rw [hacc1_eq, hvu7, smul_zero, sub_zero]
        | some r2 =>
          rcases r2 with ⟨m2, s2⟩; simp only [hm2] at hvu7
          rw [toGS_insertTermS, hacc1_eq]
          have hsc : (if s2 then c else F3.neg c).toZMod = - (c.toZMod * (if s2 then (-1 : ZMod 3) else 1)) := by
            cases s2 <;> simp [F3_toZMod_neg]
          rw [hsc, neg_smul, mul_smul, hvu7.2.2]
          ext s; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring)
  have hda := @foldl_toGS _ (fun m => ValidMono m ∧ m.length % 2 = 1) a ([] : SVec)
    (fun acc (m, c) => (derivMono m).foldl (fun acc2 (m3, s) =>
      insertTermS m3 (if s then F3.neg c else c) acc2) acc)
    (fun (m, c) => c.toZMod • deriv (listToG m))
    (by simp)
    (by
      intro acc ⟨m, c⟩ hmem hacc
      dsimp only
      have hm := ha_v (m, c) hmem
      have hdm := derivMono_spec m hm.1
      have hf := @foldl_toGS _ (fun m => ValidMono m ∧ m.length % 2 = 1) (derivMono m) acc
        (fun acc2 (m3, s) => insertTermS m3 (if s then F3.neg c else c) acc2)
        (fun (m3, s) => c.toZMod • ((if s then (-1 : ZMod 3) else 1) • listToG m3))
        hacc
        (by
          intro acc2 ⟨m3, s⟩ hm3 hacc2
          dsimp only
          have hm3' := hdm.1 (m3, s) hm3
          have hlen_m : m.length % 2 = 1 := hm.2
          have hlen_m3 : m3.length = m.length := hm3'.2
          have h_inv3 : ValidMono m3 ∧ m3.length % 2 = 1 := ⟨hm3'.1, by omega⟩
          refine ⟨@insertTermS_preserves (fun m => ValidMono m ∧ m.length % 2 = 1) m3 _ acc2 h_inv3 hacc2, ?_⟩
          rw [toGS_insertTermS]
          have hsc : (if s then F3.neg c else c).toZMod = c.toZMod * (if s then (-1 : ZMod 3) else 1) := by
            cases s <;> simp [F3_toZMod_neg]
          rw [hsc, mul_smul])
      refine ⟨hf.1, ?_⟩
      rw [hf.2, ← hdm.2]
      congr 1
      clear hf hdm hacc hm
      induction (derivMono m) with
      | nil => simp
      | @cons p ps ih =>
        rcases p with ⟨m3, s⟩
        simp only [List.map_cons, List.sum_cons, ih]
        ext t; cases s <;> simp [Pi.smul_apply, smul_eq_mul] <;> ring)
  set t1 := a.foldl (fun acc (m, c) =>
    let acc1 := match insertTwo u (v + 7) m with
      | none => acc | some (m1, s) => insertTermS m1 (if s then F3.neg c else c) acc
    let acc2 := match insertTwo v (u + 7) m with
      | none => acc1 | some (m2, s) => insertTermS m2 (if s then c else F3.neg c) acc1
    acc2) ([] : SVec)
  set da := a.foldl (fun acc (m, c) => (derivMono m).foldl (fun acc2 (m3, s) =>
    insertTermS m3 (if s then F3.neg c else c) acc2) acc) ([] : SVec)
  have ht2 := @foldl_toGS _ (fun m => ValidMono m ∧ m.length % 2 = 1) da t1
    (fun acc (m, c) => match insertTwo u v m with
      | none => acc | some (m4, s) => insertTermS m4 (if s then F3.neg c else c) acc)
    (fun (m, c) => c.toZMod • gmul (eFin U) (gmul (eFin V) (listToG m)))
    ht1.1
    (by
      intro acc ⟨m, c⟩ hmem hacc
      dsimp only
      have hm := hda.1 (m, c) hmem
      have huv := insertTwo_spec u v (by omega) (by omega) m hm.1
      cases hm4 : insertTwo u v m with
      | none =>
        simp only [hm4] at huv
        exact ⟨hacc, by rw [huv, smul_zero, add_zero]⟩
      | some r4 =>
        rcases r4 with ⟨m4, s4⟩; simp only [hm4] at huv
        have hlen_m : m.length % 2 = 1 := hm.2
        have hlen_m4 : m4.length = m.length + 2 := huv.2.1
        have h_inv4 : ValidMono m4 ∧ m4.length % 2 = 1 := ⟨huv.1, by omega⟩
        refine ⟨@insertTermS_preserves (fun m => ValidMono m ∧ m.length % 2 = 1) m4 _ acc h_inv4 hacc, ?_⟩
        rw [toGS_insertTermS]
        have hsc : (if s4 then F3.neg c else c).toZMod = c.toZMod * (if s4 then (-1 : ZMod 3) else 1) := by
          cases s4 <;> simp [F3_toZMod_neg]
        rw [hsc, mul_smul, huv.2.2])
  refine ⟨ht2.1, ?_⟩
  have hsum_t1 : (a.map fun (m, c) =>
      c.toZMod • gmul (eFin U) (gmul (eFin V7) (listToG m)) -
      c.toZMod • gmul (eFin V) (gmul (eFin U7) (listToG m))).sum =
      gmul (eFin U) (gmul (eFin V7) (toGS a)) - gmul (eFin V) (gmul (eFin U7) (toGS a)) := by
    clear ht1 ht2 hda ha_odd
    induction a with
    | nil => simp [toGS, gmul_zero]
    | @cons p ps ih =>
      rcases p with ⟨m, c⟩
      have ih' := ih (fun q hq => ha_v q (by simp [hq]))
      simp only [toGS, List.map_cons, List.sum_cons] at ih' ⊢
      rw [gmul_add, gmul_add, gmul_add, gmul_add, gmul_smul, gmul_smul, gmul_smul, gmul_smul, ih']
      ext s; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hsum_da : (a.map fun (m, c) => c.toZMod • deriv (listToG m)).sum = deriv (toGS a) := by
    clear ht1 ht2 hda ha_odd hsum_t1
    induction a with
    | nil => simp [toGS, deriv_zero]
    | @cons p ps ih =>
      rcases p with ⟨m, c⟩
      have ih' := ih (fun q hq => ha_v q (by simp [hq]))
      simp only [toGS, List.map_cons, List.sum_cons] at ih' ⊢
      rw [deriv_add, deriv_smul, ← ih']
  have hsum_t2 : (da.map fun (m, c) => c.toZMod • gmul (eFin U) (gmul (eFin V) (listToG m))).sum =
      gmul (eFin U) (gmul (eFin V) (toGS da)) := by
    clear ht1 ht2 hda ha_odd hsum_t1 hsum_da
    induction da with
    | nil => simp [toGS, gmul_zero]
    | @cons p ps ih =>
      rcases p with ⟨m, c⟩
      simp only [toGS, List.map_cons, List.sum_cons] at ih ⊢
      rw [gmul_add, gmul_add, gmul_smul, gmul_smul, ← ih]
  have htotal : toGS (assocOddGenS a u v) =
      gmul (eFin U) (gmul (eFin V7) (toGS a)) - gmul (eFin V) (gmul (eFin U7) (toGS a)) +
      gmul (eFin U) (gmul (eFin V) (deriv (toGS a))) := by
    change toGS (da.foldl _ t1) = _
    rw [ht2.2, ht1.2, hsum_t1, hsum_t2, hda.2, hsum_da]
    simp [toGS]
  rw [htotal]
  have hdu : deriv (eFin U) = eFin U7 := by
    rw [deriv_eFin]; have hlt : U.val + 7 < 21 := by dsimp [U]; omega
    simp [dFin, hlt, U, U7]
  have hdv : deriv (eFin V) = eFin V7 := by
    rw [deriv_eFin]; have hlt : V.val + 7 < 21 := by dsimp [V]; omega
    simp [dFin, hlt, V, V7]
  have he_uv : ∀ s, s.card % 2 ≠ 0 → (gmul (eFin U) (eFin V7) - gmul (eFin U7) (eFin V)) s = 0 := by
    intro s hs; simp only [Pi.sub_apply]
    rw [gmul_parity_odd_odd (eFin_odd U) (eFin_odd V7) s hs,
        gmul_parity_odd_odd (eFin_odd U7) (eFin_odd V) s hs, sub_self]
  have he_au : ∀ s, s.card % 2 ≠ 0 → (gmul (toGS a) (eFin U7) - gmul (deriv (toGS a)) (eFin U)) s = 0 := by
    intro s hs; simp only [Pi.sub_apply]
    rw [gmul_parity_odd_odd ha_odd (eFin_odd U7) s hs,
        gmul_parity_odd_odd (deriv_parity_odd ha_odd) (eFin_odd U) s hs, sub_self]
  simp only [algAssoc]
  rw [smul_odd_odd (eFin_odd U) (eFin_odd V), hdu, hdv]
  rw [smul_even_right (toGS a) he_uv]
  rw [smul_odd_odd ha_odd (eFin_odd U), hdu]
  rw [smul_even_left he_au]
  rw [gmul_sub, sub_gmul]
  rw [← gmul_even_comm (gmul_parity_odd_odd (eFin_odd U) (eFin_odd V7)) (toGS a)]
  rw [← gmul_even_comm (gmul_parity_odd_odd (eFin_odd U7) (eFin_odd V)) (toGS a)]
  rw [gmul_assoc (eFin U) (eFin V7) (toGS a)]
  rw [gmul_assoc (eFin U7) (eFin V) (toGS a)]
  rw [gmul_odd_anticomm ha_odd (eFin_odd U7), neg_gmul, gmul_assoc (eFin U7) (toGS a) (eFin V)]
  rw [gmul_odd_anticomm ha_odd (eFin_odd V), gmul_neg, neg_neg]
  rw [gmul_even_comm (gmul_parity_odd_odd (deriv_parity_odd ha_odd) (eFin_odd U)) (eFin V)]
  rw [gmul_odd_anticomm (deriv_parity_odd ha_odd) (eFin_odd U), gmul_neg]
  rw [← gmul_assoc (eFin V) (eFin U) (deriv (toGS a)), gmul_odd_anticomm (eFin_odd V) (eFin_odd U)]
  rw [neg_gmul, gmul_assoc (eFin U) (eFin V) (deriv (toGS a)), neg_neg]
  ext s; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hvu7' : gmul (eFin V) (gmul (eFin U7) (toGS a)) = -gmul (eFin U7) (gmul (eFin V) (toGS a)) := by
    rw [← gmul_assoc, ← gmul_assoc, gmul_odd_anticomm (eFin_odd V) (eFin_odd U7), neg_gmul]
  rw [hvu7']; simp only [Pi.neg_apply]
  exact sub_eq_zero.mp (calc
    gmul (eFin U) (gmul (eFin V7) (toGS a)) s - -gmul (eFin U7) (gmul (eFin V) (toGS a)) s +
        gmul (eFin U) (gmul (eFin V) (deriv (toGS a))) s -
      (gmul (eFin U) (gmul (eFin V7) (toGS a)) s - gmul (eFin U7) (gmul (eFin V) (toGS a)) s -
        (gmul (eFin U7) (gmul (eFin V) (toGS a)) s - gmul (eFin U) (gmul (eFin V) (deriv (toGS a))) s))
      = 3 * gmul (eFin U7) (gmul (eFin V) (toGS a)) s := by ring
    _ = 0 := by rw [h3, zero_mul])

-- 7. Degree checks, inner product, and checkDualFast correctness

lemma validMono_card {m : List ℕ} (hm : ValidMono m) :
    (m.filterMap fun x => if h : x < 21 then some (⟨x, h⟩ : Fin 21) else none).toFinset.card = m.length := by
  induction m with
  | nil => simp
  | @cons x xs ih =>
    have hx21 : x < 21 := hm.2 x (by simp)
    have hxs : ValidMono xs := ⟨(List.pairwise_cons.mp hm.1).2, fun y hy => hm.2 y (by simp [hy])⟩
    have hnot : (⟨x, hx21⟩ : Fin 21) ∉
        (xs.filterMap fun y => if h : y < 21 then some (⟨y, h⟩ : Fin 21) else none).toFinset := by
      simp only [List.mem_toFinset, List.mem_filterMap, not_exists, not_and]
      intro y hy; split_ifs with hy21
      · intro hf; have := (List.pairwise_cons.mp hm.1).1 y hy; cases hf; omega
      · simp
    simp [dif_pos hx21, Finset.card_insert_of_notMem hnot, ih hxs]

lemma decodeMask_card (m : ℕ) : (maskToMono m).card = (decodeMask m).length :=
  validMono_card (decodeMask_valid m)

lemma list_eq_of_pairwise_lt {l1 l2 : List ℕ}
    (h1 : l1.Pairwise (· < ·)) (h2 : l2.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs => exfalso; have : b ∈ ([] : List ℕ) := (hmem b).mpr (by simp); simp at this
  | @cons a as ih =>
    cases l2 with
    | nil => exfalso; have : a ∈ ([] : List ℕ) := (hmem a).mp (by simp); simp at this
    | @cons b bs =>
      have hab : a = b := by
        have ha2 : a ∈ b :: bs := (hmem a).mp (by simp)
        have hb1 : b ∈ a :: as := (hmem b).mpr (by simp)
        rcases List.mem_cons.mp ha2 with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb1 with hba | hb_as
          · exact hba.symm
          · have hlt1 : b < a := (List.pairwise_cons.mp h2).1 a ha_bs
            have hlt2 : a < b := (List.pairwise_cons.mp h1).1 b hb_as
            omega
      subst hab
      congr 1
      apply ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
      intro x
      constructor
      · intro hx
        have hx2 : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx2 with rfl | hx_bs
        · have := (List.pairwise_cons.mp h1).1 _ hx; omega
        · exact hx_bs
      · intro hx
        have hx1 : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hx1 with rfl | hx_as
        · have := (List.pairwise_cons.mp h2).1 _ hx; omega
        · exact hx_as

lemma maskToMono_inj {m1 m2 : ℕ} (hm1 : m1 < 2097152) (hm2 : m2 < 2097152)
    (heq : maskToMono m1 = maskToMono m2) : m1 = m2 := by
  have hv1 := decodeMask_valid m1
  have hv2 := decodeMask_valid m2
  have hmem : ∀ x, x ∈ decodeMask m1 ↔ x ∈ decodeMask m2 := by
    intro x
    by_cases hx : x < 21
    · have hiff : (⟨x, hx⟩ : Fin 21) ∈ maskToMono m1 ↔ (⟨x, hx⟩ : Fin 21) ∈ maskToMono m2 := by
        rw [heq]
      simp only [maskToMono, List.mem_toFinset, List.mem_filterMap] at hiff
      constructor <;> intro hxin
      · have hL : ∃ a ∈ decodeMask m1, (if h : a < 21 then some ⟨a, h⟩ else none) = some (⟨x, hx⟩ : Fin 21) :=
          ⟨x, hxin, by rw [dif_pos hx]⟩
        rcases hiff.mp hL with ⟨a, ha2, haeq⟩
        split_ifs at haeq with ha21
        · cases haeq; exact ha2
      · have hR : ∃ a ∈ decodeMask m2, (if h : a < 21 then some ⟨a, h⟩ else none) = some (⟨x, hx⟩ : Fin 21) :=
          ⟨x, hxin, by rw [dif_pos hx]⟩
        rcases hiff.mpr hR with ⟨a, ha1, haeq⟩
        split_ifs at haeq with ha21
        · cases haeq; exact ha1
    · exact ⟨fun h => absurd (hv1.2 x h) hx, fun h => absurd (hv2.2 x h) hx⟩
  have hd : decodeMask m1 = decodeMask m2 := list_eq_of_pairwise_lt hv1.1 hv2.1 hmem
  calc m1 = encodeMask (decodeMask m1) := (encodeMask_decodeMask hm1).symm
    _ = encodeMask (decodeMask m2) := by rw [hd]
    _ = m2 := encodeMask_decodeMask hm2

lemma checkMVecDeg_spec {d : ℕ} {xs : List MVec} (h : checkMVecDeg d xs = true) :
    ∀ v ∈ xs, (∀ p ∈ v, p.1 < 2097152 ∧ (decodeMask p.1).length = d) ∧ Homog d (toGM v) := by
  intro v hv
  simp only [checkMVecDeg, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  have hv_all := h v hv
  refine ⟨fun p hp => hv_all p hp, ?_⟩
  clear h hv
  induction v with
  | nil => intro s _; simp [toGM]
  | @cons p ps ih =>
    rcases p with ⟨m, c⟩
    have hp0 := hv_all (m, c) (by simp)
    have hps := ih (fun q hq => hv_all q (by simp [hq]))
    simp only [toGM, List.map_cons, List.sum_cons]
    refine Homog.add ?_ hps
    refine Homog.smul_scalar _ (Homog.single_of_card ?_ 1)
    rw [decodeMask_card, hp0.2]

lemma mvecEq_iff (a b : MVec) : mvecEq a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [mvecEq]
  | @cons x xs ih =>
    cases b with
    | nil => simp [mvecEq]
    | @cons y ys =>
      rcases x with ⟨m1, c1⟩; rcases y with ⟨m2, c2⟩
      simp only [mvecEq, Bool.and_eq_true, beq_iff_eq, F3.beq_iff, ih ys]
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
      · intro h; cases h; exact ⟨⟨rfl, rfl⟩, rfl⟩

lemma listMVecEq_iff (a b : List MVec) : listMVecEq a b = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [listMVecEq]
  | @cons x xs ih =>
    cases b with
    | nil => simp [listMVecEq]
    | @cons y ys =>
      simp only [listMVecEq, Bool.and_eq_true, mvecEq_iff, ih ys]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; cases h; exact ⟨rfl, rfl⟩

def innerProd (f g : G) : ZMod 3 := ∑ s : Mono, f s * g s

lemma innerProd_zero_left (g : G) : innerProd 0 g = 0 := by simp [innerProd]
lemma innerProd_zero_right (f : G) : innerProd f 0 = 0 := by simp [innerProd]

lemma innerProd_add_left (f1 f2 g : G) : innerProd (f1 + f2) g = innerProd f1 g + innerProd f2 g := by
  simp only [innerProd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma innerProd_add_right (f g1 g2 : G) : innerProd f (g1 + g2) = innerProd f g1 + innerProd f g2 := by
  simp only [innerProd, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma innerProd_sub_left (f1 f2 g : G) : innerProd (f1 - f2) g = innerProd f1 g - innerProd f2 g := by
  simp only [innerProd, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma innerProd_sub_right (f g1 g2 : G) : innerProd f (g1 - g2) = innerProd f g1 - innerProd f g2 := by
  simp only [innerProd, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma innerProd_smul_left (c : ZMod 3) (f g : G) : innerProd (c • f) g = c * innerProd f g := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma innerProd_smul_right (f : G) (c : ZMod 3) (g : G) : innerProd f (c • g) = c * innerProd f g := by
  simp only [innerProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma innerProd_list_sum_left (l : List G) (g : G) :
    innerProd l.sum g = (l.map fun f => innerProd f g).sum := by
  induction l with
  | nil => rw [List.sum_nil, List.map_nil, List.sum_nil, innerProd_zero_left]
  | @cons x xs ih => rw [List.sum_cons, List.map_cons, List.sum_cons, innerProd_add_left, ih]

lemma innerProd_list_sum_right (f : G) (l : List G) :
    innerProd f l.sum = (l.map fun g => innerProd f g).sum := by
  induction l with
  | nil => rw [List.sum_nil, List.map_nil, List.sum_nil, innerProd_zero_right]
  | @cons x xs ih => rw [List.sum_cons, List.map_cons, List.sum_cons, innerProd_add_right, ih]

lemma innerProd_single_left (s : Mono) (c : ZMod 3) (g : G) :
    innerProd (single s c) g = c * g s := by
  simp only [innerProd, single, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma innerProd_homog_atLeastDeg {d e : ℕ} {f g : G} (hf : Homog d f) (hg : AtLeastDeg e g)
    (hde : d < e) : innerProd f g = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s.card < e
  · rw [hg s hs, mul_zero]
  · rw [hf s (by omega), zero_mul]

lemma innerProd_homog_of_ne {d1 d2 : ℕ} {f g : G} (hf : Homog d1 f) (hg : Homog d2 g)
    (hne : d1 ≠ d2) : innerProd f g = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s.card = d1
  · rw [hg s (by omega), mul_zero]
  · rw [hf s hs, zero_mul]

def idxEval (l : List (ℕ × F3)) (j : ℕ) : ZMod 3 :=
  (l.map fun (k, c) => if k = j then c.toZMod else 0).sum

lemma idxEval_insertIdx (j k : ℕ) (c : F3) (l : List (ℕ × F3)) :
    idxEval (insertIdx k c l) j = idxEval l j + (if k = j then c.toZMod else 0) := by
  induction l with
  | nil =>
    cases c <;> simp [insertIdx, idxEval, F3.toZMod]
  | @cons x xs ih =>
    rcases x with ⟨j1, c1⟩
    simp only [insertIdx]
    by_cases hlt : k < j1
    · rw [if_pos hlt]
      by_cases hkj : k = j <;> cases c <;> simp [idxEval, hkj] <;> ring
    · rw [if_neg hlt]
      by_cases heq : (k == j1)
      · rw [if_pos heq]
        simp only [beq_iff_eq] at heq; subst heq
        have hadd := toZMod_add c c1
        simp only [idxEval, List.map_cons, List.sum_cons]
        by_cases hkj : k = j
        · simp only [hkj, ↓reduceIte]
          have h1 : (List.map (fun p => if p.1 = j then p.2.toZMod else 0)
              (match F3.add c c1 with | .z0 => xs | _ => (j, F3.add c c1) :: xs)).sum =
              (F3.add c c1).toZMod + (List.map (fun p => if p.1 = j then p.2.toZMod else 0) xs).sum := by
            cases h2 : F3.add c c1 <;> simp [F3.toZMod]
          rw [h1, hadd]; ring
        · simp only [hkj, ↓reduceIte, zero_add]
          cases h2 : F3.add c c1 <;> simp [hkj]
      · rw [if_neg heq]
        simp only [idxEval, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]; ring

lemma eqIdxList_spec (l : List (ℕ × F3)) (i : ℕ) (h : eqIdxList l i = true) :
    ∀ j, idxEval l j = if j = i then 1 else 0 := by
  cases l with
  | nil => simp [eqIdxList] at h
  | @cons x xs =>
    cases xs with
    | cons _ _ => simp [eqIdxList] at h
    | nil =>
      rcases x with ⟨k, c⟩
      cases c <;> simp [eqIdxList] at h
      subst h
      intro j; by_cases hj : j = k <;> simp [idxEval, hj, eq_comm, F3.toZMod]

lemma idxEval_getFromBucket_addToBucketList (m1 m j1 j : ℕ) (c1 : F3) (b : Bucket) :
    idxEval (getFromBucket m (addToBucketList m1 j1 c1 b)) j =
      idxEval (getFromBucket m b) j + (if m1 = m ∧ j1 = j then c1.toZMod else 0) := by
  induction b with
  | nil =>
    simp only [addToBucketList, getFromBucket, beq_iff_eq]
    by_cases hmm : m1 = m
    · subst hmm; simp [idxEval]
    · have hf : ¬ (m1 = m ∧ j1 = j) := fun ⟨h, _⟩ => hmm h
      simp [Ne.symm hmm, hf, idxEval]
  | @cons x xs ih =>
    rcases x with ⟨m2, js⟩
    simp only [addToBucketList]
    by_cases hm12 : m1 = m2
    · subst hm12; simp only [beq_iff_eq, ↓reduceIte, getFromBucket]
      by_cases hmm : m = m1
      · subst hmm; simp only [beq_iff_eq, ↓reduceIte, idxEval, List.map_cons, List.sum_cons, true_and]
        by_cases hjj : j1 = j <;> simp [hjj] <;> ring
      · have hf : ¬ (m1 = m ∧ j1 = j) := fun ⟨h, _⟩ => hmm h.symm
        simp [hmm, hf]
    · simp only [beq_iff_eq, hm12, ↓reduceIte, getFromBucket]
      by_cases hmm : m = m2
      · subst hmm; simp [hm12]
      · simp only [beq_iff_eq, hmm, ↓reduceIte]; exact ih

lemma idxEval_getFromBucket_addToBucket (m1 m j1 j : ℕ) (c1 : F3) (b : Option Bucket) :
    idxEval (getFromBucket m (addToBucket m1 j1 c1 b)) j =
      idxEval (match b with | none => [] | some b0 => getFromBucket m b0) j +
        (if m1 = m ∧ j1 = j then c1.toZMod else 0) := by
  cases b with
  | none =>
    simp only [addToBucket, getFromBucket, beq_iff_eq]
    by_cases hmm : m1 = m
    · subst hmm; simp [idxEval]
    · have hf : ¬ (m1 = m ∧ j1 = j) := fun ⟨h, _⟩ => hmm h
      simp [Ne.symm hmm, hf, idxEval]
  | some b0 => exact idxEval_getFromBucket_addToBucketList m1 m j1 j c1 b0

lemma BTrie.get_modify {α : Type} (d k k' : ℕ) (f : Option α → α) (t : BTrie α) :
    BTrie.get d k' (BTrie.modify d k f t) =
      if k % 2 ^ d = k' % 2 ^ d then some (f (BTrie.get d k' t)) else BTrie.get d k' t := by
  induction d generalizing k k' t with
  | zero => cases t <;> simp [BTrie.get, BTrie.modify, Nat.mod_one]
  | @succ d ih =>
    have hsplit : ∀ a b : ℕ, (a % 2 ^ (d + 1) = b % 2 ^ (d + 1)) ↔
        (a % 2 = b % 2 ∧ (a / 2) % 2 ^ d = (b / 2) % 2 ^ d) := by
      intro a b
      have ha : a % 2 ^ (d + 1) = a % 2 + 2 * ((a / 2) % 2 ^ d) := by
        rw [pow_succ', Nat.mod_mul]
      have hb : b % 2 ^ (d + 1) = b % 2 + 2 * ((b / 2) % 2 ^ d) := by
        rw [pow_succ', Nat.mod_mul]
      have hma : a % 2 < 2 := Nat.mod_lt a (by omega)
      have hmb : b % 2 < 2 := Nat.mod_lt b (by omega)
      rw [ha, hb]; omega
    cases t with
    | empty =>
      by_cases hk : k % 2 = 0 <;> by_cases hk' : k' % 2 = 0
      · simp [BTrie.modify, BTrie.get, hk, hk', ih, hsplit]
      · simp [BTrie.modify, BTrie.get, hk, hk', hsplit]; intro h; omega
      · simp [BTrie.modify, BTrie.get, hk, hk', hsplit]
      · have heq2 : k % 2 = k' % 2 := by omega
        simp [BTrie.modify, BTrie.get, hk', ih, hsplit, heq2]
    | node v l r =>
      by_cases hk : k % 2 = 0 <;> by_cases hk' : k' % 2 = 0
      · simp [BTrie.modify, BTrie.get, hk, hk', ih, hsplit]
      · simp [BTrie.modify, BTrie.get, hk, hk', hsplit]; intro h; omega
      · simp [BTrie.modify, BTrie.get, hk, hk', hsplit]
      · have heq2 : k % 2 = k' % 2 := by omega
        simp [BTrie.modify, BTrie.get, hk', ih, hsplit, heq2]

lemma idxEval_lookupVT_modify (t : BTrie Bucket) (m1 j1 m j : ℕ) (c1 : F3) :
    idxEval (lookupVT (BTrie.modify 7 (hashMask m1) (addToBucket m1 j1 c1) t) m) j =
      idxEval (lookupVT t m) j + (if m1 = m ∧ j1 = j then c1.toZMod else 0) := by
  by_cases hhash : hashMask m1 % 2 ^ 7 = hashMask m % 2 ^ 7
  · rw [lookupVT, lookupVT, BTrie.get_modify, if_pos hhash]
    exact idxEval_getFromBucket_addToBucket m1 m j1 j c1 _
  · have hne : m1 ≠ m := fun heq => hhash (by rw [heq])
    rw [lookupVT, lookupVT, BTrie.get_modify, if_neg hhash]
    simp [hne]

lemma idxEval_lookupVT_buildVT_aux (l : List (MVec × ℕ)) (t0 : BTrie Bucket) (m j : ℕ) :
    idxEval (lookupVT (l.foldl (fun t (v, j1) =>
      v.foldl (fun t2 (m1, c1) => BTrie.modify 7 (hashMask m1) (addToBucket m1 j1 c1) t2) t) t0) m) j =
      idxEval (lookupVT t0 m) j +
        (l.map fun (v, j1) => (v.map fun (m1, c1) =>
          if m1 = m ∧ j1 = j then c1.toZMod else 0).sum).sum := by
  induction l generalizing t0 with
  | nil => simp
  | @cons p ps ih =>
    rcases p with ⟨v, j1⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    have hv : ∀ t1 : BTrie Bucket,
        idxEval (lookupVT (v.foldl (fun t2 (m1, c1) =>
          BTrie.modify 7 (hashMask m1) (addToBucket m1 j1 c1) t2) t1) m) j =
        idxEval (lookupVT t1 m) j +
          (v.map fun (m1, c1) => if m1 = m ∧ j1 = j then c1.toZMod else 0).sum := by
      clear ih ps
      induction v with
      | nil => intro t1; simp
      | @cons q qs ihv =>
        rcases q with ⟨m1, c1⟩
        intro t1
        simp only [List.foldl_cons, List.map_cons, List.sum_cons, ihv, idxEval_lookupVT_modify]
        ring
    rw [hv t0]; ring

lemma toGM_nil : toGM [] = 0 := by simp [toGM]

lemma toGM_cons (p : ℕ × F3) (ps : MVec) :
    toGM (p :: ps) = p.2.toZMod • single (maskToMono p.1) 1 + toGM ps := by
  simp [toGM]

lemma idxEval_mvec_eq_toGM (v : MVec) (hv : ∀ p ∈ v, p.1 < 2097152)
    (m : ℕ) (hm : m < 2097152) :
    (v.map fun (m1, c1) => if m1 = m then c1.toZMod else 0).sum = toGM v (maskToMono m) := by
  induction v with
  | nil => simp [toGM]
  | @cons p ps ih =>
    rcases p with ⟨m1, c1⟩
    have hm1 : m1 < 2097152 := hv (m1, c1) (by simp)
    have ih' := ih (fun q hq => hv q (by simp [hq]))
    rw [List.map_cons, List.sum_cons, toGM_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih']
    congr 1
    by_cases heq : m1 = m
    · subst heq; simp [single]
    · have hne : maskToMono m ≠ maskToMono m1 := fun h => heq (maskToMono_inj hm hm1 h).symm
      simp [heq, single, hne]

lemma idxEval_lookupVT_buildVT (vs : List MVec)
    (hvs : ∀ v ∈ vs, ∀ p ∈ v, p.1 < 2097152)
    (m : ℕ) (hm : m < 2097152) (j : ℕ) (hj : j < vs.length) :
    idxEval (lookupVT (buildVT vs) m) j = toGM vs[j] (maskToMono m) := by
  unfold buildVT
  rw [idxEval_lookupVT_buildVT_aux]
  have h0 : idxEval (lookupVT BTrie.empty m) j = 0 := by simp [lookupVT, BTrie.get, idxEval]
  rw [h0, zero_add]
  have hnodup : ∀ (k0 : ℕ) (l : List MVec),
      ((l.zipIdx k0).map fun (v, j1) =>
        (v.map fun (m1, c1) => if m1 = m ∧ j1 = j then c1.toZMod else 0).sum).sum =
      if h : k0 ≤ j ∧ j < k0 + l.length then
        ((l[j - k0]'(by omega)).map fun (m1, c1) => if m1 = m then c1.toZMod else 0).sum
      else 0 := by
    intro k0 l
    induction l generalizing k0 with
    | nil => simp
    | @cons x xs ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k0 + 1), List.length_cons]
      by_cases hkj : k0 = j
      · subst hkj
        simp only [Nat.le_refl, lt_add_iff_pos_right, Nat.zero_lt_succ, and_self, ↓reduceDIte,
          tsub_self, List.getElem_cons_zero]
        have hnone : ¬ (k0 + 1 ≤ k0 ∧ k0 < k0 + 1 + xs.length) := by omega
        rw [dif_neg hnone, add_zero]
        congr 1; apply List.map_congr_left; rintro ⟨m1, c1⟩ _; simp
      · have hzero : (x.map fun (m1, c1) => if m1 = m ∧ k0 = j then c1.toZMod else 0).sum = 0 := by
          simp [hkj]
        rw [hzero, zero_add]
        by_cases hcond : k0 ≤ j ∧ j < k0 + (xs.length + 1)
        · have hcond2 : k0 + 1 ≤ j ∧ j < k0 + 1 + xs.length := by omega
          rw [dif_pos hcond, dif_pos hcond2]
          have hidx : j - k0 = (j - (k0 + 1)) + 1 := by omega
          simp [hidx]
        · have hcond2 : ¬ (k0 + 1 ≤ j ∧ j < k0 + 1 + xs.length) := by omega
          rw [dif_neg hcond, dif_neg hcond2]
  rw [hnodup 0 vs, dif_pos ⟨Nat.zero_le j, by omega⟩]
  simp only [Nat.sub_zero]
  exact idxEval_mvec_eq_toGM vs[j] (hvs vs[j] (List.getElem_mem hj)) m hm

lemma idxEval_rowProd (vt : BTrie Bucket) (u : MVec) (j : ℕ) :
    idxEval (rowProd vt u) j =
      (u.map fun (m, cu) => cu.toZMod * idxEval (lookupVT vt m) j).sum := by
  have haux : ∀ acc : List (ℕ × F3),
      idxEval (u.foldl (fun acc (m, cu) =>
        (lookupVT vt m).foldl (fun acc2 (j1, cv) => insertIdx j1 (F3.mul cu cv) acc2) acc) acc) j =
      idxEval acc j + (u.map fun (m, cu) => cu.toZMod * idxEval (lookupVT vt m) j).sum := by
    induction u with
    | nil => intro acc; simp
    | @cons p ps ih =>
      rcases p with ⟨m, cu⟩
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      have hinner : ∀ (l : List (ℕ × F3)) (a0 : List (ℕ × F3)),
          idxEval (l.foldl (fun acc2 (j1, cv) => insertIdx j1 (F3.mul cu cv) acc2) a0) j =
            idxEval a0 j + cu.toZMod * idxEval l j := by
        intro l
        induction l with
        | nil => intro a0; simp [idxEval]
        | @cons q qs ihq =>
          rcases q with ⟨j1, cv⟩
          intro a0
          rw [List.foldl_cons, ihq, idxEval_insertIdx]
          simp only [idxEval, List.map_cons, List.sum_cons, toZMod_mul]
          by_cases h1 : j1 = j <;> simp [h1] <;> ring
      rw [hinner (lookupVT vt m) acc]; ring
  simpa [rowProd, idxEval] using haux []

lemma checkDualFast_spec (vs us : List MVec)
    (hvs : ∀ v ∈ vs, ∀ p ∈ v, p.1 < 2097152)
    (hus : ∀ u ∈ us, ∀ p ∈ u, p.1 < 2097152)
    (hchk : checkDualFast vs us = true) :
    ∀ (i : ℕ) (hi : i < us.length) (j : ℕ) (hj : j < vs.length),
      innerProd (toGM us[i]) (toGM vs[j]) = if j = i then 1 else 0 := by
  intro i hi j hj
  simp only [checkDualFast, List.all_eq_true] at hchk
  have hi_mem : (us[i], i) ∈ us.zipIdx := by
    rw [List.mem_iff_getElem]
    refine ⟨i, by simpa using hi, by simp⟩
  have heq := eqIdxList_spec _ i (hchk (us[i], i) hi_mem) j
  rw [idxEval_rowProd] at heq
  rw [← heq]
  have hu_eq : ∀ u : MVec, (∀ p ∈ u, p.1 < 2097152) →
      innerProd (toGM u) (toGM vs[j]) =
        (u.map fun (m, cu) => cu.toZMod * idxEval (lookupVT (buildVT vs) m) j).sum := by
    intro u hu
    induction u with
    | nil => simp [toGM_nil, innerProd_zero_left]
    | @cons p ps ih =>
      rcases p with ⟨m, cu⟩
      have hm : m < 2097152 := hu (m, cu) (by simp)
      have ih' := ih (fun q hq => hu q (by simp [hq]))
      rw [toGM_cons (m, cu) ps, innerProd_add_left, innerProd_smul_left, innerProd_single_left,
        one_mul]
      dsimp only
      rw [List.map_cons, List.sum_cons, idxEval_lookupVT_buildVT vs hvs m hm j hj, ih']
  exact hu_eq us[i] (hus us[i] (List.getElem_mem hi))

-- 8. Step words, Entry biorthogonality, prefix-cancellation injectivity, and smith_7

lemma algAssoc_smul_left (c : ZMod 3) (x y z : G) :
    algAssoc (c • x) y z = c • algAssoc x y z := by
  simp only [algAssoc, smul_smul_left, smul_sub]

def xFin (i : Fin 7) : L :=
  ⟨gOne + eFin ⟨i.val, by omega⟩, by
    simp only [Pi.add_apply, gOne, eFin, single, Finset.empty_ne_singleton, ↓reduceIte,
      add_zero]⟩

lemma xFin_sub_one (i : Fin 7) : (xFin i).1 - gOne = eFin ⟨i.val, by omega⟩ := by
  ext s; simp [xFin]

lemma xFin_atLeastDeg (i : Fin 7) : AtLeastDeg 1 ((xFin i).1 - gOne) := by
  rw [xFin_sub_one]
  intro s hs
  have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
  subst hs0; simp [eFin, single]

def mkGen (x : ℕ) : Word 7 := if h : x < 7 then .gen ⟨x, h⟩ else .one

lemma eval_mkGen {x : ℕ} (hx : x < 7) :
    (eval shestakovCML xFin (mkGen x)).1 = gOne + eFin ⟨x, by omega⟩ := by
  simp [mkGen, hx, eval, xFin]

def step1Words (t : List (ℕ × ℕ × ℕ)) : List (Word 7) :=
  t.map fun (i, j, k) => assoc (mkGen i) (mkGen j) (mkGen k)

def stepWords : List (Word 7) → List (List (ℕ × ℕ)) → List (Word 7)
  | [], _ => []
  | _, [] => []
  | w :: ws, ps :: pss =>
    if ps.isEmpty then stepWords ws pss
    else (ps.map fun (u, v) => assoc w (mkGen u) (mkGen v)) ++ stepWords ws pss

def LevelSpec (d k : ℕ) (ws : List (Word 7)) (vs : List MVec) : Prop :=
  ∃ hlen : ws.length = vs.length, ∀ idx (hidx : idx < ws.length),
    Derived 7 (ws[idx]'hidx) ∧ ∃ err, AtLeastDeg (d + 1) err ∧
      (eval shestakovCML xFin (ws[idx]'hidx)).1 = gOne + ((-1 : ZMod 3) ^ k • toGM (vs[idx]'(hlen ▸ hidx))) + err

lemma LevelSpec.append {d k : ℕ} {ws1 ws2 : List (Word 7)} {vs1 vs2 : List MVec}
    (h1 : LevelSpec d k ws1 vs1) (h2 : LevelSpec d k ws2 vs2) :
    LevelSpec d k (ws1 ++ ws2) (vs1 ++ vs2) := by
  refine ⟨by simp [h1.1, h2.1], ?_⟩
  intro idx hidx
  simp only [List.length_append] at hidx
  by_cases hlt : idx < ws1.length
  · have hidx2 : idx < vs1.length := h1.1 ▸ hlt
    simpa [List.getElem_append_left hlt, List.getElem_append_left hidx2] using h1.2 idx hlt
  · have hge : ws1.length ≤ idx := by omega
    have hge2 : vs1.length ≤ idx := h1.1 ▸ hge
    have hsub : idx - ws1.length < ws2.length := by omega
    simpa [List.getElem_append_right hge, List.getElem_append_right hge2, h1.1] using
      h2.2 (idx - ws1.length) hsub

lemma step1Words_spec (t : List (ℕ × ℕ × ℕ)) (vs : List MVec)
    (ht : t.all (fun p => p.1 < 7 && p.2.1 < 7 && p.2.2 < 7) = true)
    (hchk : listMVecEq vs (t.map fun (i, j, k) => encodeSVec (assocOddGenS [([i], .z1)] j k)) = true) :
    LevelSpec 3 1 (step1Words t) vs := by
  rw [(listMVecEq_iff _ _).mp hchk]
  refine ⟨by simp [step1Words], ?_⟩
  intro idx hidx
  simp only [step1Words, List.length_map] at hidx
  have hijk : t[idx].1 < 7 ∧ t[idx].2.1 < 7 ∧ t[idx].2.2 < 7 := by
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ht
    simpa [and_assoc] using ht t[idx] (List.getElem_mem hidx)
  rcases ht_mem : t[idx] with ⟨i, j, k⟩
  rw [ht_mem] at hijk
  dsimp only at hijk
  rcases hijk with ⟨hi, hj, hk⟩
  simp only [step1Words, List.getElem_map, ht_mem]
  refine ⟨Derived.basic _ _ _, ?_⟩
  have hvalid_a : ∀ p ∈ ([([i], F3.z1)] : SVec), ValidMono p.1 ∧ p.1.length % 2 = 1 := by
    intro p hp; simp at hp; subst hp
    exact ⟨⟨List.pairwise_singleton _ _, fun z hz => by simp at hz; omega⟩, rfl⟩
  have ha_eval : toGS ([([i], F3.z1)] : SVec) = eFin ⟨i, by omega⟩ := by
    simp [toGS, F3.toZMod, listToG, natToG, show i < 21 by omega, gmul_one_right]
  have hassoc := assocOddGenS_spec [([i], .z1)] j k hj hk hvalid_a
  have hv_toGM : toGM (encodeSVec (assocOddGenS [([i], .z1)] j k)) =
      algAssoc (eFin ⟨i, by omega⟩) (eFin ⟨j, by omega⟩) (eFin ⟨k, by omega⟩) := by
    rw [toGM_encodeSVec _ (fun p hp => (hassoc.1 p hp).1), hassoc.2, ha_eval]
  have hei : AtLeastDeg 1 (eFin ⟨i, by omega⟩) := by
    intro s hs; have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hs0; simp [eFin, single]
  have hmi : (eval shestakovCML xFin (mkGen i)).1 = gOne + eFin ⟨i, by omega⟩ + 0 := by
    rw [eval_mkGen hi, add_zero]
  have hmj : AtLeastDeg 1 ((eval shestakovCML xFin (mkGen j)).1 - gOne) := by
    rw [eval_mkGen hj]; simp only [add_sub_cancel_left]
    intro s hs; have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hs0; simp [eFin, single]
  have hmk : AtLeastDeg 1 ((eval shestakovCML xFin (mkGen k)).1 - gOne) := by
    rw [eval_mkGen hk]; simp only [add_sub_cancel_left]
    intro s hs; have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hs0; simp [eFin, single]
  obtain ⟨err, herr, hev⟩ := eval_assoc_leading xFin xFin_atLeastDeg
    (mkGen i) (mkGen j) (mkGen k) (by omega) (by omega) (by omega) hei (AtLeastDeg.zero 2) hmi hmj hmk
  refine ⟨err, herr, ?_⟩
  rw [hev, eval_mkGen hj, eval_mkGen hk]
  simp only [add_sub_cancel_left, pow_one, neg_one_smul]
  rw [hv_toGM, sub_eq_add_neg]

lemma stepWords_spec (d k : ℕ) (hd : 1 ≤ d) (hodd : d % 2 = 1)
    (ws : List (Word 7)) (vs : List MVec)
    (hprev : LevelSpec d k ws vs) (hdeg : checkMVecDeg d vs = true)
    (pss : List (List (ℕ × ℕ)))
    (hpss : pss.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true)
    (vs' : List MVec)
    (hchk : listMVecEq vs' (stepGrouped vs pss) = true) :
    LevelSpec (d + 2) (k + 1) (stepWords ws pss) vs' := by
  rw [(listMVecEq_iff _ _).mp hchk]
  clear vs' hchk
  induction ws generalizing vs pss with
  | nil =>
    have hvs0 : vs = [] := List.eq_nil_of_length_eq_zero hprev.1.symm
    subst hvs0; simp [stepWords, stepGrouped, LevelSpec]
  | @cons w ws ih =>
    cases vs with
    | nil => exfalso; have := hprev.1; simp at this
    | @cons pv pvs =>
      cases pss with
      | nil => simp [stepWords, stepGrouped, LevelSpec]
      | @cons ps pss =>
        have htail_lev : LevelSpec d k ws pvs := by
          refine ⟨by simpa using hprev.1, ?_⟩
          intro idx hidx
          exact hprev.2 (idx + 1) (by simpa using hidx)
        have hdeg_tail : checkMVecDeg d pvs = true := by
          simp only [checkMVecDeg, List.all_cons, Bool.and_eq_true] at hdeg
          exact hdeg.2
        have hpss_tail : pss.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by
          simp only [List.all_cons, Bool.and_eq_true] at hpss
          exact hpss.2
        have ih' := ih pvs htail_lev hdeg_tail pss hpss_tail
        simp only [stepWords, stepGrouped]
        by_cases hemp : ps.isEmpty
        · simp [hemp, ih']
        · simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          refine LevelSpec.append ?_ ih'
          refine ⟨by simp, ?_⟩
          intro idx hidx
          simp only [List.length_map] at hidx
          simp only [List.getElem_map]
          rcases hps_mem : ps[idx] with ⟨u, v⟩
          simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpss
          have hps0 := (hpss ps (by simp)) ps[idx] (List.getElem_mem hidx)
          rw [hps_mem] at hps0
          rcases hps0 with ⟨hu, hv⟩
          have hw0 := hprev.2 0 (by simp)
          simp only [List.getElem_cons_zero] at hw0
          rcases hw0 with ⟨_, err_w, herr_w, hev_w⟩
          have hdeg_pv := checkMVecDeg_spec hdeg pv (by simp)
          have hdecode_inv : ∀ p ∈ decodeMVec pv, ValidMono p.1 ∧ p.1.length % 2 = 1 := by
            intro p hp
            simp only [decodeMVec, List.mem_map] at hp
            rcases hp with ⟨⟨m, c⟩, hm, rfl⟩
            exact ⟨decodeMask_valid m, by rw [(hdeg_pv.1 (m, c) hm).2]; exact hodd⟩
          have hassoc := assocOddGenS_spec (decodeMVec pv) u v hu hv hdecode_inv
          have hv_toGM : toGM (encodeSVec (assocOddGenS (decodeMVec pv) u v)) =
              algAssoc (toGM pv) (eFin ⟨u, by omega⟩) (eFin ⟨v, by omega⟩) := by
            rw [toGM_encodeSVec _ (fun p hp => (hassoc.1 p hp).1), hassoc.2, toGS_decodeMVec]
          have ha0_deg : AtLeastDeg d ((-1 : ZMod 3) ^ k • toGM pv) :=
            (hdeg_pv.2.atLeastDeg).smul_scalar _
          have hmu : AtLeastDeg 1 ((eval shestakovCML xFin (mkGen u)).1 - gOne) := by
            rw [eval_mkGen hu]; simp only [add_sub_cancel_left]
            intro s hs; have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
            subst hs0; simp [eFin, single]
          have hmv : AtLeastDeg 1 ((eval shestakovCML xFin (mkGen v)).1 - gOne) := by
            rw [eval_mkGen hv]; simp only [add_sub_cancel_left]
            intro s hs; have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
            subst hs0; simp [eFin, single]
          obtain ⟨err, herr, hev⟩ := eval_assoc_leading xFin xFin_atLeastDeg
            w (mkGen u) (mkGen v) hd (by omega) (by omega) ha0_deg herr_w hev_w hmu hmv
          refine ⟨Derived.basic _ _ _, ?_⟩
          refine ⟨err, by rwa [show d + 1 + 1 + 1 = d + 2 + 1 by omega] at herr, ?_⟩
          rw [hev, eval_mkGen hu, eval_mkGen hv]
          simp only [add_sub_cancel_left]
          rw [algAssoc_smul_left, hv_toGM, sub_eq_add_neg, pow_succ', neg_one_mul, ← neg_smul]

structure Entry where
  deg : ℕ
  sign : ZMod 3
  word : Word 7
  lead : G
  dual : G

def EntryOK (e : Entry) : Prop :=
  1 ≤ e.deg ∧ e.sign ≠ 0 ∧ Derived 7 e.word ∧
  Homog e.deg e.lead ∧ Homog e.deg e.dual ∧
  ∃ err, AtLeastDeg (e.deg + 1) err ∧
    (eval shestakovCML xFin e.word).1 = gOne + e.sign • e.lead + err

def EntryListOK (es : List Entry) : Prop :=
  (∀ e ∈ es, EntryOK e) ∧
  (∀ i j (hij : i < j) (hj : j < es.length),
    (es[i]'(Nat.lt_trans hij hj)).deg ≤ (es[j]'hj).deg ∧
    innerProd (es[i]'(Nat.lt_trans hij hj)).dual (es[j]'hj).lead = 0) ∧
  (∀ i (hi : i < es.length), innerProd (es[i]'hi).dual (es[i]'hi).lead = 1)

lemma EntryListOK.append {A B : List Entry}
    (hA : EntryListOK A) (hB : EntryListOK B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, a.deg < b.deg) :
    EntryListOK (A ++ B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with heA | heB
    · exact hA.1 e heA
    · exact hB.1 e heB
  · intro i j hij hj
    simp only [List.length_append] at hj
    by_cases hjA : j < A.length
    · have hiA : i < A.length := by omega
      simpa [List.getElem_append_left hiA, List.getElem_append_left hjA] using hA.2.1 i j hij hjA
    · by_cases hiA : i < A.length
      · have hge : A.length ≤ j := by omega
        have hjB : j - A.length < B.length := by omega
        have ha := hA.1 A[i] (List.getElem_mem hiA)
        have hb := hB.1 B[j - A.length] (List.getElem_mem hjB)
        have hlt : A[i].deg < B[j - A.length].deg :=
          hsep A[i] (List.getElem_mem hiA) B[j - A.length] (List.getElem_mem hjB)
        rw [List.getElem_append_left hiA, List.getElem_append_right hge]
        exact ⟨by omega, innerProd_homog_atLeastDeg ha.2.2.2.2.1 hb.2.2.2.1.atLeastDeg hlt⟩
      · have hi_ge : A.length ≤ i := by omega
        have hj_ge : A.length ≤ j := by omega
        have hjB : j - A.length < B.length := by omega
        rw [List.getElem_append_right hi_ge, List.getElem_append_right hj_ge]
        exact hB.2.1 (i - A.length) (j - A.length) (by omega) hjB
  · intro i hi
    simp only [List.length_append] at hi
    by_cases hiA : i < A.length
    · simpa [List.getElem_append_left hiA] using hA.2.2 i hiA
    · have hi_ge : A.length ≤ i := by omega
      simpa [List.getElem_append_right hi_ge] using hB.2.2 (i - A.length) (by omega)

lemma EntryListOK.tail {e : Entry} {es : List Entry} (h : EntryListOK (e :: es)) :
    EntryListOK es := by
  refine ⟨fun x hx => h.1 x (by simp [hx]), ?_, ?_⟩
  · intro i j hij hj
    have h1 := h.2.1 (i + 1) (j + 1) (by omega) (by simpa using hj)
    simp only [List.getElem_cons_succ] at h1
    exact h1
  · intro i hi
    have h2 := h.2.2 (i + 1) (by simpa using hi)
    simp only [List.getElem_cons_succ] at h2
    exact h2

def mkGroup (d k : ℕ) (ws : List (Word 7)) (vs us : List MVec) : List Entry :=
  (List.range ws.length).map fun i =>
    { deg := d
      sign := (-1 : ZMod 3) ^ k
      word := ws.getD i .one
      lead := toGM (vs.getD i [])
      dual := toGM (us.getD i []) }

lemma mkGroup_spec (d k : ℕ) (hd : 1 ≤ d)
    (ws : List (Word 7)) (vs us : List MVec)
    (hlev : LevelSpec d k ws vs) (hus_len : us.length = vs.length)
    (hdegV : checkMVecDeg d vs = true) (hdegU : checkMVecDeg d us = true)
    (hdual : checkDualFast vs us = true) :
    (mkGroup d k ws vs us).length = ws.length ∧
    EntryListOK (mkGroup d k ws vs us) ∧
    (∀ e ∈ mkGroup d k ws vs us, e.deg = d) := by
  have hvs : ∀ v ∈ vs, ∀ p ∈ v, p.1 < 2097152 := fun v hv p hp =>
    ((checkMVecDeg_spec hdegV v hv).1 p hp).1
  have hus : ∀ u ∈ us, ∀ p ∈ u, p.1 < 2097152 := fun u hu p hp =>
    ((checkMVecDeg_spec hdegU u hu).1 p hp).1
  have hchk := checkDualFast_spec vs us hvs hus hdual
  refine ⟨by simp [mkGroup], ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    simp only [mkGroup, List.mem_map, List.mem_range] at he
    rcases he with ⟨i, hi, rfl⟩
    have hiV : i < vs.length := hlev.1 ▸ hi
    have hiU : i < us.length := hus_len ▸ hiV
    have hW_mem : ws.getD i .one = ws[i] := by simp [List.getD, hi]
    have hV_mem : vs.getD i [] = vs[i] := by simp [List.getD, hiV]
    have hU_mem : us.getD i [] = us[i] := by simp [List.getD, hiU]
    have hw := hlev.2 i hi
    refine ⟨hd, pow_ne_zero k (by decide), by rw [hW_mem]; exact hw.1, ?_, ?_, ?_⟩
    · rw [hV_mem]; exact (checkMVecDeg_spec hdegV vs[i] (List.getElem_mem hiV)).2
    · rw [hU_mem]; exact (checkMVecDeg_spec hdegU us[i] (List.getElem_mem hiU)).2
    · rw [hW_mem, hV_mem]; exact hw.2
  · intro i j hij hj
    simp only [mkGroup, List.length_map, List.length_range] at hj
    simp only [mkGroup, List.getElem_map, List.getElem_range]
    have hiV : i < vs.length := hlev.1 ▸ (by omega)
    have hjV : j < vs.length := hlev.1 ▸ hj
    have hiU : i < us.length := hus_len ▸ hiV
    have hV_mem : vs.getD j [] = vs[j] := by simp [List.getD, hjV]
    have hU_mem : us.getD i [] = us[i] := by simp [List.getD, hiU]
    refine ⟨le_refl d, ?_⟩
    rw [hU_mem, hV_mem, hchk i hiU j hjV, if_neg (by omega)]
  · intro i hi
    simp only [mkGroup, List.length_map, List.length_range] at hi
    simp only [mkGroup, List.getElem_map, List.getElem_range]
    have hiV : i < vs.length := hlev.1 ▸ hi
    have hiU : i < us.length := hus_len ▸ hiV
    have hV_mem : vs.getD i [] = vs[i] := by simp [List.getD, hiV]
    have hU_mem : us.getD i [] = us[i] := by simp [List.getD, hiU]
    rw [hU_mem, hV_mem, hchk i hiU i hiV, if_pos rfl]
  · intro e he
    simp only [mkGroup, List.mem_map] at he
    rcases he with ⟨_, _, rfl⟩; rfl

def powWord (w : Word 7) (c : Fin 3) : Word 7 :=
  match c.val with
  | 0 => .one
  | 1 => w
  | _ => .prod w w

lemma powWord_derived {w : Word 7} (hw : Derived 7 w) (c : Fin 3) :
    Derived 7 (powWord w c) := by
  fin_cases c <;> simp [powWord, Derived.one, hw, Derived.prod]

lemma powWord_eval {w : Word 7} {d : ℕ} (hd : 1 ≤ d) {δ err : G}
    (hδ : AtLeastDeg d δ) (herr : AtLeastDeg (d + 1) err)
    (hw : (eval shestakovCML xFin w).1 = gOne + δ + err) (c : Fin 3) :
    ∃ err', AtLeastDeg (d + 1) err' ∧
      (eval shestakovCML xFin (powWord w c)).1 = gOne + (c.val : ZMod 3) • δ + err' := by
  fin_cases c
  · exact ⟨0, AtLeastDeg.zero _, by simp [powWord, eval, shestakovCML]⟩
  · refine ⟨err, herr, ?_⟩
    simp [powWord, one_smul, hw]
  · change ∃ err', AtLeastDeg (d + 1) err' ∧
        smul (eval shestakovCML xFin w).1 (eval shestakovCML xFin w).1 =
          gOne + ((2 : ZMod 3) • δ) + err'
    have hde : AtLeastDeg d (δ + err) := hδ.add (herr.mono (by omega))
    have hsq : AtLeastDeg (d + 1) ((2 : ZMod 3) • err + smul (δ + err) (δ + err)) := by
      refine (herr.smul_scalar (2 : ZMod 3)).add ((hde.smul hde).mono (by omega))
    refine ⟨(2 : ZMod 3) • err + smul (δ + err) (δ + err), hsq, ?_⟩
    have hw' : (eval shestakovCML xFin w).1 = gOne + (δ + err) := by rw [hw, add_assoc]
    rw [hw']
    simp only [smul_add, add_smul, smul_one_left, smul_one_right]
    ext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

def prodWords : List (Word 7) → Word 7
  | [] => .one
  | w :: ws => .prod w (prodWords ws)

lemma prodWords_derived (ws : List (Word 7)) (h : ∀ w ∈ ws, Derived 7 w) :
    Derived 7 (prodWords ws) := by
  induction ws with
  | nil => exact Derived.one
  | @cons w ws ih =>
    exact Derived.prod (h w (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma prodWords_eval_tail (u : G) (d0 : ℕ) (hu : Homog d0 u) (hd0 : 1 ≤ d0)
    (ws : List (Word 7))
    (hws : ∀ w ∈ ws, ∃ tail, AtLeastDeg d0 tail ∧ innerProd u tail = 0 ∧
      (eval shestakovCML xFin w).1 = gOne + tail) :
    ∃ tail, AtLeastDeg d0 tail ∧ innerProd u tail = 0 ∧
      (eval shestakovCML xFin (prodWords ws)).1 = gOne + tail := by
  induction ws with
  | nil =>
    exact ⟨0, AtLeastDeg.zero _, innerProd_zero_right _, by simp [prodWords, eval, shestakovCML]⟩
  | @cons w ws ih =>
    obtain ⟨a, ha_deg, ha_in, ha_ev⟩ := hws w (by simp)
    obtain ⟨b, hb_deg, hb_in, hb_ev⟩ := ih fun x hx => hws x (by simp [hx])
    have hab_deg : AtLeastDeg d0 (a + b + smul a b) :=
      (ha_deg.add hb_deg).add ((ha_deg.smul hb_deg).mono (by omega))
    have hsm_in : innerProd u (smul a b) = 0 :=
      innerProd_homog_atLeastDeg hu (ha_deg.smul hb_deg) (by omega)
    refine ⟨a + b + smul a b, hab_deg, ?_, ?_⟩
    · rw [innerProd_add_right, innerProd_add_right, ha_in, hb_in, hsm_in]; ring
    · change smul (eval shestakovCML xFin w).1 (eval shestakovCML xFin (prodWords ws)).1 =
          gOne + (a + b + smul a b)
      rw [ha_ev, hb_ev]
      simp only [smul_add, add_smul, smul_one_left, smul_one_right]
      ext s; simp only [Pi.add_apply]; ring

def encodeSeq (es : List Entry) (cs : List (Fin 3)) : Word 7 :=
  prodWords ((es.zip cs).map fun (e, c) => powWord e.word c)

lemma encodeSeq_derived (es : List Entry) (cs : List (Fin 3))
    (hes : ∀ e ∈ es, EntryOK e) : Derived 7 (encodeSeq es cs) := by
  apply prodWords_derived
  intro w hw
  simp only [List.mem_map] at hw
  rcases hw with ⟨⟨e, c⟩, hec, rfl⟩
  exact powWord_derived (hes e (List.of_mem_zip hec).1).2.2.1 c

lemma encodeSeq_inj (es : List Entry) (hValid : EntryListOK es)
    (cs1 cs2 : List (Fin 3)) (h1 : cs1.length = es.length) (h2 : cs2.length = es.length)
    (heq : Quotient.mk (laws 7) (encodeSeq es cs1) = Quotient.mk (laws 7) (encodeSeq es cs2)) :
    cs1 = cs2 := by
  induction es generalizing cs1 cs2 with
  | nil =>
    cases cs1 with
    | cons _ _ => simp at h1
    | nil => cases cs2 with
      | cons _ _ => simp at h2
      | nil => rfl
  | @cons e es ih =>
    cases cs1 with
    | nil => simp at h1
    | @cons c1 cs1' =>
      cases cs2 with
      | nil => simp at h2
      | @cons c2 cs2' =>
        have he_ok := hValid.1 e (by simp)
        rcases he_ok with ⟨he_d, he_s, _, he_lead, he_dual, err_e, herr_e, hev_e⟩
        have hdiag : innerProd e.dual e.lead = 1 := by
          have h0 := hValid.2.2 0 (by simp)
          simp only [List.getElem_cons_zero] at h0
          exact h0
        have htail_prop : ∀ cs' : List (Fin 3),
            ∃ b, AtLeastDeg e.deg b ∧ innerProd e.dual b = 0 ∧
              (eval shestakovCML xFin (encodeSeq es cs')).1 = gOne + b := by
          intro cs'
          apply prodWords_eval_tail e.dual e.deg he_dual he_d
          intro w hw
          simp only [List.mem_map] at hw
          rcases hw with ⟨⟨e', c'⟩, hec', rfl⟩
          have he'_mem : e' ∈ es := (List.of_mem_zip hec').1
          rw [List.mem_iff_getElem] at he'_mem
          rcases he'_mem with ⟨j, hj, rfl⟩
          have hj_rel := hValid.2.1 0 (j + 1) (by omega) (by simpa using hj)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hj_rel
          have he'_ok := hValid.1 es[j] (by simp)
          rcases he'_ok with ⟨he'_d, _, _, he'_lead, _, err', herr', hev'⟩
          obtain ⟨err1, herr1, hev1⟩ := powWord_eval he'_d
            (he'_lead.atLeastDeg.smul_scalar _) herr' hev' c'
          refine ⟨(c'.val : ZMod 3) • (es[j].sign • es[j].lead) + err1,
            (((he'_lead.atLeastDeg.smul_scalar _).smul_scalar _).mono hj_rel.1).add
              (herr1.mono (by omega)),
            ?_, by rw [hev1, add_assoc]⟩
          rw [innerProd_add_right, innerProd_smul_right, innerProd_smul_right, hj_rel.2,
            innerProd_homog_atLeastDeg he_dual herr1 (by omega)]
          ring
        obtain ⟨b1, hb1_deg, hb1_in, hb1_ev⟩ := htail_prop cs1'
        obtain ⟨b2, hb2_deg, hb2_in, hb2_ev⟩ := htail_prop cs2'
        obtain ⟨err1, herr1, hev1⟩ := powWord_eval he_d
          (he_lead.atLeastDeg.smul_scalar _) herr_e hev_e c1
        obtain ⟨err2, herr2, hev2⟩ := powWord_eval he_d
          (he_lead.atLeastDeg.smul_scalar _) herr_e hev_e c2
        have hsound : eval shestakovCML xFin (encodeSeq (e :: es) (c1 :: cs1')) =
            eval shestakovCML xFin (encodeSeq (e :: es) (c2 :: cs2')) :=
          Quotient.eq.mp heq L shestakovCML xFin
        have hval_eq : (eval shestakovCML xFin (encodeSeq (e :: es) (c1 :: cs1'))).1 =
            (eval shestakovCML xFin (encodeSeq (e :: es) (c2 :: cs2'))).1 :=
          congrArg Subtype.val hsound
        have hcomp : ∀ (c : Fin 3) (err_c b : G),
            AtLeastDeg (e.deg + 1) err_c → AtLeastDeg e.deg b → innerProd e.dual b = 0 →
            (eval shestakovCML xFin (powWord e.word c)).1 =
              gOne + (c.val : ZMod 3) • (e.sign • e.lead) + err_c →
            ∀ (cs' : List (Fin 3)),
            (eval shestakovCML xFin (encodeSeq es cs')).1 = gOne + b →
            innerProd e.dual (eval shestakovCML xFin (encodeSeq (e :: es) (c :: cs'))).1 =
              (c.val : ZMod 3) * e.sign := by
          intro c err_c b herr_c hb_deg hb_in hev_c cs' hb_ev
          have henc : encodeSeq (e :: es) (c :: cs') = .prod (powWord e.word c) (encodeSeq es cs') := rfl
          rw [henc, eval]
          change innerProd e.dual
              (smul (eval shestakovCML xFin (powWord e.word c)).1
                    (eval shestakovCML xFin (encodeSeq es cs')).1) = _
          set a := (c.val : ZMod 3) • (e.sign • e.lead) + err_c
          have ha_deg : AtLeastDeg e.deg a :=
            (he_lead.atLeastDeg.smul_scalar _ |>.smul_scalar _).add (herr_c.mono (by omega))
          have hpow_eq : (eval shestakovCML xFin (powWord e.word c)).1 = gOne + a := by
            rw [hev_c, add_assoc]
          have hsm : smul (gOne + a) (gOne + b) = gOne + a + b + smul a b := by
            simp only [smul_add, add_smul, smul_one_left, smul_one_right]; abel
          rw [hpow_eq, hb_ev, hsm]
          rw [innerProd_add_right, innerProd_add_right, innerProd_add_right]
          have h0 : innerProd e.dual gOne = 0 :=
            innerProd_homog_of_ne he_dual
              (Homog.single_of_card (Finset.card_empty : (∅ : Mono).card = 0) 1) (by omega)
          have ha_in : innerProd e.dual a = (c.val : ZMod 3) * e.sign := by
            simp only [a]
            rw [innerProd_add_right, innerProd_smul_right, innerProd_smul_right, hdiag,
              innerProd_homog_atLeastDeg he_dual herr_c (by omega)]
            ring
          have hsm_in : innerProd e.dual (smul a b) = 0 :=
            innerProd_homog_atLeastDeg he_dual (ha_deg.smul hb_deg) (by omega)
          rw [h0, ha_in, hb_in, hsm_in]; ring
        have hLHS := hcomp c1 err1 b1 herr1 hb1_deg hb1_in hev1 cs1' hb1_ev
        have hRHS := hcomp c2 err2 b2 herr2 hb2_deg hb2_in hev2 cs2' hb2_ev
        have heq_in : (c1.val : ZMod 3) * e.sign = (c2.val : ZMod 3) * e.sign := by
          rw [← hLHS, hval_eq, hRHS]
        have hc_zmod : (c1.val : ZMod 3) = (c2.val : ZMod 3) := mul_right_cancel₀ he_s heq_in
        have hc : c1 = c2 := by
          fin_cases c1 <;> fin_cases c2 <;> first | rfl | exact absurd hc_zmod (by decide)
        subst hc
        refine congrArg (List.cons c1) ?_
        refine ih (EntryListOK.tail hValid) cs1' cs2' (by simpa using h1) (by simpa using h2) ?_
        apply Quotient.sound
        intro α LL x
        have heq_eval := Quotient.eq.mp heq α LL x
        have henc1 : encodeSeq (e :: es) (c1 :: cs1') = .prod (powWord e.word c1) (encodeSeq es cs1') := rfl
        have henc2 : encodeSeq (e :: es) (c1 :: cs2') = .prod (powWord e.word c1) (encodeSeq es cs2') := rfl
        rw [henc1, henc2, eval, eval] at heq_eval
        calc eval LL x (encodeSeq es cs1')
            = LL.div (eval LL x (powWord e.word c1))
                (LL.mul (eval LL x (powWord e.word c1)) (eval LL x (encodeSeq es cs1'))) :=
              (LL.cancel _ _).symm
          _ = LL.div (eval LL x (powWord e.word c1))
                (LL.mul (eval LL x (powWord e.word c1)) (eval LL x (encodeSeq es cs2'))) := by
              rw [heq_eval]
          _ = eval LL x (encodeSeq es cs2') := LL.cancel _ _

lemma bessel_0 : bessel 0 = 1 := by rw [bessel]
lemma bessel_1 : bessel 1 = 1 := by rw [bessel]; simp [bessel_0]
lemma bessel_2 : bessel 2 = 3 := by rw [bessel]; simp [Fin.sum_univ_two, bessel_0, bessel_1]
lemma bessel_3 : bessel 3 = 19 := by
  rw [bessel]; simp [Fin.sum_univ_three, bessel_0, bessel_1, bessel_2]

lemma smith_7 : smith 7 = 1000 := by
  unfold smith
  simp [Finset.sum_Icc_succ_top, Finset.sum_range_succ, bessel_2, bessel_3]
  decide

theorem contradiction_of_checks
    (t1 : List (ℕ × ℕ × ℕ))
    (g2 g3 g4 g5 : List (List (ℕ × ℕ)))
    (v1 v2 v3 v4 v5 u1 u2 u3 u4 u5 : List MVec)
    (ht1 : t1.all (fun p => p.1 < 7 && p.2.1 < 7 && p.2.2 < 7) = true)
    (hg2 : g2.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true)
    (hg3 : g3.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true)
    (hg4 : g4.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true)
    (hg5 : g5.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true)
    (hs1 : listMVecEq v1 (t1.map fun (i, j, k) => encodeSVec (assocOddGenS [([i], .z1)] j k)) = true)
    (hs2 : listMVecEq v2 (stepGrouped v1 g2) = true)
    (hs3 : listMVecEq v3 (stepGrouped v2 g3) = true)
    (hs4 : listMVecEq v4 (stepGrouped v3 g4) = true)
    (hs5 : listMVecEq v5 (stepGrouped v4 g5) = true)
    (hdV1 : checkMVecDeg 3 v1 = true) (hdU1 : checkMVecDeg 3 u1 = true)
    (hdV2 : checkMVecDeg 5 v2 = true) (hdU2 : checkMVecDeg 5 u2 = true)
    (hdV3 : checkMVecDeg 7 v3 = true) (hdU3 : checkMVecDeg 7 u3 = true)
    (hdV4 : checkMVecDeg 9 v4 = true) (hdU4 : checkMVecDeg 9 u4 = true)
    (hdV5 : checkMVecDeg 11 v5 = true) (hdU5 : checkMVecDeg 11 u5 = true)
    (hdual1 : checkDualFast v1 u1 = true)
    (hdual2 : checkDualFast v2 u2 = true)
    (hdual3 : checkDualFast v3 u3 = true)
    (hdual4 : checkDualFast v4 u4 = true)
    (hdual5 : checkDualFast v5 u5 = true)
    (hlen1 : u1.length = v1.length) (hlen2 : u2.length = v2.length)
    (hlen3 : u3.length = v3.length) (hlen4 : u4.length = v4.length)
    (hlen5 : u5.length = v5.length)
    (htotal : v1.length + v2.length + v3.length + v4.length + v5.length = 1001) :
    ¬ prediction := by
  intro hpred
  obtain ⟨m, hm_smith, hm_card⟩ := hpred 7 (by omega)
  have hm_eq : m = 1000 := by rw [smith_7] at hm_smith; omega
  subst hm_eq
  set w1 := step1Words t1
  set w2 := stepWords w1 g2
  set w3 := stepWords w2 g3
  set w4 := stepWords w3 g4
  set w5 := stepWords w4 g5
  have hL1 : LevelSpec 3 1 w1 v1 := step1Words_spec t1 v1 ht1 hs1
  have hL2 : LevelSpec 5 2 w2 v2 := stepWords_spec 3 1 (by omega) (by decide) w1 v1 hL1 hdV1 g2 hg2 v2 hs2
  have hL3 : LevelSpec 7 3 w3 v3 := stepWords_spec 5 2 (by omega) (by decide) w2 v2 hL2 hdV2 g3 hg3 v3 hs3
  have hL4 : LevelSpec 9 4 w4 v4 := stepWords_spec 7 3 (by omega) (by decide) w3 v3 hL3 hdV3 g4 hg4 v4 hs4
  have hL5 : LevelSpec 11 5 w5 v5 := stepWords_spec 9 4 (by omega) (by decide) w4 v4 hL4 hdV4 g5 hg5 v5 hs5
  have hG1 := mkGroup_spec 3 1 (by omega) w1 v1 u1 hL1 hlen1 hdV1 hdU1 hdual1
  have hG2 := mkGroup_spec 5 2 (by omega) w2 v2 u2 hL2 hlen2 hdV2 hdU2 hdual2
  have hG3 := mkGroup_spec 7 3 (by omega) w3 v3 u3 hL3 hlen3 hdV3 hdU3 hdual3
  have hG4 := mkGroup_spec 9 4 (by omega) w4 v4 u4 hL4 hlen4 hdV4 hdU4 hdual4
  have hG5 := mkGroup_spec 11 5 (by omega) w5 v5 u5 hL5 hlen5 hdV5 hdU5 hdual5
  set E45 := mkGroup 9 4 w4 v4 u4 ++ mkGroup 11 5 w5 v5 u5
  have hE45 : EntryListOK E45 := EntryListOK.append hG4.2.1 hG5.2.1 fun a ha b hb => by
    rw [hG4.2.2 a ha, hG5.2.2 b hb]; omega
  set E345 := mkGroup 7 3 w3 v3 u3 ++ E45
  have hE345 : EntryListOK E345 := EntryListOK.append hG3.2.1 hE45 fun a ha b hb => by
    rcases List.mem_append.mp hb with hb4 | hb5
    · rw [hG3.2.2 a ha, hG4.2.2 b hb4]; omega
    · rw [hG3.2.2 a ha, hG5.2.2 b hb5]; omega
  set E2345 := mkGroup 5 2 w2 v2 u2 ++ E345
  have hE2345 : EntryListOK E2345 := EntryListOK.append hG2.2.1 hE345 fun a ha b hb => by
    rcases List.mem_append.mp hb with hb3 | hb45
    · rw [hG2.2.2 a ha, hG3.2.2 b hb3]; omega
    · rcases List.mem_append.mp hb45 with hb4 | hb5
      · rw [hG2.2.2 a ha, hG4.2.2 b hb4]; omega
      · rw [hG2.2.2 a ha, hG5.2.2 b hb5]; omega
  set E := mkGroup 3 1 w1 v1 u1 ++ E2345
  have hE : EntryListOK E := EntryListOK.append hG1.2.1 hE2345 fun a ha b hb => by
    rcases List.mem_append.mp hb with hb2 | hb345
    · rw [hG1.2.2 a ha, hG2.2.2 b hb2]; omega
    · rcases List.mem_append.mp hb345 with hb3 | hb45
      · rw [hG1.2.2 a ha, hG3.2.2 b hb3]; omega
      · rcases List.mem_append.mp hb45 with hb4 | hb5
        · rw [hG1.2.2 a ha, hG4.2.2 b hb4]; omega
        · rw [hG1.2.2 a ha, hG5.2.2 b hb5]; omega
  have hE_len : E.length = 1001 := by
    simp only [E, E2345, E345, E45, List.length_append, hG1.1, hG2.1, hG3.1, hG4.1, hG5.1,
      hL1.1, hL2.1, hL3.1, hL4.1, hL5.1]
    omega
  let Φ : (Fin E.length → Fin 3) → ↥(derived 7) := fun c =>
    ⟨Quotient.mk (laws 7) (encodeSeq E (List.ofFn c)),
      ⟨encodeSeq E (List.ofFn c), encodeSeq_derived E (List.ofFn c) hE.1, rfl⟩⟩
  have hΦ : Function.Injective Φ := by
    intro c1 c2 hc
    have hq : Quotient.mk (laws 7) (encodeSeq E (List.ofFn c1)) =
        Quotient.mk (laws 7) (encodeSeq E (List.ofFn c2)) :=
      congrArg Subtype.val hc
    have hlist : List.ofFn c1 = List.ofFn c2 :=
      encodeSeq_inj E hE (List.ofFn c1) (List.ofFn c2) (by simp) (by simp) hq
    exact List.ofFn_injective hlist
  have hfin : Finite ↥(derived 7) := by
    apply Nat.finite_of_card_ne_zero
    rw [hm_card]
    positivity
  have hle : Nat.card (Fin E.length → Fin 3) ≤ Nat.card ↥(derived 7) :=
    @Nat.card_le_card_of_injective _ _ hfin Φ hΦ
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, hE_len, hm_card] at hle
  exact absurd hle (not_le_of_gt (Nat.pow_lt_pow_right (by omega) (by omega)))

-- 9. Concrete tables and computational verification for n = 7

def T1 : List (Nat × Nat × Nat) := [(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 3, 4), (0, 3, 5), (0, 3, 6), (0, 4, 5), (0, 4, 6), (0, 5, 6), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 3, 4), (1, 3, 5), (1, 3, 6), (1, 4, 5), (1, 4, 6), (1, 5, 6), (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 4, 5), (2, 4, 6), (2, 5, 6), (3, 4, 5), (3, 4, 6), (3, 5, 6), (4, 5, 6)]
def V1 : List MVec := [[(134, .z1), (261, .z2), (515, .z1)], [(138, .z1), (265, .z2), (1027, .z1)], [(146, .z1), (273, .z2), (2051, .z1)], [(162, .z1), (289, .z2), (4099, .z1)], [(194, .z1), (321, .z2), (8195, .z1)], [(140, .z1), (521, .z2), (1029, .z1)], [(148, .z1), (529, .z2), (2053, .z1)], [(164, .z1), (545, .z2), (4101, .z1)], [(196, .z1), (577, .z2), (8197, .z1)], [(152, .z1), (1041, .z2), (2057, .z1)], [(168, .z1), (1057, .z2), (4105, .z1)], [(200, .z1), (1089, .z2), (8201, .z1)], [(176, .z1), (2081, .z2), (4113, .z1)], [(208, .z1), (2113, .z2), (8209, .z1)], [(224, .z1), (4161, .z2), (8225, .z1)], [(268, .z1), (522, .z2), (1030, .z1)], [(276, .z1), (530, .z2), (2054, .z1)], [(292, .z1), (546, .z2), (4102, .z1)], [(324, .z1), (578, .z2), (8198, .z1)], [(280, .z1), (1042, .z2), (2058, .z1)], [(296, .z1), (1058, .z2), (4106, .z1)], [(328, .z1), (1090, .z2), (8202, .z1)], [(304, .z1), (2082, .z2), (4114, .z1)], [(336, .z1), (2114, .z2), (8210, .z1)], [(352, .z1), (4162, .z2), (8226, .z1)], [(536, .z1), (1044, .z2), (2060, .z1)], [(552, .z1), (1060, .z2), (4108, .z1)], [(584, .z1), (1092, .z2), (8204, .z1)], [(560, .z1), (2084, .z2), (4116, .z1)], [(592, .z1), (2116, .z2), (8212, .z1)], [(608, .z1), (4164, .z2), (8228, .z1)], [(1072, .z1), (2088, .z2), (4120, .z1)], [(1104, .z1), (2120, .z2), (8216, .z1)], [(1120, .z1), (4168, .z2), (8232, .z1)], [(2144, .z1), (4176, .z2), (8240, .z1)]]
def U1 : List MVec := [[(134, .z1)], [(138, .z1)], [(146, .z1)], [(162, .z1)], [(194, .z1)], [(140, .z1)], [(148, .z1)], [(164, .z1)], [(196, .z1)], [(152, .z1)], [(168, .z1)], [(200, .z1)], [(176, .z1)], [(208, .z1)], [(224, .z1)], [(268, .z1)], [(276, .z1)], [(292, .z1)], [(324, .z1)], [(280, .z1)], [(296, .z1)], [(328, .z1)], [(304, .z1)], [(336, .z1)], [(352, .z1)], [(536, .z1)], [(552, .z1)], [(584, .z1)], [(560, .z1)], [(592, .z1)], [(608, .z1)], [(1072, .z1)], [(1104, .z1)], [(1120, .z1)], [(2144, .z1)]]
def V2_0 : List MVec := [[(397, .z2), (651, .z1), (1159, .z2), (16399, .z1)], [(405, .z2), (659, .z1), (2183, .z2), (16407, .z1)], [(421, .z2), (675, .z1), (4231, .z2), (16423, .z1)], [(453, .z2), (707, .z1), (8327, .z2), (16455, .z1)], [(398, .z2), (779, .z1), (1287, .z2), (32783, .z1)], [(406, .z2), (787, .z1), (2311, .z2), (32791, .z1)], [(422, .z2), (803, .z1), (4359, .z2), (32807, .z1)], [(454, .z2), (835, .z1), (8455, .z2), (32839, .z1)], [(654, .z2), (781, .z1), (1543, .z2), (65551, .z1)], [(662, .z2), (789, .z1), (2567, .z2), (65559, .z1)], [(678, .z2), (805, .z1), (4615, .z2), (65575, .z1)], [(710, .z2), (837, .z1), (8711, .z2), (65607, .z1)], [(412, .z2), (666, .z1), (793, .z2), (1174, .z1), (1301, .z2), (1555, .z1), (2190, .z2), (2317, .z1), (2571, .z2), (16414, .z1), (32797, .z2), (65563, .z1)], [(428, .z2), (682, .z1), (809, .z2), (1190, .z1), (1317, .z2), (1571, .z1), (4238, .z2), (4365, .z1), (4619, .z2), (16430, .z1), (32813, .z2), (65579, .z1)], [(460, .z2), (714, .z1), (841, .z2), (1222, .z1), (1349, .z2), (1603, .z1), (8334, .z2), (8461, .z1), (8715, .z2), (16462, .z1), (32845, .z2), (65611, .z1)], [(436, .z2), (690, .z1), (817, .z2), (2214, .z1), (2341, .z2), (2595, .z1), (4246, .z2), (4373, .z1), (4627, .z2), (16438, .z1), (32821, .z2), (65587, .z1)], [(468, .z2), (722, .z1), (849, .z2), (2246, .z1), (2373, .z2), (2627, .z1), (8342, .z2), (8469, .z1), (8723, .z2), (16470, .z1), (32853, .z2), (65619, .z1)], [(484, .z2), (738, .z1), (865, .z2), (4294, .z1), (4421, .z2), (4675, .z1), (8358, .z2), (8485, .z1), (8739, .z2), (16486, .z1), (32869, .z2), (65635, .z1)], [(409, .z2), (1171, .z1), (2187, .z2), (16411, .z1)], [(425, .z2), (1187, .z1), (4235, .z2), (16427, .z1)], [(457, .z2), (1219, .z1), (8331, .z2), (16459, .z1)], [(410, .z2), (1299, .z1), (2315, .z2), (32795, .z1)], [(426, .z2), (1315, .z1), (4363, .z2), (32811, .z1)], [(458, .z2), (1347, .z1), (8459, .z2), (32843, .z1)], [(1166, .z2), (1293, .z1), (1547, .z2), (131087, .z1)], [(412, .z1), (666, .z1), (793, .z2), (1174, .z1), (1301, .z2), (1555, .z2), (2190, .z1), (2317, .z2), (3079, .z2), (16414, .z2), (32797, .z1), (131095, .z1)], [(428, .z1), (682, .z1), (809, .z2), (1190, .z1), (1317, .z2), (1571, .z2), (4238, .z1), (4365, .z2), (5127, .z2), (16430, .z2), (32813, .z1), (131111, .z1)], [(460, .z1), (714, .z1), (841, .z2), (1222, .z1), (1349, .z2), (1603, .z2), (8334, .z1), (8461, .z2), (9223, .z2), (16462, .z2), (32845, .z1), (131143, .z1)], [(1178, .z2), (1305, .z1), (3083, .z2), (131099, .z1)], [(1194, .z2), (1321, .z1), (5131, .z2), (131115, .z1)], [(1226, .z2), (1353, .z1), (9227, .z2), (131147, .z1)], [(440, .z2), (1202, .z1), (1329, .z2), (2218, .z1), (2345, .z2), (3107, .z1), (4250, .z2), (4377, .z1), (5139, .z2), (16442, .z1), (32825, .z2), (131123, .z1)], [(472, .z2), (1234, .z1), (1361, .z2), (2250, .z1), (2377, .z2), (3139, .z1), (8346, .z2), (8473, .z1), (9235, .z2), (16474, .z1), (32857, .z2), (131155, .z1)], [(488, .z2), (1250, .z1), (1377, .z2), (4298, .z1), (4425, .z2), (5187, .z1), (8362, .z2), (8489, .z1), (9251, .z2), (16490, .z1), (32873, .z2), (131171, .z1)], [(433, .z2), (2211, .z1), (4243, .z2), (16435, .z1)], [(465, .z2), (2243, .z1), (8339, .z2), (16467, .z1)], [(434, .z2), (2339, .z1), (4371, .z2), (32819, .z1)], [(466, .z2), (2371, .z1), (8467, .z2), (32851, .z1)], [(412, .z2), (666, .z2), (793, .z1), (1174, .z1), (1301, .z2), (2190, .z1), (2317, .z2), (2571, .z2), (3079, .z1), (16414, .z1), (32797, .z2), (262159, .z1)], [(2198, .z2), (2325, .z1), (2579, .z2), (262167, .z1)], [(436, .z1), (690, .z1), (817, .z2), (2214, .z1), (2341, .z2), (2595, .z2), (4246, .z1), (4373, .z2), (6151, .z2), (16438, .z2), (32821, .z1), (262183, .z1)], [(468, .z1), (722, .z1), (849, .z2), (2246, .z1), (2373, .z2), (2627, .z2), (8342, .z1), (8469, .z2), (10247, .z2), (16470, .z2), (32853, .z1), (262215, .z1)], [(2202, .z2), (2329, .z1), (3091, .z2), (262171, .z1)], [(440, .z1), (1202, .z1), (1329, .z2), (2218, .z1), (2345, .z2), (3107, .z2), (4250, .z1), (4377, .z2), (6155, .z2), (16442, .z2), (32825, .z1), (262187, .z1)], [(472, .z1), (1234, .z1), (1361, .z2), (2250, .z1), (2377, .z2), (3139, .z2), (8346, .z1), (8473, .z2), (10251, .z2), (16474, .z2), (32857, .z1), (262219, .z1)], [(2226, .z2), (2353, .z1), (6163, .z2), (262195, .z1)], [(2258, .z2), (2385, .z1), (10259, .z2), (262227, .z1)], [(496, .z2), (2274, .z1), (2401, .z2), (4306, .z1), (4433, .z2), (6211, .z1), (8370, .z2), (8497, .z1), (10275, .z2), (16498, .z1), (32881, .z2), (262243, .z1)], [(481, .z2), (4291, .z1), (8355, .z2), (16483, .z1)], [(482, .z2), (4419, .z1), (8483, .z2), (32867, .z1)], [(428, .z2), (682, .z2), (809, .z1), (1190, .z1), (1317, .z2), (4238, .z1), (4365, .z2), (4619, .z2), (5127, .z1), (16430, .z1), (32813, .z2), (524303, .z1)], [(436, .z2), (690, .z2), (817, .z1), (2214, .z1), (2341, .z2), (4246, .z1), (4373, .z2), (4627, .z2), (6151, .z1), (16438, .z1), (32821, .z2), (524311, .z1)], [(4262, .z2), (4389, .z1), (4643, .z2), (524327, .z1)], [(484, .z1), (738, .z1), (865, .z2), (4294, .z1), (4421, .z2), (4675, .z2), (8358, .z1), (8485, .z2), (12295, .z2), (16486, .z2), (32869, .z1), (524359, .z1)], [(440, .z2), (1202, .z2), (1329, .z1), (2218, .z1), (2345, .z2), (4250, .z1), (4377, .z2), (5139, .z2), (6155, .z1), (16442, .z1), (32825, .z2), (524315, .z1)], [(4266, .z2), (4393, .z1), (5155, .z2), (524331, .z1)], [(488, .z1), (1250, .z1), (1377, .z2), (4298, .z1), (4425, .z2), (5187, .z2), (8362, .z1), (8489, .z2), (12299, .z2), (16490, .z2), (32873, .z1), (524363, .z1)], [(4274, .z2), (4401, .z1), (6179, .z2), (524339, .z1)], [(496, .z1), (2274, .z1), (2401, .z2), (4306, .z1), (4433, .z2), (6211, .z2), (8370, .z1), (8497, .z2), (12307, .z2), (16498, .z2), (32881, .z1), (524371, .z1)], [(4322, .z2), (4449, .z1), (12323, .z2), (524387, .z1)], [(460, .z2), (714, .z2), (841, .z1), (1222, .z1), (1349, .z2), (8334, .z1), (8461, .z2), (8715, .z2), (9223, .z1), (16462, .z1), (32845, .z2), (1048591, .z1)], [(468, .z2), (722, .z2), (849, .z1), (2246, .z1), (2373, .z2), (8342, .z1), (8469, .z2), (8723, .z2), (10247, .z1), (16470, .z1), (32853, .z2), (1048599, .z1)], [(484, .z2), (738, .z2), (865, .z1), (4294, .z1), (4421, .z2), (8358, .z1), (8485, .z2), (8739, .z2), (12295, .z1), (16486, .z1), (32869, .z2), (1048615, .z1)], [(8390, .z2), (8517, .z1), (8771, .z2), (1048647, .z1)], [(472, .z2), (1234, .z2), (1361, .z1), (2250, .z1), (2377, .z2), (8346, .z1), (8473, .z2), (9235, .z2), (10251, .z1), (16474, .z1), (32857, .z2), (1048603, .z1)], [(488, .z2), (1250, .z2), (1377, .z1), (4298, .z1), (4425, .z2), (8362, .z1), (8489, .z2), (9251, .z2), (12299, .z1), (16490, .z1), (32873, .z2), (1048619, .z1)], [(8394, .z2), (8521, .z1), (9283, .z2), (1048651, .z1)], [(496, .z2), (2274, .z2), (2401, .z1), (4306, .z1), (4433, .z2), (8370, .z1), (8497, .z2), (10275, .z2), (12307, .z1), (16498, .z1), (32881, .z2), (1048627, .z1)], [(8402, .z2), (8529, .z1), (10307, .z2), (1048659, .z1)], [(8418, .z2), (8545, .z1), (12355, .z2), (1048675, .z1)], [(665, .z2), (1173, .z1), (2189, .z2), (16413, .z1)], [(681, .z2), (1189, .z1), (4237, .z2), (16429, .z1)], [(713, .z2), (1221, .z1), (8333, .z2), (16461, .z1)], [(412, .z1), (666, .z1), (793, .z1), (1174, .z2), (1301, .z2), (1555, .z2), (2190, .z2), (2571, .z2), (3079, .z1), (16414, .z1), (65563, .z1), (131095, .z2)], [(428, .z1), (682, .z1), (809, .z1), (1190, .z2), (1317, .z2), (1571, .z2), (4238, .z2), (4619, .z2), (5127, .z1), (16430, .z1), (65579, .z1), (131111, .z2)], [(460, .z1), (714, .z1), (841, .z1), (1222, .z2), (1349, .z2), (1603, .z2), (8334, .z2), (8715, .z2), (9223, .z1), (16462, .z1), (65611, .z1), (131143, .z2)], [(668, .z2), (1557, .z1), (2573, .z2), (65565, .z1)], [(684, .z2), (1573, .z1), (4621, .z2), (65581, .z1)], [(716, .z2), (1605, .z1), (8717, .z2), (65613, .z1)], [(1180, .z2), (1561, .z1), (3085, .z2), (131101, .z1)]]
def V2_1 : List MVec := [[(1196, .z2), (1577, .z1), (5133, .z2), (131117, .z1)], [(1228, .z2), (1609, .z1), (9229, .z2), (131149, .z1)], [(696, .z2), (1204, .z1), (1585, .z2), (2220, .z1), (2601, .z2), (3109, .z1), (4252, .z2), (4633, .z1), (5141, .z2), (16444, .z1), (65593, .z2), (131125, .z1)], [(728, .z2), (1236, .z1), (1617, .z2), (2252, .z1), (2633, .z2), (3141, .z1), (8348, .z2), (8729, .z1), (9237, .z2), (16476, .z1), (65625, .z2), (131157, .z1)], [(744, .z2), (1252, .z1), (1633, .z2), (4300, .z1), (4681, .z2), (5189, .z1), (8364, .z2), (8745, .z1), (9253, .z2), (16492, .z1), (65641, .z2), (131173, .z1)], [(689, .z2), (2213, .z1), (4245, .z2), (16437, .z1)], [(721, .z2), (2245, .z1), (8341, .z2), (16469, .z1)], [(436, .z1), (690, .z1), (817, .z1), (2214, .z2), (2341, .z2), (2595, .z2), (4246, .z2), (4627, .z2), (6151, .z1), (16438, .z1), (65587, .z1), (262183, .z2)], [(468, .z1), (722, .z1), (849, .z1), (2246, .z2), (2373, .z2), (2627, .z2), (8342, .z2), (8723, .z2), (10247, .z1), (16470, .z1), (65619, .z1), (262215, .z2)], [(692, .z2), (2597, .z1), (4629, .z2), (65589, .z1)], [(724, .z2), (2629, .z1), (8725, .z2), (65621, .z1)], [(2204, .z2), (2585, .z1), (3093, .z2), (262173, .z1)], [(696, .z1), (1204, .z1), (1585, .z2), (2220, .z1), (2601, .z2), (3109, .z2), (4252, .z1), (4633, .z2), (6157, .z2), (16444, .z2), (65593, .z1), (262189, .z1)], [(728, .z1), (1236, .z1), (1617, .z2), (2252, .z1), (2633, .z2), (3141, .z2), (8348, .z1), (8729, .z2), (10253, .z2), (16476, .z2), (65625, .z1), (262221, .z1)], [(2228, .z2), (2609, .z1), (6165, .z2), (262197, .z1)], [(2260, .z2), (2641, .z1), (10261, .z2), (262229, .z1)], [(752, .z2), (2276, .z1), (2657, .z2), (4308, .z1), (4689, .z2), (6213, .z1), (8372, .z2), (8753, .z1), (10277, .z2), (16500, .z1), (65649, .z2), (262245, .z1)], [(737, .z2), (4293, .z1), (8357, .z2), (16485, .z1)], [(484, .z1), (738, .z1), (865, .z1), (4294, .z2), (4421, .z2), (4675, .z2), (8358, .z2), (8739, .z2), (12295, .z1), (16486, .z1), (65635, .z1), (524359, .z2)], [(740, .z2), (4677, .z1), (8741, .z2), (65637, .z1)], [(696, .z2), (1204, .z2), (1585, .z1), (2220, .z1), (2601, .z2), (4252, .z1), (4633, .z2), (5141, .z2), (6157, .z1), (16444, .z1), (65593, .z2), (524317, .z1)], [(4268, .z2), (4649, .z1), (5157, .z2), (524333, .z1)], [(744, .z1), (1252, .z1), (1633, .z2), (4300, .z1), (4681, .z2), (5189, .z2), (8364, .z1), (8745, .z2), (12301, .z2), (16492, .z2), (65641, .z1), (524365, .z1)], [(4276, .z2), (4657, .z1), (6181, .z2), (524341, .z1)], [(752, .z1), (2276, .z1), (2657, .z2), (4308, .z1), (4689, .z2), (6213, .z2), (8372, .z1), (8753, .z2), (12309, .z2), (16500, .z2), (65649, .z1), (524373, .z1)], [(4324, .z2), (4705, .z1), (12325, .z2), (524389, .z1)], [(728, .z2), (1236, .z2), (1617, .z1), (2252, .z1), (2633, .z2), (8348, .z1), (8729, .z2), (9237, .z2), (10253, .z1), (16476, .z1), (65625, .z2), (1048605, .z1)], [(744, .z2), (1252, .z2), (1633, .z1), (4300, .z1), (4681, .z2), (8364, .z1), (8745, .z2), (9253, .z2), (12301, .z1), (16492, .z1), (65641, .z2), (1048621, .z1)], [(8396, .z2), (8777, .z1), (9285, .z2), (1048653, .z1)], [(752, .z2), (2276, .z2), (2657, .z1), (4308, .z1), (4689, .z2), (8372, .z1), (8753, .z2), (10277, .z2), (12309, .z1), (16500, .z1), (65649, .z2), (1048629, .z1)], [(8404, .z2), (8785, .z1), (10309, .z2), (1048661, .z1)], [(8420, .z2), (8801, .z1), (12357, .z2), (1048677, .z1)], [(1201, .z2), (2217, .z1), (4249, .z2), (16441, .z1)], [(1233, .z2), (2249, .z1), (8345, .z2), (16473, .z1)], [(440, .z1), (1202, .z1), (1329, .z1), (2218, .z2), (2345, .z2), (3107, .z2), (4250, .z2), (5139, .z2), (6155, .z1), (16442, .z1), (131123, .z1), (262187, .z2)], [(472, .z1), (1234, .z1), (1361, .z1), (2250, .z2), (2377, .z2), (3139, .z2), (8346, .z2), (9235, .z2), (10251, .z1), (16474, .z1), (131155, .z1), (262219, .z2)], [(696, .z1), (1204, .z1), (1585, .z1), (2220, .z2), (2601, .z2), (3109, .z2), (4252, .z2), (5141, .z2), (6157, .z1), (16444, .z1), (131125, .z1), (262189, .z2)], [(728, .z1), (1236, .z1), (1617, .z1), (2252, .z2), (2633, .z2), (3141, .z2), (8348, .z2), (9237, .z2), (10253, .z1), (16476, .z1), (131157, .z1), (262221, .z2)], [(1208, .z2), (3113, .z1), (5145, .z2), (131129, .z1)], [(1240, .z2), (3145, .z1), (9241, .z2), (131161, .z1)], [(2232, .z2), (3121, .z1), (6169, .z2), (262201, .z1)], [(2264, .z2), (3153, .z1), (10265, .z2), (262233, .z1)], [(1264, .z2), (2280, .z1), (3169, .z2), (4312, .z1), (5201, .z2), (6217, .z1), (8376, .z2), (9265, .z1), (10281, .z2), (16504, .z1), (131185, .z2), (262249, .z1)], [(1249, .z2), (4297, .z1), (8361, .z2), (16489, .z1)], [(488, .z1), (1250, .z1), (1377, .z1), (4298, .z2), (4425, .z2), (5187, .z2), (8362, .z2), (9251, .z2), (12299, .z1), (16490, .z1), (131171, .z1), (524363, .z2)], [(744, .z1), (1252, .z1), (1633, .z1), (4300, .z2), (4681, .z2), (5189, .z2), (8364, .z2), (9253, .z2), (12301, .z1), (16492, .z1), (131173, .z1), (524365, .z2)], [(1256, .z2), (5193, .z1), (9257, .z2), (131177, .z1)], [(4280, .z2), (5169, .z1), (6185, .z2), (524345, .z1)], [(1264, .z1), (2280, .z1), (3169, .z2), (4312, .z1), (5201, .z2), (6217, .z2), (8376, .z1), (9265, .z2), (12313, .z2), (16504, .z2), (131185, .z1), (524377, .z1)], [(4328, .z2), (5217, .z1), (12329, .z2), (524393, .z1)], [(1264, .z2), (2280, .z2), (3169, .z1), (4312, .z1), (5201, .z2), (8376, .z1), (9265, .z2), (10281, .z2), (12313, .z1), (16504, .z1), (131185, .z2), (1048633, .z1)], [(8408, .z2), (9297, .z1), (10313, .z2), (1048665, .z1)], [(8424, .z2), (9313, .z1), (12361, .z2), (1048681, .z1)], [(2273, .z2), (4305, .z1), (8369, .z2), (16497, .z1)], [(496, .z1), (2274, .z1), (2401, .z1), (4306, .z2), (4433, .z2), (6211, .z2), (8370, .z2), (10275, .z2), (12307, .z1), (16498, .z1), (262243, .z1), (524371, .z2)], [(752, .z1), (2276, .z1), (2657, .z1), (4308, .z2), (4689, .z2), (6213, .z2), (8372, .z2), (10277, .z2), (12309, .z1), (16500, .z1), (262245, .z1), (524373, .z2)], [(1264, .z1), (2280, .z1), (3169, .z1), (4312, .z2), (5201, .z2), (6217, .z2), (8376, .z2), (10281, .z2), (12313, .z1), (16504, .z1), (262249, .z1), (524377, .z2)], [(2288, .z2), (6225, .z1), (10289, .z2), (262257, .z1)], [(4336, .z2), (6241, .z1), (12337, .z2), (524401, .z1)], [(8432, .z2), (10337, .z1), (12369, .z2), (1048689, .z1)], [(794, .z2), (1302, .z1), (2318, .z2), (32798, .z1)], [(810, .z2), (1318, .z1), (4366, .z2), (32814, .z1)], [(842, .z2), (1350, .z1), (8462, .z2), (32846, .z1)], [(796, .z2), (1558, .z1), (2574, .z2), (65566, .z1)], [(812, .z2), (1574, .z1), (4622, .z2), (65582, .z1)], [(844, .z2), (1606, .z1), (8718, .z2), (65614, .z1)], [(1308, .z2), (1562, .z1), (3086, .z2), (131102, .z1)], [(1324, .z2), (1578, .z1), (5134, .z2), (131118, .z1)], [(1356, .z2), (1610, .z1), (9230, .z2), (131150, .z1)], [(824, .z2), (1332, .z1), (1586, .z2), (2348, .z1), (2602, .z2), (3110, .z1), (4380, .z2), (4634, .z1), (5142, .z2), (32828, .z1), (65594, .z2), (131126, .z1)], [(856, .z2), (1364, .z1), (1618, .z2), (2380, .z1), (2634, .z2), (3142, .z1), (8476, .z2), (8730, .z1), (9238, .z2), (32860, .z1), (65626, .z2), (131158, .z1)], [(872, .z2), (1380, .z1), (1634, .z2), (4428, .z1), (4682, .z2), (5190, .z1), (8492, .z2), (8746, .z1), (9254, .z2), (32876, .z1), (65642, .z2), (131174, .z1)], [(818, .z2), (2342, .z1), (4374, .z2), (32822, .z1)], [(850, .z2), (2374, .z1), (8470, .z2), (32854, .z1)], [(820, .z2), (2598, .z1), (4630, .z2), (65590, .z1)], [(852, .z2), (2630, .z1), (8726, .z2), (65622, .z1)], [(2332, .z2), (2586, .z1), (3094, .z2), (262174, .z1)], [(824, .z1), (1332, .z1), (1586, .z2), (2348, .z1), (2602, .z2), (3110, .z2), (4380, .z1), (4634, .z2), (6158, .z2), (32828, .z2), (65594, .z1), (262190, .z1)], [(856, .z1), (1364, .z1), (1618, .z2), (2380, .z1), (2634, .z2), (3142, .z2), (8476, .z1), (8730, .z2), (10254, .z2), (32860, .z2), (65626, .z1), (262222, .z1)], [(2356, .z2), (2610, .z1), (6166, .z2), (262198, .z1)]]
def V2_2 : List MVec := [[(2388, .z2), (2642, .z1), (10262, .z2), (262230, .z1)], [(880, .z2), (2404, .z1), (2658, .z2), (4436, .z1), (4690, .z2), (6214, .z1), (8500, .z2), (8754, .z1), (10278, .z2), (32884, .z1), (65650, .z2), (262246, .z1)], [(866, .z2), (4422, .z1), (8486, .z2), (32870, .z1)], [(868, .z2), (4678, .z1), (8742, .z2), (65638, .z1)], [(824, .z2), (1332, .z2), (1586, .z1), (2348, .z1), (2602, .z2), (4380, .z1), (4634, .z2), (5142, .z2), (6158, .z1), (32828, .z1), (65594, .z2), (524318, .z1)], [(4396, .z2), (4650, .z1), (5158, .z2), (524334, .z1)], [(872, .z1), (1380, .z1), (1634, .z2), (4428, .z1), (4682, .z2), (5190, .z2), (8492, .z1), (8746, .z2), (12302, .z2), (32876, .z2), (65642, .z1), (524366, .z1)], [(4404, .z2), (4658, .z1), (6182, .z2), (524342, .z1)], [(880, .z1), (2404, .z1), (2658, .z2), (4436, .z1), (4690, .z2), (6214, .z2), (8500, .z1), (8754, .z2), (12310, .z2), (32884, .z2), (65650, .z1), (524374, .z1)], [(4452, .z2), (4706, .z1), (12326, .z2), (524390, .z1)], [(856, .z2), (1364, .z2), (1618, .z1), (2380, .z1), (2634, .z2), (8476, .z1), (8730, .z2), (9238, .z2), (10254, .z1), (32860, .z1), (65626, .z2), (1048606, .z1)], [(872, .z2), (1380, .z2), (1634, .z1), (4428, .z1), (4682, .z2), (8492, .z1), (8746, .z2), (9254, .z2), (12302, .z1), (32876, .z1), (65642, .z2), (1048622, .z1)], [(8524, .z2), (8778, .z1), (9286, .z2), (1048654, .z1)], [(880, .z2), (2404, .z2), (2658, .z1), (4436, .z1), (4690, .z2), (8500, .z1), (8754, .z2), (10278, .z2), (12310, .z1), (32884, .z1), (65650, .z2), (1048630, .z1)], [(8532, .z2), (8786, .z1), (10310, .z2), (1048662, .z1)], [(8548, .z2), (8802, .z1), (12358, .z2), (1048678, .z1)], [(1330, .z2), (2346, .z1), (4378, .z2), (32826, .z1)], [(1362, .z2), (2378, .z1), (8474, .z2), (32858, .z1)], [(824, .z1), (1332, .z1), (1586, .z1), (2348, .z2), (2602, .z2), (3110, .z2), (4380, .z2), (5142, .z2), (6158, .z1), (32828, .z1), (131126, .z1), (262190, .z2)], [(856, .z1), (1364, .z1), (1618, .z1), (2380, .z2), (2634, .z2), (3142, .z2), (8476, .z2), (9238, .z2), (10254, .z1), (32860, .z1), (131158, .z1), (262222, .z2)], [(1336, .z2), (3114, .z1), (5146, .z2), (131130, .z1)], [(1368, .z2), (3146, .z1), (9242, .z2), (131162, .z1)], [(2360, .z2), (3122, .z1), (6170, .z2), (262202, .z1)], [(2392, .z2), (3154, .z1), (10266, .z2), (262234, .z1)], [(1392, .z2), (2408, .z1), (3170, .z2), (4440, .z1), (5202, .z2), (6218, .z1), (8504, .z2), (9266, .z1), (10282, .z2), (32888, .z1), (131186, .z2), (262250, .z1)], [(1378, .z2), (4426, .z1), (8490, .z2), (32874, .z1)], [(872, .z1), (1380, .z1), (1634, .z1), (4428, .z2), (4682, .z2), (5190, .z2), (8492, .z2), (9254, .z2), (12302, .z1), (32876, .z1), (131174, .z1), (524366, .z2)], [(1384, .z2), (5194, .z1), (9258, .z2), (131178, .z1)], [(4408, .z2), (5170, .z1), (6186, .z2), (524346, .z1)], [(1392, .z1), (2408, .z1), (3170, .z2), (4440, .z1), (5202, .z2), (6218, .z2), (8504, .z1), (9266, .z2), (12314, .z2), (32888, .z2), (131186, .z1), (524378, .z1)], [(4456, .z2), (5218, .z1), (12330, .z2), (524394, .z1)], [(1392, .z2), (2408, .z2), (3170, .z1), (4440, .z1), (5202, .z2), (8504, .z1), (9266, .z2), (10282, .z2), (12314, .z1), (32888, .z1), (131186, .z2), (1048634, .z1)], [(8536, .z2), (9298, .z1), (10314, .z2), (1048666, .z1)], [(8552, .z2), (9314, .z1), (12362, .z2), (1048682, .z1)], [(2402, .z2), (4434, .z1), (8498, .z2), (32882, .z1)], [(880, .z1), (2404, .z1), (2658, .z1), (4436, .z2), (4690, .z2), (6214, .z2), (8500, .z2), (10278, .z2), (12310, .z1), (32884, .z1), (262246, .z1), (524374, .z2)], [(1392, .z1), (2408, .z1), (3170, .z1), (4440, .z2), (5202, .z2), (6218, .z2), (8504, .z2), (10282, .z2), (12314, .z1), (32888, .z1), (262250, .z1), (524378, .z2)], [(2416, .z2), (6226, .z1), (10290, .z2), (262258, .z1)], [(4464, .z2), (6242, .z1), (12338, .z2), (524402, .z1)], [(8560, .z2), (10338, .z1), (12370, .z2), (1048690, .z1)], [(1588, .z2), (2604, .z1), (4636, .z2), (65596, .z1)], [(1620, .z2), (2636, .z1), (8732, .z2), (65628, .z1)], [(1592, .z2), (3116, .z1), (5148, .z2), (131132, .z1)], [(1624, .z2), (3148, .z1), (9244, .z2), (131164, .z1)], [(2616, .z2), (3124, .z1), (6172, .z2), (262204, .z1)], [(2648, .z2), (3156, .z1), (10268, .z2), (262236, .z1)], [(1648, .z2), (2664, .z1), (3172, .z2), (4696, .z1), (5204, .z2), (6220, .z1), (8760, .z2), (9268, .z1), (10284, .z2), (65656, .z1), (131188, .z2), (262252, .z1)], [(1636, .z2), (4684, .z1), (8748, .z2), (65644, .z1)], [(1640, .z2), (5196, .z1), (9260, .z2), (131180, .z1)], [(4664, .z2), (5172, .z1), (6188, .z2), (524348, .z1)], [(1648, .z1), (2664, .z1), (3172, .z2), (4696, .z1), (5204, .z2), (6220, .z2), (8760, .z1), (9268, .z2), (12316, .z2), (65656, .z2), (131188, .z1), (524380, .z1)], [(4712, .z2), (5220, .z1), (12332, .z2), (524396, .z1)], [(1648, .z2), (2664, .z2), (3172, .z1), (4696, .z1), (5204, .z2), (8760, .z1), (9268, .z2), (10284, .z2), (12316, .z1), (65656, .z1), (131188, .z2), (1048636, .z1)], [(8792, .z2), (9300, .z1), (10316, .z2), (1048668, .z1)], [(8808, .z2), (9316, .z1), (12364, .z2), (1048684, .z1)], [(2660, .z2), (4692, .z1), (8756, .z2), (65652, .z1)], [(1648, .z1), (2664, .z1), (3172, .z1), (4696, .z2), (5204, .z2), (6220, .z2), (8760, .z2), (10284, .z2), (12316, .z1), (65656, .z1), (262252, .z1), (524380, .z2)], [(2672, .z2), (6228, .z1), (10292, .z2), (262260, .z1)], [(4720, .z2), (6244, .z1), (12340, .z2), (524404, .z1)], [(8816, .z2), (10340, .z1), (12372, .z2), (1048692, .z1)], [(3176, .z2), (5208, .z1), (9272, .z2), (131192, .z1)], [(3184, .z2), (6232, .z1), (10296, .z2), (262264, .z1)], [(5232, .z2), (6248, .z1), (12344, .z2), (524408, .z1)], [(9328, .z2), (10344, .z1), (12376, .z2), (1048696, .z1)]]
def V2 : List MVec := V2_0 ++ V2_1 ++ V2_2
def U2_0 : List MVec := [[(397, .z2)], [(405, .z2)], [(421, .z2)], [(453, .z2)], [(398, .z2)], [(406, .z2)], [(422, .z2)], [(454, .z2)], [(654, .z2)], [(662, .z2)], [(678, .z2)], [(710, .z2)], [(412, .z1), (666, .z2)], [(428, .z1), (682, .z2)], [(460, .z1), (714, .z2)], [(436, .z1), (690, .z2)], [(468, .z1), (722, .z2)], [(484, .z1), (738, .z2)], [(409, .z2)], [(425, .z2)], [(457, .z2)], [(410, .z2)], [(426, .z2)], [(458, .z2)], [(1166, .z2)], [(412, .z2), (1174, .z2)], [(428, .z2), (1190, .z2)], [(460, .z2), (1222, .z2)], [(1178, .z2)], [(1194, .z2)], [(1226, .z2)], [(440, .z1), (1202, .z2)], [(472, .z1), (1234, .z2)], [(488, .z1), (1250, .z2)], [(433, .z2)], [(465, .z2)], [(434, .z2)], [(466, .z2)], [(793, .z2), (1174, .z2)], [(2198, .z2)], [(436, .z2), (2214, .z2)], [(468, .z2), (2246, .z2)], [(2202, .z2)], [(440, .z2), (2218, .z2)], [(472, .z2), (2250, .z2)], [(2226, .z2)], [(2258, .z2)], [(496, .z1), (2274, .z2)], [(481, .z2)], [(482, .z2)], [(809, .z2), (1190, .z2)], [(817, .z2), (2214, .z2)], [(4262, .z2)], [(484, .z2), (4294, .z2)], [(1329, .z2), (2218, .z2)], [(4266, .z2)], [(488, .z2), (4298, .z2)], [(4274, .z2)], [(496, .z2), (4306, .z2)], [(4322, .z2)], [(841, .z2), (1222, .z2)], [(849, .z2), (2246, .z2)], [(865, .z2), (4294, .z2)], [(8390, .z2)], [(1361, .z2), (2250, .z2)], [(1377, .z2), (4298, .z2)], [(8394, .z2)], [(2401, .z2), (4306, .z2)], [(8402, .z2)], [(8418, .z2)], [(665, .z2)], [(681, .z2)], [(713, .z2)], [(666, .z2), (793, .z2)], [(682, .z2), (809, .z2)], [(714, .z2), (841, .z2)], [(668, .z2)], [(684, .z2)], [(716, .z2)], [(1180, .z2)]]
def U2_1 : List MVec := [[(1196, .z2)], [(1228, .z2)], [(696, .z1), (1204, .z2)], [(728, .z1), (1236, .z2)], [(744, .z1), (1252, .z2)], [(689, .z2)], [(721, .z2)], [(690, .z2), (817, .z2)], [(722, .z2), (849, .z2)], [(692, .z2)], [(724, .z2)], [(2204, .z2)], [(696, .z2), (2220, .z2)], [(728, .z2), (2252, .z2)], [(2228, .z2)], [(2260, .z2)], [(752, .z1), (2276, .z2)], [(737, .z2)], [(738, .z2), (865, .z2)], [(740, .z2)], [(1585, .z2), (2220, .z2)], [(4268, .z2)], [(744, .z2), (4300, .z2)], [(4276, .z2)], [(752, .z2), (4308, .z2)], [(4324, .z2)], [(1617, .z2), (2252, .z2)], [(1633, .z2), (4300, .z2)], [(8396, .z2)], [(2657, .z2), (4308, .z2)], [(8404, .z2)], [(8420, .z2)], [(1201, .z2)], [(1233, .z2)], [(1202, .z2), (1329, .z2)], [(1234, .z2), (1361, .z2)], [(1204, .z2), (1585, .z2)], [(1236, .z2), (1617, .z2)], [(1208, .z2)], [(1240, .z2)], [(2232, .z2)], [(2264, .z2)], [(1264, .z1), (2280, .z2)], [(1249, .z2)], [(1250, .z2), (1377, .z2)], [(1252, .z2), (1633, .z2)], [(1256, .z2)], [(4280, .z2)], [(1264, .z2), (4312, .z2)], [(4328, .z2)], [(3169, .z2), (4312, .z2)], [(8408, .z2)], [(8424, .z2)], [(2273, .z2)], [(2274, .z2), (2401, .z2)], [(2276, .z2), (2657, .z2)], [(2280, .z2), (3169, .z2)], [(2288, .z2)], [(4336, .z2)], [(8432, .z2)], [(794, .z2)], [(810, .z2)], [(842, .z2)], [(796, .z2)], [(812, .z2)], [(844, .z2)], [(1308, .z2)], [(1324, .z2)], [(1356, .z2)], [(824, .z1), (1332, .z2)], [(856, .z1), (1364, .z2)], [(872, .z1), (1380, .z2)], [(818, .z2)], [(850, .z2)], [(820, .z2)], [(852, .z2)], [(2332, .z2)], [(824, .z2), (2348, .z2)], [(856, .z2), (2380, .z2)], [(2356, .z2)]]
def U2_2 : List MVec := [[(2388, .z2)], [(880, .z1), (2404, .z2)], [(866, .z2)], [(868, .z2)], [(1586, .z2), (2348, .z2)], [(4396, .z2)], [(872, .z2), (4428, .z2)], [(4404, .z2)], [(880, .z2), (4436, .z2)], [(4452, .z2)], [(1618, .z2), (2380, .z2)], [(1634, .z2), (4428, .z2)], [(8524, .z2)], [(2658, .z2), (4436, .z2)], [(8532, .z2)], [(8548, .z2)], [(1330, .z2)], [(1362, .z2)], [(1332, .z2), (1586, .z2)], [(1364, .z2), (1618, .z2)], [(1336, .z2)], [(1368, .z2)], [(2360, .z2)], [(2392, .z2)], [(1392, .z1), (2408, .z2)], [(1378, .z2)], [(1380, .z2), (1634, .z2)], [(1384, .z2)], [(4408, .z2)], [(1392, .z2), (4440, .z2)], [(4456, .z2)], [(3170, .z2), (4440, .z2)], [(8536, .z2)], [(8552, .z2)], [(2402, .z2)], [(2404, .z2), (2658, .z2)], [(2408, .z2), (3170, .z2)], [(2416, .z2)], [(4464, .z2)], [(8560, .z2)], [(1588, .z2)], [(1620, .z2)], [(1592, .z2)], [(1624, .z2)], [(2616, .z2)], [(2648, .z2)], [(1648, .z1), (2664, .z2)], [(1636, .z2)], [(1640, .z2)], [(4664, .z2)], [(1648, .z2), (4696, .z2)], [(4712, .z2)], [(3172, .z2), (4696, .z2)], [(8792, .z2)], [(8808, .z2)], [(2660, .z2)], [(2664, .z2), (3172, .z2)], [(2672, .z2)], [(4720, .z2)], [(8816, .z2)], [(3176, .z2)], [(3184, .z2)], [(5232, .z2)], [(9328, .z2)]]
def U2 : List MVec := U2_0 ++ U2_1 ++ U2_2
def V3_0 : List MVec := [[(923, .z2), (1431, .z1), (2447, .z2), (16671, .z1), (32927, .z2)], [(939, .z2), (1447, .z1), (4495, .z2), (16687, .z1), (32943, .z2)], [(971, .z2), (1479, .z1), (8591, .z2), (16719, .z1), (32975, .z2)], [(925, .z2), (1687, .z1), (2703, .z2), (16927, .z1), (65695, .z2)], [(941, .z2), (1703, .z1), (4751, .z2), (16943, .z1), (65711, .z2)], [(973, .z2), (1735, .z1), (8847, .z2), (16975, .z1), (65743, .z2)], [(1437, .z2), (1691, .z1), (3215, .z2), (17439, .z1), (131231, .z2)], [(1453, .z2), (1707, .z1), (5263, .z2), (17455, .z1), (131247, .z2)], [(1485, .z2), (1739, .z1), (9359, .z2), (17487, .z1), (131279, .z2)], [(953, .z2), (1461, .z1), (1715, .z2), (2477, .z1), (2731, .z2), (3239, .z1), (4509, .z2), (4763, .z1), (5271, .z2), (16574, .z2), (16701, .z2), (16955, .z1), (17463, .z2), (18479, .z2), (20511, .z1), (32957, .z2), (65723, .z1), (131255, .z2)], [(985, .z2), (1493, .z1), (1747, .z2), (2509, .z1), (2763, .z2), (3271, .z1), (8605, .z2), (8859, .z1), (9367, .z2), (16606, .z2), (16733, .z2), (16987, .z1), (17495, .z2), (18511, .z2), (24607, .z1), (32989, .z2), (65755, .z1), (131287, .z2)], [(1001, .z2), (1509, .z1), (1763, .z2), (4557, .z1), (4811, .z2), (5319, .z1), (8621, .z2), (8875, .z1), (9383, .z2), (16622, .z2), (16749, .z2), (17003, .z1), (17511, .z2), (20559, .z2), (24623, .z1), (33005, .z2), (65771, .z1), (131303, .z2)], [(947, .z2), (2471, .z1), (4503, .z2), (16695, .z1), (32951, .z2)], [(979, .z2), (2503, .z1), (8599, .z2), (16727, .z1), (32983, .z2)], [(949, .z2), (2727, .z1), (4759, .z2), (16951, .z1), (65719, .z2)], [(981, .z2), (2759, .z1), (8855, .z2), (16983, .z1), (65751, .z2)], [(2461, .z2), (2715, .z1), (3223, .z2), (18463, .z1), (262303, .z2)], [(953, .z1), (1461, .z1), (1715, .z2), (2477, .z1), (2731, .z2), (3239, .z2), (4509, .z1), (4763, .z2), (6287, .z2), (16574, .z1), (16701, .z1), (16955, .z2), (17463, .z2), (18479, .z2), (20511, .z2), (32957, .z1), (65723, .z2), (262319, .z2)], [(985, .z1), (1493, .z1), (1747, .z2), (2509, .z1), (2763, .z2), (3271, .z2), (8605, .z1), (8859, .z2), (10383, .z2), (16606, .z1), (16733, .z1), (16987, .z2), (17495, .z2), (18511, .z2), (24607, .z2), (32989, .z1), (65755, .z2), (262351, .z2)], [(2485, .z2), (2739, .z1), (6295, .z2), (18487, .z1), (262327, .z2)], [(2517, .z2), (2771, .z1), (10391, .z2), (18519, .z1), (262359, .z2)], [(1009, .z2), (2533, .z1), (2787, .z2), (4565, .z1), (4819, .z2), (6343, .z1), (8629, .z2), (8883, .z1), (10407, .z2), (16630, .z2), (16757, .z2), (17011, .z1), (18535, .z2), (20567, .z2), (24631, .z1), (33013, .z2), (65779, .z1), (262375, .z2)], [(995, .z2), (4551, .z1), (8615, .z2), (16743, .z1), (32999, .z2)], [(997, .z2), (4807, .z1), (8871, .z2), (16999, .z1), (65767, .z2)], [(953, .z2), (1461, .z2), (1715, .z1), (2477, .z1), (2731, .z2), (4509, .z1), (4763, .z2), (5271, .z2), (6287, .z1), (16574, .z2), (16701, .z2), (16955, .z1), (17463, .z1), (18479, .z2), (20511, .z2), (32957, .z2), (65723, .z1), (524447, .z2)], [(4525, .z2), (4779, .z1), (5287, .z2), (20527, .z1), (524463, .z2)], [(1001, .z1), (1509, .z1), (1763, .z2), (4557, .z1), (4811, .z2), (5319, .z2), (8621, .z1), (8875, .z2), (12431, .z2), (16622, .z1), (16749, .z1), (17003, .z2), (17511, .z2), (20559, .z2), (24623, .z2), (33005, .z1), (65771, .z2), (524495, .z2)], [(4533, .z2), (4787, .z1), (6311, .z2), (20535, .z1), (524471, .z2)], [(1009, .z1), (2533, .z1), (2787, .z2), (4565, .z1), (4819, .z2), (6343, .z2), (8629, .z1), (8883, .z2), (12439, .z2), (16630, .z1), (16757, .z1), (17011, .z2), (18535, .z2), (20567, .z2), (24631, .z2), (33013, .z1), (65779, .z2), (524503, .z2)], [(4581, .z2), (4835, .z1), (12455, .z2), (20583, .z1), (524519, .z2)], [(985, .z2), (1493, .z2), (1747, .z1), (2509, .z1), (2763, .z2), (8605, .z1), (8859, .z2), (9367, .z2), (10383, .z1), (16606, .z2), (16733, .z2), (16987, .z1), (17495, .z1), (18511, .z2), (24607, .z2), (32989, .z2), (65755, .z1), (1048735, .z2)], [(1001, .z2), (1509, .z2), (1763, .z1), (4557, .z1), (4811, .z2), (8621, .z1), (8875, .z2), (9383, .z2), (12431, .z1), (16622, .z2), (16749, .z2), (17003, .z1), (17511, .z1), (20559, .z2), (24623, .z2), (33005, .z2), (65771, .z1), (1048751, .z2)], [(8653, .z2), (8907, .z1), (9415, .z2), (24655, .z1), (1048783, .z2)], [(1009, .z2), (2533, .z2), (2787, .z1), (4565, .z1), (4819, .z2), (8629, .z1), (8883, .z2), (10407, .z2), (12439, .z1), (16630, .z2), (16757, .z2), (17011, .z1), (18535, .z1), (20567, .z2), (24631, .z2), (33013, .z2), (65779, .z1), (1048759, .z2)], [(8661, .z2), (8915, .z1), (10439, .z2), (24663, .z1), (1048791, .z2)], [(8677, .z2), (8931, .z1), (12487, .z2), (24679, .z1), (1048807, .z2)], [(926, .z2), (1815, .z1), (2831, .z2), (33311, .z1), (65823, .z2)], [(942, .z2), (1831, .z1), (4879, .z2), (33327, .z1), (65839, .z2)], [(974, .z2), (1863, .z1), (8975, .z2), (33359, .z1), (65871, .z2)], [(1438, .z2), (1819, .z1), (3343, .z2), (33823, .z1), (131359, .z2)], [(1454, .z2), (1835, .z1), (5391, .z2), (33839, .z1), (131375, .z2)], [(1486, .z2), (1867, .z1), (9487, .z2), (33871, .z1), (131407, .z2)], [(954, .z2), (1462, .z1), (1843, .z2), (2478, .z1), (2859, .z2), (3367, .z1), (4510, .z2), (4891, .z1), (5399, .z2), (16702, .z1), (32958, .z1), (33085, .z1), (33339, .z1), (33847, .z2), (34863, .z2), (36895, .z1), (65851, .z1), (131383, .z2)], [(986, .z2), (1494, .z1), (1875, .z2), (2510, .z1), (2891, .z2), (3399, .z1), (8606, .z2), (8987, .z1), (9495, .z2), (16734, .z1), (32990, .z1), (33117, .z1), (33371, .z1), (33879, .z2), (34895, .z2), (40991, .z1), (65883, .z1), (131415, .z2)], [(1002, .z2), (1510, .z1), (1891, .z2), (4558, .z1), (4939, .z2), (5447, .z1), (8622, .z2), (9003, .z1), (9511, .z2), (16750, .z1), (33006, .z1), (33133, .z1), (33387, .z1), (33895, .z2), (36943, .z2), (41007, .z1), (65899, .z1), (131431, .z2)], [(950, .z2), (2855, .z1), (4887, .z2), (33335, .z1), (65847, .z2)], [(982, .z2), (2887, .z1), (8983, .z2), (33367, .z1), (65879, .z2)], [(2462, .z2), (2843, .z1), (3351, .z2), (34847, .z1), (262431, .z2)], [(954, .z1), (1462, .z1), (1843, .z2), (2478, .z1), (2859, .z2), (3367, .z2), (4510, .z1), (4891, .z2), (6415, .z2), (16702, .z2), (32958, .z2), (33085, .z2), (33339, .z2), (33847, .z2), (34863, .z2), (36895, .z2), (65851, .z2), (262447, .z2)], [(986, .z1), (1494, .z1), (1875, .z2), (2510, .z1), (2891, .z2), (3399, .z2), (8606, .z1), (8987, .z2), (10511, .z2), (16734, .z2), (32990, .z2), (33117, .z2), (33371, .z2), (33879, .z2), (34895, .z2), (40991, .z2), (65883, .z2), (262479, .z2)], [(2486, .z2), (2867, .z1), (6423, .z2), (34871, .z1), (262455, .z2)], [(2518, .z2), (2899, .z1), (10519, .z2), (34903, .z1), (262487, .z2)], [(1010, .z2), (2534, .z1), (2915, .z2), (4566, .z1), (4947, .z2), (6471, .z1), (8630, .z2), (9011, .z1), (10535, .z2), (16758, .z1), (33014, .z1), (33141, .z1), (33395, .z1), (34919, .z2), (36951, .z2), (41015, .z1), (65907, .z1), (262503, .z2)], [(998, .z2), (4935, .z1), (8999, .z2), (33383, .z1), (65895, .z2)], [(954, .z2), (1462, .z2), (1843, .z1), (2478, .z1), (2859, .z2), (4510, .z1), (4891, .z2), (5399, .z2), (6415, .z1), (16702, .z1), (32958, .z1), (33085, .z1), (33339, .z1), (33847, .z1), (34863, .z2), (36895, .z2), (65851, .z1), (524575, .z2)], [(4526, .z2), (4907, .z1), (5415, .z2), (36911, .z1), (524591, .z2)], [(1002, .z1), (1510, .z1), (1891, .z2), (4558, .z1), (4939, .z2), (5447, .z2), (8622, .z1), (9003, .z2), (12559, .z2), (16750, .z2), (33006, .z2), (33133, .z2), (33387, .z2), (33895, .z2), (36943, .z2), (41007, .z2), (65899, .z2), (524623, .z2)], [(4534, .z2), (4915, .z1), (6439, .z2), (36919, .z1), (524599, .z2)], [(1010, .z1), (2534, .z1), (2915, .z2), (4566, .z1), (4947, .z2), (6471, .z2), (8630, .z1), (9011, .z2), (12567, .z2), (16758, .z2), (33014, .z2), (33141, .z2), (33395, .z2), (34919, .z2), (36951, .z2), (41015, .z2), (65907, .z2), (524631, .z2)], [(4582, .z2), (4963, .z1), (12583, .z2), (36967, .z1), (524647, .z2)], [(986, .z2), (1494, .z2), (1875, .z1), (2510, .z1), (2891, .z2), (8606, .z1), (8987, .z2), (9495, .z2), (10511, .z1), (16734, .z1), (32990, .z1), (33117, .z1), (33371, .z1), (33879, .z1), (34895, .z2), (40991, .z2), (65883, .z1), (1048863, .z2)], [(1002, .z2), (1510, .z2), (1891, .z1), (4558, .z1), (4939, .z2), (8622, .z1), (9003, .z2), (9511, .z2), (12559, .z1), (16750, .z1), (33006, .z1), (33133, .z1), (33387, .z1), (33895, .z1), (36943, .z2), (41007, .z2), (65899, .z1), (1048879, .z2)], [(8654, .z2), (9035, .z1), (9543, .z2), (41039, .z1), (1048911, .z2)], [(1010, .z2), (2534, .z2), (2915, .z1), (4566, .z1), (4947, .z2), (8630, .z1), (9011, .z2), (10535, .z2), (12567, .z1), (16758, .z1), (33014, .z1), (33141, .z1), (33395, .z1), (34919, .z1), (36951, .z2), (41015, .z2), (65907, .z1), (1048887, .z2)], [(8662, .z2), (9043, .z1), (10567, .z2), (41047, .z1), (1048919, .z2)], [(8678, .z2), (9059, .z1), (12615, .z2), (41063, .z1), (1048935, .z2)], [(1694, .z2), (1821, .z1), (3599, .z2), (66591, .z1), (131615, .z2)], [(1710, .z2), (1837, .z1), (5647, .z2), (66607, .z1), (131631, .z2)], [(1742, .z2), (1869, .z1), (9743, .z2), (66639, .z1), (131663, .z2)], [(956, .z2), (1718, .z1), (1845, .z2), (2734, .z1), (2861, .z2), (3623, .z1), (4766, .z2), (4893, .z1), (5655, .z2), (16958, .z1), (33341, .z2), (65726, .z1), (65853, .z2), (66107, .z2), (66615, .z2), (67631, .z2), (69663, .z1), (131639, .z2)], [(988, .z2), (1750, .z1), (1877, .z2), (2766, .z1), (2893, .z2), (3655, .z1), (8862, .z2), (8989, .z1), (9751, .z2), (16990, .z1), (33373, .z2), (65758, .z1), (65885, .z2), (66139, .z2), (66647, .z2), (67663, .z2), (73759, .z1), (131671, .z2)], [(1004, .z2), (1766, .z1), (1893, .z2), (4814, .z1), (4941, .z2), (5703, .z1), (8878, .z2), (9005, .z1), (9767, .z2), (17006, .z1), (33389, .z2), (65774, .z1), (65901, .z2), (66155, .z2), (66663, .z2), (69711, .z2), (73775, .z1), (131687, .z2)], [(2718, .z2), (2845, .z1), (3607, .z2), (67615, .z1), (262687, .z2)], [(956, .z1), (1718, .z1), (1845, .z2), (2734, .z1), (2861, .z2), (3623, .z2), (4766, .z1), (4893, .z2), (6671, .z2), (16958, .z2), (33341, .z1), (65726, .z2), (65853, .z1), (66107, .z1), (66615, .z2), (67631, .z2), (69663, .z2), (262703, .z2)], [(988, .z1), (1750, .z1), (1877, .z2), (2766, .z1), (2893, .z2), (3655, .z2), (8862, .z1), (8989, .z2), (10767, .z2), (16990, .z2), (33373, .z1), (65758, .z2), (65885, .z1), (66139, .z1), (66647, .z2), (67663, .z2), (73759, .z2), (262735, .z2)], [(2742, .z2), (2869, .z1), (6679, .z2), (67639, .z1), (262711, .z2)], [(2774, .z2), (2901, .z1), (10775, .z2), (67671, .z1), (262743, .z2)], [(1012, .z2), (2790, .z1), (2917, .z2), (4822, .z1), (4949, .z2), (6727, .z1), (8886, .z2), (9013, .z1), (10791, .z2), (17014, .z1), (33397, .z2), (65782, .z1), (65909, .z2), (66163, .z2), (67687, .z2), (69719, .z2), (73783, .z1), (262759, .z2)], [(956, .z2), (1718, .z2), (1845, .z1), (2734, .z1), (2861, .z2), (4766, .z1), (4893, .z2), (5655, .z2), (6671, .z1), (16958, .z1), (33341, .z2), (65726, .z1), (65853, .z2), (66107, .z2), (66615, .z1), (67631, .z2), (69663, .z2), (524831, .z2)], [(4782, .z2), (4909, .z1), (5671, .z2), (69679, .z1), (524847, .z2)]]
def V3_1 : List MVec := [[(1004, .z1), (1766, .z1), (1893, .z2), (4814, .z1), (4941, .z2), (5703, .z2), (8878, .z1), (9005, .z2), (12815, .z2), (17006, .z2), (33389, .z1), (65774, .z2), (65901, .z1), (66155, .z1), (66663, .z2), (69711, .z2), (73775, .z2), (524879, .z2)], [(4790, .z2), (4917, .z1), (6695, .z2), (69687, .z1), (524855, .z2)], [(1012, .z1), (2790, .z1), (2917, .z2), (4822, .z1), (4949, .z2), (6727, .z2), (8886, .z1), (9013, .z2), (12823, .z2), (17014, .z2), (33397, .z1), (65782, .z2), (65909, .z1), (66163, .z1), (67687, .z2), (69719, .z2), (73783, .z2), (524887, .z2)], [(4838, .z2), (4965, .z1), (12839, .z2), (69735, .z1), (524903, .z2)], [(988, .z2), (1750, .z2), (1877, .z1), (2766, .z1), (2893, .z2), (8862, .z1), (8989, .z2), (9751, .z2), (10767, .z1), (16990, .z1), (33373, .z2), (65758, .z1), (65885, .z2), (66139, .z2), (66647, .z1), (67663, .z2), (73759, .z2), (1049119, .z2)], [(1004, .z2), (1766, .z2), (1893, .z1), (4814, .z1), (4941, .z2), (8878, .z1), (9005, .z2), (9767, .z2), (12815, .z1), (17006, .z1), (33389, .z2), (65774, .z1), (65901, .z2), (66155, .z2), (66663, .z1), (69711, .z2), (73775, .z2), (1049135, .z2)], [(8910, .z2), (9037, .z1), (9799, .z2), (73807, .z1), (1049167, .z2)], [(1012, .z2), (2790, .z2), (2917, .z1), (4822, .z1), (4949, .z2), (8886, .z1), (9013, .z2), (10791, .z2), (12823, .z1), (17014, .z1), (33397, .z2), (65782, .z1), (65909, .z2), (66163, .z2), (67687, .z1), (69719, .z2), (73783, .z2), (1049143, .z2)], [(8918, .z2), (9045, .z1), (10823, .z2), (73815, .z1), (1049175, .z2)], [(8934, .z2), (9061, .z1), (12871, .z2), (73831, .z1), (1049191, .z2)], [(953, .z1), (3239, .z2), (4509, .z1), (4763, .z2), (5271, .z2), (6287, .z1), (16574, .z2), (17463, .z2), (18479, .z1), (20511, .z1), (32957, .z1), (65723, .z2), (131255, .z2), (262319, .z1)], [(985, .z1), (3271, .z2), (8605, .z1), (8859, .z2), (9367, .z2), (10383, .z1), (16606, .z2), (17495, .z2), (18511, .z1), (24607, .z1), (32989, .z1), (65755, .z2), (131287, .z2), (262351, .z1)], [(954, .z1), (3367, .z2), (4510, .z1), (4891, .z2), (5399, .z2), (6415, .z1), (16702, .z2), (33085, .z1), (33847, .z2), (34863, .z1), (36895, .z1), (65851, .z2), (131383, .z2), (262447, .z1)], [(986, .z1), (3399, .z2), (8606, .z1), (8987, .z2), (9495, .z2), (10511, .z1), (16734, .z2), (33117, .z1), (33879, .z2), (34895, .z1), (40991, .z1), (65883, .z2), (131415, .z2), (262479, .z1)], [(956, .z1), (3623, .z2), (4766, .z1), (4893, .z2), (5655, .z2), (6671, .z1), (16958, .z2), (33341, .z1), (66107, .z2), (66615, .z2), (67631, .z1), (69663, .z1), (131639, .z2), (262703, .z1)], [(988, .z1), (3655, .z2), (8862, .z1), (8989, .z2), (9751, .z2), (10767, .z1), (16990, .z2), (33373, .z1), (66139, .z2), (66647, .z2), (67663, .z1), (73759, .z1), (131671, .z2), (262735, .z1)], [(1468, .z2), (1722, .z1), (1849, .z2), (3246, .z1), (3373, .z2), (3627, .z1), (5278, .z2), (5405, .z1), (5659, .z2), (17470, .z1), (33853, .z2), (66619, .z1), (131262, .z2), (131389, .z1), (131643, .z2)], [(1500, .z2), (1754, .z1), (1881, .z2), (3278, .z1), (3405, .z2), (3659, .z1), (9374, .z2), (9501, .z1), (9755, .z2), (17502, .z1), (33885, .z2), (66651, .z1), (131294, .z2), (131421, .z1), (131675, .z2)], [(2492, .z2), (2746, .z1), (2873, .z2), (3254, .z1), (3381, .z2), (3635, .z1), (6302, .z2), (6429, .z1), (6683, .z2), (18494, .z1), (34877, .z2), (67643, .z1), (262334, .z2), (262461, .z1), (262715, .z2)], [(2524, .z2), (2778, .z1), (2905, .z2), (3286, .z1), (3413, .z2), (3667, .z1), (10398, .z2), (10525, .z1), (10779, .z2), (18526, .z1), (34909, .z2), (67675, .z1), (262366, .z2), (262493, .z1), (262747, .z2)], [(1524, .z2), (1778, .z1), (1905, .z2), (2540, .z1), (2794, .z2), (2921, .z1), (3302, .z2), (3429, .z1), (3683, .z2), (4572, .z1), (4826, .z2), (4953, .z1), (5334, .z2), (5461, .z1), (5715, .z2), (6350, .z1), (6477, .z2), (6731, .z1), (8636, .z2), (8890, .z1), (9017, .z2), (9398, .z1), (9525, .z2), (9779, .z1), (10414, .z2), (10541, .z1), (10795, .z2), (17526, .z1), (18542, .z2), (20574, .z2), (24638, .z1), (33909, .z2), (34925, .z1), (36957, .z1), (41021, .z2), (66675, .z1), (67691, .z2), (69723, .z2), (73787, .z1), (131318, .z1), (131445, .z2), (131699, .z1), (262382, .z2), (262509, .z1), (262763, .z2)], [(1001, .z1), (5319, .z2), (8621, .z1), (8875, .z2), (9383, .z2), (12431, .z1), (16622, .z2), (17511, .z2), (20559, .z1), (24623, .z1), (33005, .z1), (65771, .z2), (131303, .z2), (524495, .z1)], [(1002, .z1), (5447, .z2), (8622, .z1), (9003, .z2), (9511, .z2), (12559, .z1), (16750, .z2), (33133, .z1), (33895, .z2), (36943, .z1), (41007, .z1), (65899, .z2), (131431, .z2), (524623, .z1)], [(1004, .z1), (5703, .z2), (8878, .z1), (9005, .z2), (9767, .z2), (12815, .z1), (17006, .z2), (33389, .z1), (66155, .z2), (66663, .z2), (69711, .z1), (73775, .z1), (131687, .z2), (524879, .z1)], [(1516, .z2), (1770, .z1), (1897, .z2), (5326, .z1), (5453, .z2), (5707, .z1), (9390, .z2), (9517, .z1), (9771, .z2), (17518, .z1), (33901, .z2), (66667, .z1), (131310, .z2), (131437, .z1), (131691, .z2)], [(4540, .z2), (4794, .z1), (4921, .z2), (5302, .z1), (5429, .z2), (5683, .z1), (6318, .z2), (6445, .z1), (6699, .z2), (20542, .z1), (36925, .z2), (69691, .z1), (524478, .z2), (524605, .z1), (524859, .z2)], [(1524, .z1), (1778, .z2), (1905, .z1), (2540, .z1), (2794, .z2), (2921, .z1), (3302, .z2), (3429, .z1), (3683, .z2), (4572, .z1), (4826, .z2), (4953, .z1), (5334, .z2), (5461, .z1), (5715, .z2), (6350, .z2), (6477, .z1), (6731, .z2), (8636, .z1), (8890, .z2), (9017, .z1), (9398, .z2), (9525, .z1), (9779, .z2), (12446, .z2), (12573, .z1), (12827, .z2), (17526, .z2), (18542, .z2), (20574, .z2), (24638, .z2), (33909, .z1), (34925, .z1), (36957, .z1), (41021, .z1), (66675, .z2), (67691, .z2), (69723, .z2), (73787, .z2), (131318, .z2), (131445, .z1), (131699, .z2), (524510, .z2), (524637, .z1), (524891, .z2)], [(4588, .z2), (4842, .z1), (4969, .z2), (5350, .z1), (5477, .z2), (5731, .z1), (12462, .z2), (12589, .z1), (12843, .z2), (20590, .z1), (36973, .z2), (69739, .z1), (524526, .z2), (524653, .z1), (524907, .z2)], [(1524, .z2), (1778, .z1), (1905, .z2), (2540, .z2), (2794, .z1), (2921, .z2), (3302, .z1), (3429, .z2), (3683, .z1), (4572, .z1), (4826, .z2), (4953, .z1), (5334, .z2), (5461, .z1), (5715, .z2), (8636, .z1), (8890, .z2), (9017, .z1), (9398, .z2), (9525, .z1), (9779, .z2), (10414, .z2), (10541, .z1), (10795, .z2), (12446, .z1), (12573, .z2), (12827, .z1), (17526, .z1), (18542, .z1), (20574, .z2), (24638, .z2), (33909, .z2), (34925, .z2), (36957, .z1), (41021, .z1), (66675, .z1), (67691, .z1), (69723, .z2), (73787, .z2), (131318, .z1), (131445, .z2), (131699, .z1), (1048766, .z2), (1048893, .z1), (1049147, .z2)], [(8668, .z2), (8922, .z1), (9049, .z2), (9430, .z1), (9557, .z2), (9811, .z1), (10446, .z2), (10573, .z1), (10827, .z2), (24670, .z1), (41053, .z2), (73819, .z1), (1048798, .z2), (1048925, .z1), (1049179, .z2)], [(8684, .z2), (8938, .z1), (9065, .z2), (9446, .z1), (9573, .z2), (9827, .z1), (12494, .z2), (12621, .z1), (12875, .z2), (24686, .z1), (41069, .z2), (73835, .z1), (1048814, .z2), (1048941, .z1), (1049195, .z2)], [(1009, .z1), (6343, .z2), (8629, .z1), (8883, .z2), (10407, .z2), (12439, .z1), (16630, .z2), (18535, .z2), (20567, .z1), (24631, .z1), (33013, .z1), (65779, .z2), (262375, .z2), (524503, .z1)], [(1010, .z1), (6471, .z2), (8630, .z1), (9011, .z2), (10535, .z2), (12567, .z1), (16758, .z2), (33141, .z1), (34919, .z2), (36951, .z1), (41015, .z1), (65907, .z2), (262503, .z2), (524631, .z1)], [(1012, .z1), (6727, .z2), (8886, .z1), (9013, .z2), (10791, .z2), (12823, .z1), (17014, .z2), (33397, .z1), (66163, .z2), (67687, .z2), (69719, .z1), (73783, .z1), (262759, .z2), (524887, .z1)], [(1524, .z1), (1778, .z2), (1905, .z1), (2540, .z1), (2794, .z2), (2921, .z1), (3302, .z1), (3429, .z2), (3683, .z1), (4572, .z2), (4826, .z1), (4953, .z2), (5334, .z2), (5461, .z1), (5715, .z2), (6350, .z2), (6477, .z1), (6731, .z2), (8636, .z2), (8890, .z1), (9017, .z2), (10414, .z2), (10541, .z1), (10795, .z2), (12446, .z1), (12573, .z2), (12827, .z1), (17526, .z2), (18542, .z2), (20574, .z1), (24638, .z1), (33909, .z1), (34925, .z1), (36957, .z2), (41021, .z2), (66675, .z2), (67691, .z2), (69723, .z1), (73787, .z1), (262382, .z2), (262509, .z1), (262763, .z2), (524510, .z1), (524637, .z2), (524891, .z1)], [(2548, .z2), (2802, .z1), (2929, .z2), (6358, .z1), (6485, .z2), (6739, .z1), (10422, .z2), (10549, .z1), (10803, .z2), (18550, .z1), (34933, .z2), (67699, .z1), (262390, .z2), (262517, .z1), (262771, .z2)], [(4596, .z2), (4850, .z1), (4977, .z2), (6374, .z1), (6501, .z2), (6755, .z1), (12470, .z2), (12597, .z1), (12851, .z2), (20598, .z1), (36981, .z2), (69747, .z1), (524534, .z2), (524661, .z1), (524915, .z2)], [(8692, .z2), (8946, .z1), (9073, .z2), (10470, .z1), (10597, .z2), (10851, .z1), (12502, .z2), (12629, .z1), (12883, .z2), (24694, .z1), (41077, .z2), (73843, .z1), (1048822, .z2), (1048949, .z1), (1049203, .z2)], [(1459, .z2), (2475, .z1), (4507, .z2), (16699, .z1), (32955, .z2)], [(1491, .z2), (2507, .z1), (8603, .z2), (16731, .z1), (32987, .z2)], [(953, .z1), (1461, .z1), (1715, .z1), (2477, .z2), (2731, .z2), (3239, .z2), (4509, .z2), (5271, .z2), (6287, .z1), (16574, .z2), (16701, .z2), (16955, .z2), (17463, .z2), (18479, .z1), (20511, .z1), (32957, .z2), (131255, .z2), (262319, .z1)], [(985, .z1), (1493, .z1), (1747, .z1), (2509, .z2), (2763, .z2), (3271, .z2), (8605, .z2), (9367, .z2), (10383, .z1), (16606, .z2), (16733, .z2), (16987, .z2), (17495, .z2), (18511, .z1), (24607, .z1), (32989, .z2), (131287, .z2), (262351, .z1)], [(1465, .z2), (3243, .z1), (5275, .z2), (17467, .z1), (131259, .z2)], [(1497, .z2), (3275, .z1), (9371, .z2), (17499, .z1), (131291, .z2)], [(2489, .z2), (3251, .z1), (6299, .z2), (18491, .z1), (262331, .z2)], [(2521, .z2), (3283, .z1), (10395, .z2), (18523, .z1), (262363, .z2)], [(1521, .z2), (2537, .z1), (3299, .z2), (4569, .z1), (5331, .z2), (6347, .z1), (8633, .z2), (9395, .z1), (10411, .z2), (16634, .z2), (16761, .z2), (17523, .z1), (18539, .z2), (20571, .z2), (24635, .z1), (33017, .z2), (131315, .z1), (262379, .z2)], [(1507, .z2), (4555, .z1), (8619, .z2), (16747, .z1), (33003, .z2)], [(1001, .z1), (1509, .z1), (1763, .z1), (4557, .z2), (4811, .z2), (5319, .z2), (8621, .z2), (9383, .z2), (12431, .z1), (16622, .z2), (16749, .z2), (17003, .z2), (17511, .z2), (20559, .z1), (24623, .z1), (33005, .z2), (131303, .z2), (524495, .z1)], [(1513, .z2), (5323, .z1), (9387, .z2), (17515, .z1), (131307, .z2)], [(4537, .z2), (5299, .z1), (6315, .z2), (20539, .z1), (524475, .z2)], [(1521, .z1), (2537, .z1), (3299, .z2), (4569, .z1), (5331, .z2), (6347, .z2), (8633, .z1), (9395, .z2), (12443, .z2), (16634, .z1), (16761, .z1), (17523, .z2), (18539, .z2), (20571, .z2), (24635, .z2), (33017, .z1), (131315, .z2), (524507, .z2)], [(4585, .z2), (5347, .z1), (12459, .z2), (20587, .z1), (524523, .z2)], [(1521, .z2), (2537, .z2), (3299, .z1), (4569, .z1), (5331, .z2), (8633, .z1), (9395, .z2), (10411, .z2), (12443, .z1), (16634, .z2), (16761, .z2), (17523, .z1), (18539, .z1), (20571, .z2), (24635, .z2), (33017, .z2), (131315, .z1), (1048763, .z2)], [(8665, .z2), (9427, .z1), (10443, .z2), (24667, .z1), (1048795, .z2)], [(8681, .z2), (9443, .z1), (12491, .z2), (24683, .z1), (1048811, .z2)], [(954, .z1), (1462, .z1), (1843, .z1), (2478, .z2), (2859, .z2), (3367, .z2), (4510, .z2), (5399, .z2), (6415, .z1), (16702, .z1), (32958, .z1), (33085, .z1), (33339, .z2), (33847, .z2), (34863, .z1), (36895, .z1), (131383, .z2), (262447, .z1)], [(986, .z1), (1494, .z1), (1875, .z1), (2510, .z2), (2891, .z2), (3399, .z2), (8606, .z2), (9495, .z2), (10511, .z1), (16734, .z1), (32990, .z1), (33117, .z1), (33371, .z2), (33879, .z2), (34895, .z1), (40991, .z1), (131415, .z2), (262479, .z1)], [(1466, .z2), (3371, .z1), (5403, .z2), (33851, .z1), (131387, .z2)], [(1498, .z2), (3403, .z1), (9499, .z2), (33883, .z1), (131419, .z2)], [(2490, .z2), (3379, .z1), (6427, .z2), (34875, .z1), (262459, .z2)], [(2522, .z2), (3411, .z1), (10523, .z2), (34907, .z1), (262491, .z2)], [(1522, .z2), (2538, .z1), (3427, .z2), (4570, .z1), (5459, .z2), (6475, .z1), (8634, .z2), (9523, .z1), (10539, .z2), (16762, .z1), (33018, .z1), (33145, .z1), (33907, .z1), (34923, .z2), (36955, .z2), (41019, .z1), (131443, .z1), (262507, .z2)], [(1002, .z1), (1510, .z1), (1891, .z1), (4558, .z2), (4939, .z2), (5447, .z2), (8622, .z2), (9511, .z2), (12559, .z1), (16750, .z1), (33006, .z1), (33133, .z1), (33387, .z2), (33895, .z2), (36943, .z1), (41007, .z1), (131431, .z2), (524623, .z1)], [(1514, .z2), (5451, .z1), (9515, .z2), (33899, .z1), (131435, .z2)], [(4538, .z2), (5427, .z1), (6443, .z2), (36923, .z1), (524603, .z2)], [(1522, .z1), (2538, .z1), (3427, .z2), (4570, .z1), (5459, .z2), (6475, .z2), (8634, .z1), (9523, .z2), (12571, .z2), (16762, .z2), (33018, .z2), (33145, .z2), (33907, .z2), (34923, .z2), (36955, .z2), (41019, .z2), (131443, .z2), (524635, .z2)], [(4586, .z2), (5475, .z1), (12587, .z2), (36971, .z1), (524651, .z2)], [(1522, .z2), (2538, .z2), (3427, .z1), (4570, .z1), (5459, .z2), (8634, .z1), (9523, .z2), (10539, .z2), (12571, .z1), (16762, .z1), (33018, .z1), (33145, .z1), (33907, .z1), (34923, .z1), (36955, .z2), (41019, .z2), (131443, .z1), (1048891, .z2)], [(8666, .z2), (9555, .z1), (10571, .z2), (41051, .z1), (1048923, .z2)], [(8682, .z2), (9571, .z1), (12619, .z2), (41067, .z1), (1048939, .z2)], [(1468, .z2), (1722, .z1), (1849, .z2), (3246, .z1), (3373, .z2), (3627, .z1), (5278, .z2), (5405, .z1), (5659, .z2), (17470, .z1), (33853, .z2), (66619, .z1), (131262, .z1), (131389, .z2), (131643, .z1), (132151, .z1), (133167, .z2), (135199, .z1)], [(1500, .z2), (1754, .z1), (1881, .z2), (3278, .z1), (3405, .z2), (3659, .z1), (9374, .z2), (9501, .z1), (9755, .z2), (17502, .z1), (33885, .z2), (66651, .z1), (131294, .z1), (131421, .z2), (131675, .z1), (132183, .z1), (133199, .z2), (139295, .z1)], [(1516, .z2), (1770, .z1), (1897, .z2), (5326, .z1), (5453, .z2), (5707, .z1), (9390, .z2), (9517, .z1), (9771, .z2), (17518, .z1), (33901, .z2), (66667, .z1), (131310, .z1), (131437, .z2), (131691, .z1), (132199, .z1), (135247, .z2), (139311, .z1)], [(3230, .z2), (3357, .z1), (3611, .z2), (133151, .z1), (263199, .z2)], [(1468, .z2), (3627, .z1), (5278, .z2), (5405, .z1), (5659, .z1), (7183, .z2), (17470, .z1), (33853, .z2), (66619, .z2), (131643, .z2), (132151, .z2), (133167, .z2), (135199, .z2), (263215, .z2)], [(1500, .z2), (3659, .z1), (9374, .z2), (9501, .z1), (9755, .z1), (11279, .z2), (17502, .z1), (33885, .z2), (66651, .z2), (131675, .z2), (132183, .z2), (133199, .z2), (139295, .z2), (263247, .z2)], [(2492, .z1), (2746, .z1), (2873, .z2), (3254, .z1), (3381, .z2), (3635, .z2), (6302, .z1), (6429, .z2), (7191, .z2), (18494, .z2), (34877, .z1), (133175, .z1), (262334, .z1), (262461, .z2), (263223, .z2)], [(2524, .z1), (2778, .z1), (2905, .z2), (3286, .z1), (3413, .z2), (3667, .z2), (10398, .z1), (10525, .z2), (11287, .z2), (18526, .z2), (34909, .z1), (133207, .z1), (262366, .z1), (262493, .z2), (263255, .z2)], [(1016, .z2), (1778, .z2), (1905, .z1), (2540, .z2), (2794, .z2), (2921, .z1), (3302, .z2), (3429, .z1), (3683, .z1), (4572, .z2), (4826, .z2), (4953, .z1), (5334, .z2), (5461, .z1), (5715, .z1), (6350, .z2), (6477, .z1), (7239, .z1), (8636, .z1), (8890, .z1), (9017, .z2), (9398, .z1), (9525, .z2), (9779, .z2), (10414, .z1), (10541, .z2), (11303, .z2), (17018, .z1), (18542, .z1), (20574, .z1), (24638, .z2), (33401, .z2), (34925, .z2), (36957, .z2), (41021, .z1), (65786, .z1), (65913, .z2), (66675, .z1), (131699, .z1), (133223, .z2), (135255, .z2), (139319, .z1), (262382, .z1), (262509, .z2), (263271, .z2)]]
def V3_2 : List MVec := [[(1468, .z1), (3246, .z2), (3373, .z1), (3627, .z1), (5659, .z1), (7183, .z1), (17470, .z2), (33853, .z1), (66619, .z1), (131643, .z1), (132151, .z1), (133167, .z2), (135199, .z2), (525343, .z2)], [(5294, .z2), (5421, .z1), (5675, .z2), (135215, .z1), (525359, .z2)], [(1516, .z2), (5707, .z1), (9390, .z2), (9517, .z1), (9771, .z1), (13327, .z2), (17518, .z1), (33901, .z2), (66667, .z2), (131691, .z2), (132199, .z2), (135247, .z2), (139311, .z2), (525391, .z2)], [(4540, .z1), (4794, .z1), (4921, .z2), (5302, .z1), (5429, .z2), (5683, .z2), (6318, .z1), (6445, .z2), (7207, .z2), (20542, .z2), (36925, .z1), (135223, .z1), (524478, .z1), (524605, .z2), (525367, .z2)], [(1016, .z1), (1778, .z1), (1905, .z2), (2540, .z2), (2794, .z2), (2921, .z1), (3302, .z2), (3429, .z1), (3683, .z1), (4572, .z2), (4826, .z2), (4953, .z1), (5334, .z2), (5461, .z1), (5715, .z1), (6350, .z1), (6477, .z2), (7239, .z2), (8636, .z2), (8890, .z2), (9017, .z1), (9398, .z2), (9525, .z1), (9779, .z1), (12446, .z1), (12573, .z2), (13335, .z2), (17018, .z2), (18542, .z1), (20574, .z1), (24638, .z1), (33401, .z1), (34925, .z2), (36957, .z2), (41021, .z2), (65786, .z2), (65913, .z1), (66675, .z2), (131699, .z2), (133223, .z2), (135255, .z2), (139319, .z2), (524510, .z1), (524637, .z2), (525399, .z2)], [(4588, .z1), (4842, .z1), (4969, .z2), (5350, .z1), (5477, .z2), (5731, .z2), (12462, .z1), (12589, .z2), (13351, .z2), (20590, .z2), (36973, .z1), (135271, .z1), (524526, .z1), (524653, .z2), (525415, .z2)], [(1500, .z1), (3278, .z2), (3405, .z1), (3659, .z1), (9755, .z1), (11279, .z1), (17502, .z2), (33885, .z1), (66651, .z1), (131675, .z1), (132183, .z1), (133199, .z2), (139295, .z2), (1049631, .z2)], [(1516, .z1), (5326, .z2), (5453, .z1), (5707, .z1), (9771, .z1), (13327, .z1), (17518, .z2), (33901, .z1), (66667, .z1), (131691, .z1), (132199, .z1), (135247, .z2), (139311, .z2), (1049647, .z2)], [(9422, .z2), (9549, .z1), (9803, .z2), (139343, .z1), (1049679, .z2)], [(1016, .z2), (1778, .z2), (1905, .z1), (2540, .z1), (2794, .z1), (2921, .z2), (3302, .z1), (3429, .z2), (3683, .z2), (4572, .z2), (4826, .z2), (4953, .z1), (5334, .z2), (5461, .z1), (5715, .z1), (8636, .z2), (8890, .z2), (9017, .z1), (9398, .z2), (9525, .z1), (9779, .z1), (10414, .z1), (10541, .z2), (11303, .z2), (12446, .z2), (12573, .z1), (13335, .z1), (17018, .z1), (18542, .z2), (20574, .z1), (24638, .z1), (33401, .z2), (34925, .z1), (36957, .z2), (41021, .z2), (65786, .z1), (65913, .z2), (66675, .z1), (131699, .z1), (133223, .z1), (135255, .z2), (139319, .z2), (1048766, .z1), (1048893, .z2), (1049655, .z2)], [(8668, .z1), (8922, .z1), (9049, .z2), (9430, .z1), (9557, .z2), (9811, .z2), (10446, .z1), (10573, .z2), (11335, .z2), (24670, .z2), (41053, .z1), (139351, .z1), (1048798, .z1), (1048925, .z2), (1049687, .z2)], [(8684, .z1), (8938, .z1), (9065, .z2), (9446, .z1), (9573, .z2), (9827, .z2), (12494, .z1), (12621, .z2), (13383, .z2), (24686, .z2), (41069, .z1), (139367, .z1), (1048814, .z1), (1048941, .z2), (1049703, .z2)], [(3258, .z2), (3385, .z1), (7195, .z2), (133179, .z1), (263227, .z2)], [(3290, .z2), (3417, .z1), (11291, .z2), (133211, .z1), (263259, .z2)], [(1528, .z2), (3306, .z1), (3433, .z2), (5338, .z1), (5465, .z2), (7243, .z1), (9402, .z2), (9529, .z1), (11307, .z2), (17530, .z1), (33913, .z2), (131322, .z1), (131449, .z2), (132211, .z2), (133227, .z2), (135259, .z2), (139323, .z1), (263275, .z2)], [(5306, .z2), (5433, .z1), (7211, .z2), (135227, .z1), (525371, .z2)], [(1528, .z1), (3306, .z1), (3433, .z2), (5338, .z1), (5465, .z2), (7243, .z2), (9402, .z1), (9529, .z2), (13339, .z2), (17530, .z2), (33913, .z1), (131322, .z2), (131449, .z1), (132211, .z1), (133227, .z2), (135259, .z2), (139323, .z2), (525403, .z2)], [(5354, .z2), (5481, .z1), (13355, .z2), (135275, .z1), (525419, .z2)], [(1528, .z2), (3306, .z2), (3433, .z1), (5338, .z1), (5465, .z2), (9402, .z1), (9529, .z2), (11307, .z2), (13339, .z1), (17530, .z1), (33913, .z2), (131322, .z1), (131449, .z2), (132211, .z2), (133227, .z1), (135259, .z2), (139323, .z2), (1049659, .z2)], [(9434, .z2), (9561, .z1), (11339, .z2), (139355, .z1), (1049691, .z2)], [(9450, .z2), (9577, .z1), (13387, .z2), (139371, .z1), (1049707, .z2)], [(1521, .z1), (6347, .z2), (8633, .z1), (9395, .z2), (10411, .z2), (12443, .z1), (16634, .z2), (18539, .z2), (20571, .z1), (24635, .z1), (33017, .z1), (131315, .z2), (262379, .z2), (524507, .z1)], [(1522, .z1), (6475, .z2), (8634, .z1), (9523, .z2), (10539, .z2), (12571, .z1), (16762, .z2), (33145, .z1), (34923, .z2), (36955, .z1), (41019, .z1), (131443, .z2), (262507, .z2), (524635, .z1)], [(1016, .z1), (1778, .z1), (1905, .z2), (2540, .z2), (2794, .z1), (2921, .z2), (3302, .z2), (3429, .z1), (3683, .z2), (4572, .z1), (4826, .z2), (4953, .z1), (5334, .z1), (5461, .z2), (5715, .z1), (6350, .z1), (6477, .z2), (7239, .z2), (8636, .z1), (9398, .z1), (9525, .z2), (10414, .z1), (10541, .z2), (11303, .z2), (12446, .z2), (12573, .z1), (13335, .z1), (17018, .z2), (18542, .z1), (20574, .z2), (24638, .z2), (33401, .z1), (34925, .z2), (36957, .z1), (41021, .z1), (131699, .z2), (133223, .z2), (135255, .z1), (139319, .z1), (262382, .z1), (262509, .z2), (263271, .z2), (524510, .z2), (524637, .z1), (525399, .z1)], [(1528, .z1), (7243, .z2), (9402, .z1), (9529, .z2), (11307, .z2), (13339, .z1), (17530, .z2), (33913, .z1), (132211, .z2), (133227, .z2), (135259, .z1), (139323, .z1), (263275, .z2), (525403, .z1)], [(2552, .z2), (3314, .z1), (3441, .z2), (6362, .z1), (6489, .z2), (7251, .z1), (10426, .z2), (10553, .z1), (11315, .z2), (18554, .z1), (34937, .z2), (133235, .z1), (262394, .z2), (262521, .z1), (263283, .z2)], [(4600, .z2), (5362, .z1), (5489, .z2), (6378, .z1), (6505, .z2), (7267, .z1), (12474, .z2), (12601, .z1), (13363, .z2), (20602, .z1), (36985, .z2), (135283, .z1), (524538, .z2), (524665, .z1), (525427, .z2)], [(8696, .z2), (9458, .z1), (9585, .z2), (10474, .z1), (10601, .z2), (11363, .z1), (12506, .z2), (12633, .z1), (13395, .z2), (24698, .z1), (41081, .z2), (139379, .z1), (1048826, .z2), (1048953, .z1), (1049715, .z2)], [(2531, .z2), (4563, .z1), (8627, .z2), (16755, .z1), (33011, .z2)], [(1009, .z1), (2533, .z1), (2787, .z1), (4565, .z2), (4819, .z2), (6343, .z2), (8629, .z2), (10407, .z2), (12439, .z1), (16630, .z2), (16757, .z2), (17011, .z2), (18535, .z2), (20567, .z1), (24631, .z1), (33013, .z2), (262375, .z2), (524503, .z1)], [(1521, .z1), (2537, .z1), (3299, .z1), (4569, .z2), (5331, .z2), (6347, .z2), (8633, .z2), (10411, .z2), (12443, .z1), (16634, .z2), (16761, .z2), (17523, .z2), (18539, .z2), (20571, .z1), (24635, .z1), (33017, .z2), (262379, .z2), (524507, .z1)], [(2545, .z2), (6355, .z1), (10419, .z2), (18547, .z1), (262387, .z2)], [(4593, .z2), (6371, .z1), (12467, .z2), (20595, .z1), (524531, .z2)], [(8689, .z2), (10467, .z1), (12499, .z2), (24691, .z1), (1048819, .z2)], [(1010, .z1), (2534, .z1), (2915, .z1), (4566, .z2), (4947, .z2), (6471, .z2), (8630, .z2), (10535, .z2), (12567, .z1), (16758, .z1), (33014, .z1), (33141, .z1), (33395, .z2), (34919, .z2), (36951, .z1), (41015, .z1), (262503, .z2), (524631, .z1)], [(1522, .z1), (2538, .z1), (3427, .z1), (4570, .z2), (5459, .z2), (6475, .z2), (8634, .z2), (10539, .z2), (12571, .z1), (16762, .z1), (33018, .z1), (33145, .z1), (33907, .z2), (34923, .z2), (36955, .z1), (41019, .z1), (262507, .z2), (524635, .z1)], [(2546, .z2), (6483, .z1), (10547, .z2), (34931, .z1), (262515, .z2)], [(4594, .z2), (6499, .z1), (12595, .z2), (36979, .z1), (524659, .z2)], [(8690, .z2), (10595, .z1), (12627, .z2), (41075, .z1), (1048947, .z2)], [(2492, .z1), (3635, .z2), (6302, .z1), (6429, .z2), (6683, .z2), (7191, .z1), (18494, .z2), (34877, .z1), (67643, .z1), (133175, .z2), (262715, .z1), (263223, .z2), (264239, .z2), (266271, .z1)], [(2524, .z1), (3667, .z2), (10398, .z1), (10525, .z2), (10779, .z2), (11287, .z1), (18526, .z2), (34909, .z1), (67675, .z1), (133207, .z2), (262747, .z1), (263255, .z2), (264271, .z2), (270367, .z1)], [(1016, .z1), (1524, .z2), (1778, .z2), (1905, .z1), (2794, .z2), (2921, .z1), (3302, .z1), (3429, .z2), (3683, .z2), (4572, .z1), (4826, .z1), (4953, .z2), (5334, .z2), (5461, .z1), (6350, .z2), (6477, .z1), (6731, .z1), (7239, .z2), (8636, .z2), (8890, .z2), (9017, .z1), (9398, .z1), (9525, .z2), (10414, .z1), (10541, .z2), (10795, .z2), (11303, .z1), (17018, .z2), (17526, .z1), (20574, .z2), (24638, .z1), (33401, .z1), (33909, .z2), (36957, .z1), (41021, .z2), (65786, .z2), (65913, .z1), (67691, .z1), (131318, .z1), (131445, .z2), (133223, .z2), (262763, .z1), (263271, .z2), (266319, .z2), (270383, .z1)], [(2548, .z2), (2802, .z1), (2929, .z2), (6358, .z1), (6485, .z2), (6739, .z1), (10422, .z2), (10549, .z1), (10803, .z2), (18550, .z1), (34933, .z2), (67699, .z1), (262390, .z1), (262517, .z2), (262771, .z1), (264295, .z1), (266327, .z2), (270391, .z1)], [(2492, .z1), (3254, .z2), (3381, .z1), (3635, .z1), (6683, .z1), (7191, .z1), (18494, .z2), (34877, .z1), (67643, .z1), (262715, .z1), (263223, .z1), (264239, .z2), (266271, .z2), (526367, .z2)], [(4540, .z2), (4794, .z2), (4921, .z1), (5302, .z1), (5429, .z2), (6318, .z1), (6445, .z2), (6699, .z2), (7207, .z1), (20542, .z1), (36925, .z2), (266287, .z1), (524478, .z2), (524605, .z1), (526383, .z2)], [(1016, .z2), (1524, .z2), (1778, .z2), (1905, .z1), (2794, .z1), (2921, .z2), (3302, .z1), (3429, .z2), (3683, .z2), (4572, .z1), (4826, .z1), (4953, .z2), (5334, .z1), (5461, .z2), (6350, .z2), (6477, .z1), (6731, .z1), (7239, .z1), (8636, .z1), (8890, .z1), (9017, .z2), (10414, .z2), (10541, .z1), (10795, .z1), (12446, .z2), (12573, .z1), (14351, .z2), (17018, .z1), (17526, .z1), (20574, .z2), (24638, .z2), (33401, .z2), (33909, .z2), (36957, .z1), (41021, .z1), (65786, .z1), (65913, .z2), (67691, .z2), (262763, .z2), (263271, .z2), (266319, .z2), (270383, .z2), (524510, .z2), (524637, .z1), (526415, .z2)], [(6326, .z2), (6453, .z1), (6707, .z2), (266295, .z1), (526391, .z2)], [(2548, .z2), (6739, .z1), (10422, .z2), (10549, .z1), (10803, .z1), (14359, .z2), (18550, .z1), (34933, .z2), (67699, .z2), (262771, .z2), (264295, .z2), (266327, .z2), (270391, .z2), (526423, .z2)], [(4596, .z1), (4850, .z1), (4977, .z2), (6374, .z1), (6501, .z2), (6755, .z2), (12470, .z1), (12597, .z2), (14375, .z2), (20598, .z2), (36981, .z1), (266343, .z1), (524534, .z1), (524661, .z2), (526439, .z2)], [(2524, .z1), (3286, .z2), (3413, .z1), (3667, .z1), (10779, .z1), (11287, .z1), (18526, .z2), (34909, .z1), (67675, .z1), (262747, .z1), (263255, .z1), (264271, .z2), (270367, .z2), (1050655, .z2)], [(1016, .z1), (1524, .z1), (1778, .z1), (1905, .z2), (2794, .z2), (2921, .z1), (3302, .z2), (3429, .z1), (3683, .z1), (4572, .z1), (4826, .z1), (4953, .z2), (6350, .z2), (6477, .z1), (6731, .z1), (8636, .z1), (8890, .z1), (9017, .z2), (9398, .z1), (9525, .z2), (10414, .z2), (10541, .z1), (10795, .z1), (11303, .z1), (12446, .z1), (12573, .z2), (14351, .z1), (17018, .z2), (17526, .z2), (20574, .z2), (24638, .z2), (33401, .z1), (33909, .z1), (36957, .z1), (41021, .z1), (65786, .z2), (65913, .z1), (67691, .z1), (262763, .z1), (263271, .z1), (266319, .z2), (270383, .z2), (1048766, .z2), (1048893, .z1), (1050671, .z2)], [(8668, .z2), (8922, .z2), (9049, .z1), (9430, .z1), (9557, .z2), (10446, .z1), (10573, .z2), (10827, .z2), (11335, .z1), (24670, .z1), (41053, .z2), (270415, .z1), (1048798, .z2), (1048925, .z1), (1050703, .z2)], [(2548, .z1), (6358, .z2), (6485, .z1), (6739, .z1), (10803, .z1), (14359, .z1), (18550, .z2), (34933, .z1), (67699, .z1), (262771, .z1), (264295, .z1), (266327, .z2), (270391, .z2), (1050679, .z2)], [(10454, .z2), (10581, .z1), (10835, .z2), (270423, .z1), (1050711, .z2)], [(8692, .z1), (8946, .z1), (9073, .z2), (10470, .z1), (10597, .z2), (10851, .z2), (12502, .z1), (12629, .z2), (14407, .z2), (24694, .z2), (41077, .z1), (270439, .z1), (1048822, .z1), (1048949, .z2), (1050727, .z2)], [(2552, .z2), (3314, .z1), (3441, .z2), (6362, .z1), (6489, .z2), (7251, .z1), (10426, .z2), (10553, .z1), (11315, .z2), (18554, .z1), (34937, .z2), (133235, .z1), (262394, .z1), (262521, .z2), (263283, .z1), (264299, .z1), (266331, .z2), (270395, .z1)], [(6330, .z2), (6457, .z1), (7219, .z2), (266299, .z1), (526395, .z2)], [(2552, .z2), (7251, .z1), (10426, .z2), (10553, .z1), (11315, .z1), (14363, .z2), (18554, .z1), (34937, .z2), (133235, .z2), (263283, .z2), (264299, .z2), (266331, .z2), (270395, .z2), (526427, .z2)], [(4600, .z1), (5362, .z1), (5489, .z2), (6378, .z1), (6505, .z2), (7267, .z2), (12474, .z1), (12601, .z2), (14379, .z2), (20602, .z2), (36985, .z1), (266347, .z1), (524538, .z1), (524665, .z2), (526443, .z2)], [(2552, .z1), (6362, .z2), (6489, .z1), (7251, .z1), (11315, .z1), (14363, .z1), (18554, .z2), (34937, .z1), (133235, .z1), (263283, .z1), (264299, .z1), (266331, .z2), (270395, .z2), (1050683, .z2)], [(10458, .z2), (10585, .z1), (11347, .z2), (270427, .z1), (1050715, .z2)], [(8696, .z1), (9458, .z1), (9585, .z2), (10474, .z1), (10601, .z2), (11363, .z2), (12506, .z1), (12633, .z2), (14411, .z2), (24698, .z2), (41081, .z1), (270443, .z1), (1048826, .z1), (1048953, .z2), (1050731, .z2)], [(6386, .z2), (6513, .z1), (14387, .z2), (266355, .z1), (526451, .z2)], [(10482, .z2), (10609, .z1), (14419, .z2), (270451, .z1), (1050739, .z2)], [(4540, .z1), (5683, .z2), (6318, .z1), (6445, .z2), (6699, .z2), (7207, .z1), (20542, .z2), (36925, .z1), (69691, .z1), (135223, .z2), (524859, .z1), (525367, .z2), (526383, .z2), (528415, .z1)], [(1016, .z2), (1524, .z1), (1778, .z1), (1905, .z2), (2540, .z1), (2794, .z1), (2921, .z2), (3302, .z2), (3429, .z1), (4826, .z2), (4953, .z1), (5334, .z1), (5461, .z2), (5715, .z2), (6350, .z1), (6477, .z2), (6731, .z2), (7239, .z1), (8636, .z1), (8890, .z1), (9017, .z2), (9398, .z2), (9525, .z1), (12446, .z1), (12573, .z2), (12827, .z2), (13335, .z1), (17018, .z1), (17526, .z2), (18542, .z2), (24638, .z2), (33401, .z2), (33909, .z1), (34925, .z1), (41021, .z1), (65786, .z1), (65913, .z2), (69723, .z1), (131318, .z2), (131445, .z1), (135255, .z2), (524891, .z1), (525399, .z2), (526415, .z2), (532511, .z1)], [(4588, .z1), (5731, .z2), (12462, .z1), (12589, .z2), (12843, .z2), (13351, .z1), (20590, .z2), (36973, .z1), (69739, .z1), (135271, .z2), (524907, .z1), (525415, .z2), (528463, .z2), (532527, .z1)], [(4596, .z1), (6755, .z2), (12470, .z1), (12597, .z2), (12851, .z2), (14375, .z1), (20598, .z2), (36981, .z1), (69747, .z1), (266343, .z2), (524915, .z1), (526439, .z2), (528471, .z2), (532535, .z1)], [(1016, .z2), (1524, .z2), (1778, .z2), (1905, .z1), (2540, .z1), (2794, .z1), (2921, .z2), (4826, .z2), (4953, .z1), (5334, .z2), (5461, .z1), (5715, .z1), (6350, .z1), (6477, .z2), (6731, .z2), (8636, .z2), (8890, .z2), (9017, .z1), (9398, .z2), (9525, .z1), (10414, .z1), (10541, .z2), (12446, .z2), (12573, .z1), (12827, .z1), (13335, .z1), (14351, .z2), (17018, .z1), (17526, .z1), (18542, .z2), (24638, .z1), (33401, .z2), (33909, .z2), (34925, .z1), (41021, .z2), (65786, .z1), (65913, .z2), (69723, .z1), (524891, .z1), (525399, .z1), (526415, .z2), (532511, .z2), (1048766, .z1), (1048893, .z2), (1052703, .z2)], [(4588, .z1), (5350, .z2), (5477, .z1), (5731, .z1), (12843, .z1), (13351, .z1), (20590, .z2), (36973, .z1), (69739, .z1), (524907, .z1), (525415, .z1), (528463, .z2), (532527, .z2), (1052719, .z2)], [(8684, .z2), (8938, .z2), (9065, .z1), (9446, .z1), (9573, .z2), (12494, .z1), (12621, .z2), (12875, .z2), (13383, .z1), (24686, .z1), (41069, .z2), (532559, .z1), (1048814, .z2), (1048941, .z1), (1052751, .z2)], [(4596, .z1), (6374, .z2), (6501, .z1), (6755, .z1), (12851, .z1), (14375, .z1), (20598, .z2), (36981, .z1), (69747, .z1), (524915, .z1), (526439, .z1), (528471, .z2), (532535, .z2), (1052727, .z2)], [(8692, .z2), (8946, .z2), (9073, .z1), (10470, .z1), (10597, .z2), (12502, .z1), (12629, .z2), (12883, .z2), (14407, .z1), (24694, .z1), (41077, .z2), (532567, .z1), (1048822, .z2), (1048949, .z1), (1052759, .z2)], [(12518, .z2), (12645, .z1), (12899, .z2), (532583, .z1), (1052775, .z2)], [(4600, .z1), (7267, .z2), (12474, .z1), (12601, .z2), (13363, .z2), (14379, .z1), (20602, .z2), (36985, .z1), (135283, .z1), (266347, .z2), (525427, .z1), (526443, .z2), (528475, .z2), (532539, .z1)], [(4600, .z1), (6378, .z2), (6505, .z1), (7267, .z1), (13363, .z1), (14379, .z1), (20602, .z2), (36985, .z1), (135283, .z1), (525427, .z1), (526443, .z1), (528475, .z2), (532539, .z2), (1052731, .z2)], [(8696, .z2), (9458, .z2), (9585, .z1), (10474, .z1), (10601, .z2), (12506, .z1), (12633, .z2), (13395, .z2), (14411, .z1), (24698, .z1), (41081, .z2), (532571, .z1), (1048826, .z2), (1048953, .z1), (1052763, .z2)], [(12522, .z2), (12649, .z1), (13411, .z2), (532587, .z1), (1052779, .z2)], [(12530, .z2), (12657, .z1), (14435, .z2), (532595, .z1), (1052787, .z2)], [(1016, .z1), (1524, .z2), (1778, .z2), (1905, .z1), (2540, .z2), (2794, .z2), (2921, .z1), (3302, .z1), (3429, .z2), (4572, .z1), (4826, .z1), (4953, .z2), (5334, .z2), (5461, .z1), (8890, .z2), (9017, .z1), (9398, .z1), (9525, .z2), (9779, .z2), (10414, .z1), (10541, .z2), (10795, .z2), (11303, .z1), (12446, .z2), (12573, .z1), (12827, .z1), (13335, .z2), (17018, .z2), (17526, .z1), (18542, .z1), (20574, .z2), (33401, .z1), (33909, .z2), (34925, .z2), (36957, .z1), (65786, .z2), (65913, .z1), (73787, .z1), (131318, .z1), (131445, .z2), (139319, .z2), (1049147, .z1), (1049655, .z2), (1050671, .z2), (1052703, .z1)]]
def V3_3 : List MVec := [[(8668, .z1), (9811, .z2), (10446, .z1), (10573, .z2), (10827, .z2), (11335, .z1), (24670, .z2), (41053, .z1), (73819, .z1), (139351, .z2), (1049179, .z1), (1049687, .z2), (1050703, .z2), (1056799, .z1)], [(8684, .z1), (9827, .z2), (12494, .z1), (12621, .z2), (12875, .z2), (13383, .z1), (24686, .z2), (41069, .z1), (73835, .z1), (139367, .z2), (1049195, .z1), (1049703, .z2), (1052751, .z2), (1056815, .z1)], [(8692, .z1), (10851, .z2), (12502, .z1), (12629, .z2), (12883, .z2), (14407, .z1), (24694, .z2), (41077, .z1), (73843, .z1), (270439, .z2), (1049203, .z1), (1050727, .z2), (1052759, .z2), (1056823, .z1)], [(8696, .z1), (11363, .z2), (12506, .z1), (12633, .z2), (13395, .z2), (14411, .z1), (24698, .z2), (41081, .z1), (139379, .z1), (270443, .z2), (1049715, .z1), (1050731, .z2), (1052763, .z2), (1056827, .z1)], [(1717, .z2), (2733, .z1), (4765, .z2), (16957, .z1), (65725, .z2)], [(1749, .z2), (2765, .z1), (8861, .z2), (16989, .z1), (65757, .z2)], [(1721, .z2), (3245, .z1), (5277, .z2), (17469, .z1), (131261, .z2)], [(1753, .z2), (3277, .z1), (9373, .z2), (17501, .z1), (131293, .z2)], [(2745, .z2), (3253, .z1), (6301, .z2), (18493, .z1), (262333, .z2)], [(2777, .z2), (3285, .z1), (10397, .z2), (18525, .z1), (262365, .z2)], [(1777, .z2), (2793, .z1), (3301, .z2), (4825, .z1), (5333, .z2), (6349, .z1), (8889, .z2), (9397, .z1), (10413, .z2), (16636, .z2), (17017, .z2), (17525, .z1), (18541, .z2), (20573, .z2), (24637, .z1), (65785, .z2), (131317, .z1), (262381, .z2)], [(1765, .z2), (4813, .z1), (8877, .z2), (17005, .z1), (65773, .z2)], [(1769, .z2), (5325, .z1), (9389, .z2), (17517, .z1), (131309, .z2)], [(4793, .z2), (5301, .z1), (6317, .z2), (20541, .z1), (524477, .z2)], [(1777, .z1), (2793, .z1), (3301, .z2), (4825, .z1), (5333, .z2), (6349, .z2), (8889, .z1), (9397, .z2), (12445, .z2), (16636, .z1), (17017, .z1), (17525, .z2), (18541, .z2), (20573, .z2), (24637, .z2), (65785, .z1), (131317, .z2), (524509, .z2)], [(4841, .z2), (5349, .z1), (12461, .z2), (20589, .z1), (524525, .z2)], [(1777, .z2), (2793, .z2), (3301, .z1), (4825, .z1), (5333, .z2), (8889, .z1), (9397, .z2), (10413, .z2), (12445, .z1), (16636, .z2), (17017, .z2), (17525, .z1), (18541, .z1), (20573, .z2), (24637, .z2), (65785, .z2), (131317, .z1), (1048765, .z2)], [(8921, .z2), (9429, .z1), (10445, .z2), (24669, .z1), (1048797, .z2)], [(8937, .z2), (9445, .z1), (12493, .z2), (24685, .z1), (1048813, .z2)], [(1718, .z2), (2861, .z1), (4766, .z1), (4893, .z1), (5655, .z1), (6671, .z1), (16958, .z2), (33341, .z2), (65853, .z2), (66107, .z2), (67631, .z1), (69663, .z1), (131639, .z1), (262703, .z1)], [(1750, .z2), (2893, .z1), (8862, .z1), (8989, .z1), (9751, .z1), (10767, .z1), (16990, .z2), (33373, .z2), (65885, .z2), (66139, .z2), (67663, .z1), (73759, .z1), (131671, .z1), (262735, .z1)], [(1722, .z2), (3373, .z1), (5278, .z1), (5405, .z1), (5659, .z1), (7183, .z1), (17470, .z2), (33853, .z2), (66619, .z2), (131389, .z2), (132151, .z1), (133167, .z1), (135199, .z1), (263215, .z1)], [(1754, .z2), (3405, .z1), (9374, .z1), (9501, .z1), (9755, .z1), (11279, .z1), (17502, .z2), (33885, .z2), (66651, .z2), (131421, .z2), (132183, .z1), (133199, .z1), (139295, .z1), (263247, .z1)], [(2492, .z1), (2746, .z1), (2873, .z1), (3254, .z2), (3381, .z2), (3635, .z2), (6302, .z2), (6683, .z2), (7191, .z1), (18494, .z1), (67643, .z1), (133175, .z2), (262334, .z2), (262715, .z2), (263223, .z1)], [(2524, .z1), (2778, .z1), (2905, .z1), (3286, .z2), (3413, .z2), (3667, .z2), (10398, .z2), (10779, .z2), (11287, .z1), (18526, .z1), (67675, .z1), (133207, .z2), (262366, .z2), (262747, .z2), (263255, .z1)], [(1016, .z1), (1524, .z2), (1905, .z2), (2540, .z2), (2794, .z2), (2921, .z2), (3302, .z1), (3429, .z1), (3683, .z1), (4572, .z2), (4826, .z2), (4953, .z2), (5334, .z1), (5461, .z1), (5715, .z1), (6350, .z1), (6731, .z1), (7239, .z2), (8636, .z1), (8890, .z1), (9017, .z1), (9398, .z2), (9525, .z2), (9779, .z2), (10414, .z2), (10795, .z2), (11303, .z1), (16764, .z1), (18542, .z2), (20574, .z2), (24638, .z1), (33020, .z1), (33401, .z2), (33909, .z1), (65913, .z2), (67691, .z2), (69723, .z2), (73787, .z1), (131445, .z1), (133223, .z1), (135255, .z1), (139319, .z2), (262382, .z2), (262763, .z2), (263271, .z1)], [(1766, .z2), (4941, .z1), (8878, .z1), (9005, .z1), (9767, .z1), (12815, .z1), (17006, .z2), (33389, .z2), (65901, .z2), (66155, .z2), (69711, .z1), (73775, .z1), (131687, .z1), (524879, .z1)], [(1770, .z2), (5453, .z1), (9390, .z1), (9517, .z1), (9771, .z1), (13327, .z1), (17518, .z2), (33901, .z2), (66667, .z2), (131437, .z2), (132199, .z1), (135247, .z1), (139311, .z1), (525391, .z1)], [(4540, .z1), (4794, .z1), (4921, .z1), (5302, .z2), (5429, .z2), (5683, .z2), (6318, .z2), (6699, .z2), (7207, .z1), (20542, .z1), (69691, .z1), (135223, .z2), (524478, .z2), (524859, .z2), (525367, .z1)], [(1016, .z2), (1524, .z1), (1905, .z1), (2540, .z2), (2794, .z2), (2921, .z2), (3302, .z1), (3429, .z1), (3683, .z1), (4572, .z2), (4826, .z2), (4953, .z2), (5334, .z1), (5461, .z1), (5715, .z1), (6350, .z2), (6731, .z2), (7239, .z1), (8636, .z2), (8890, .z2), (9017, .z2), (9398, .z1), (9525, .z1), (9779, .z1), (12446, .z2), (12827, .z2), (13335, .z1), (16764, .z2), (18542, .z2), (20574, .z2), (24638, .z2), (33020, .z2), (33401, .z1), (33909, .z2), (65913, .z1), (67691, .z2), (69723, .z2), (73787, .z2), (131445, .z2), (133223, .z1), (135255, .z1), (139319, .z1), (524510, .z2), (524891, .z2), (525399, .z1)], [(4588, .z1), (4842, .z1), (4969, .z1), (5350, .z2), (5477, .z2), (5731, .z2), (12462, .z2), (12843, .z2), (13351, .z1), (20590, .z1), (69739, .z1), (135271, .z2), (524526, .z2), (524907, .z2), (525415, .z1)], [(1016, .z1), (1524, .z2), (1905, .z2), (2540, .z1), (2794, .z1), (2921, .z1), (3302, .z2), (3429, .z2), (3683, .z2), (4572, .z2), (4826, .z2), (4953, .z2), (5334, .z1), (5461, .z1), (5715, .z1), (8636, .z2), (8890, .z2), (9017, .z2), (9398, .z1), (9525, .z1), (9779, .z1), (10414, .z2), (10795, .z2), (11303, .z1), (12446, .z1), (12827, .z1), (13335, .z2), (16764, .z1), (18542, .z1), (20574, .z2), (24638, .z2), (33020, .z1), (33401, .z2), (33909, .z1), (65913, .z2), (67691, .z1), (69723, .z2), (73787, .z2), (131445, .z1), (133223, .z2), (135255, .z1), (139319, .z1), (1048766, .z2), (1049147, .z2), (1049655, .z1)], [(8668, .z1), (8922, .z1), (9049, .z1), (9430, .z2), (9557, .z2), (9811, .z2), (10446, .z2), (10827, .z2), (11335, .z1), (24670, .z1), (73819, .z1), (139351, .z2), (1048798, .z2), (1049179, .z2), (1049687, .z1)], [(8684, .z1), (8938, .z1), (9065, .z1), (9446, .z2), (9573, .z2), (9827, .z2), (12494, .z2), (12875, .z2), (13383, .z1), (24686, .z1), (73835, .z1), (139367, .z2), (1048814, .z2), (1049195, .z2), (1049703, .z1)], [(1724, .z2), (3629, .z1), (5661, .z2), (66621, .z1), (131645, .z2)], [(1756, .z2), (3661, .z1), (9757, .z2), (66653, .z1), (131677, .z2)], [(2748, .z2), (3637, .z1), (6685, .z2), (67645, .z1), (262717, .z2)], [(2780, .z2), (3669, .z1), (10781, .z2), (67677, .z1), (262749, .z2)], [(1780, .z2), (2796, .z1), (3685, .z2), (4828, .z1), (5717, .z2), (6733, .z1), (8892, .z2), (9781, .z1), (10797, .z2), (17020, .z1), (65788, .z1), (66169, .z1), (66677, .z1), (67693, .z2), (69725, .z2), (73789, .z1), (131701, .z1), (262765, .z2)], [(1772, .z2), (5709, .z1), (9773, .z2), (66669, .z1), (131693, .z2)], [(4796, .z2), (5685, .z1), (6701, .z2), (69693, .z1), (524861, .z2)], [(1780, .z1), (2796, .z1), (3685, .z2), (4828, .z1), (5717, .z2), (6733, .z2), (8892, .z1), (9781, .z2), (12829, .z2), (17020, .z2), (65788, .z2), (66169, .z2), (66677, .z2), (67693, .z2), (69725, .z2), (73789, .z2), (131701, .z2), (524893, .z2)], [(4844, .z2), (5733, .z1), (12845, .z2), (69741, .z1), (524909, .z2)], [(1780, .z2), (2796, .z2), (3685, .z1), (4828, .z1), (5717, .z2), (8892, .z1), (9781, .z2), (10797, .z2), (12829, .z1), (17020, .z1), (65788, .z1), (66169, .z1), (66677, .z1), (67693, .z1), (69725, .z2), (73789, .z2), (131701, .z1), (1049149, .z2)], [(8924, .z2), (9813, .z1), (10829, .z2), (73821, .z1), (1049181, .z2)], [(8940, .z2), (9829, .z1), (12877, .z2), (73837, .z1), (1049197, .z2)], [(3260, .z2), (3641, .z1), (7197, .z2), (133181, .z1), (263229, .z2)], [(3292, .z2), (3673, .z1), (11293, .z2), (133213, .z1), (263261, .z2)], [(1784, .z2), (3308, .z1), (3689, .z2), (5340, .z1), (5721, .z2), (7245, .z1), (9404, .z2), (9785, .z1), (11309, .z2), (17532, .z1), (66681, .z2), (131324, .z1), (131705, .z2), (132213, .z2), (133229, .z2), (135261, .z2), (139325, .z1), (263277, .z2)], [(5308, .z2), (5689, .z1), (7213, .z2), (135229, .z1), (525373, .z2)], [(1784, .z1), (3308, .z1), (3689, .z2), (5340, .z1), (5721, .z2), (7245, .z2), (9404, .z1), (9785, .z2), (13341, .z2), (17532, .z2), (66681, .z1), (131324, .z2), (131705, .z1), (132213, .z1), (133229, .z2), (135261, .z2), (139325, .z2), (525405, .z2)], [(5356, .z2), (5737, .z1), (13357, .z2), (135277, .z1), (525421, .z2)], [(1784, .z2), (3308, .z2), (3689, .z1), (5340, .z1), (5721, .z2), (9404, .z1), (9785, .z2), (11309, .z2), (13341, .z1), (17532, .z1), (66681, .z2), (131324, .z1), (131705, .z2), (132213, .z2), (133229, .z1), (135261, .z2), (139325, .z2), (1049661, .z2)], [(9436, .z2), (9817, .z1), (11341, .z2), (139357, .z1), (1049693, .z2)], [(9452, .z2), (9833, .z1), (13389, .z2), (139373, .z1), (1049709, .z2)], [(1777, .z1), (6349, .z2), (8889, .z1), (9397, .z2), (10413, .z2), (12445, .z1), (16636, .z2), (18541, .z2), (20573, .z1), (24637, .z1), (65785, .z1), (131317, .z2), (262381, .z2), (524509, .z1)], [(1016, .z2), (1524, .z1), (1905, .z1), (2540, .z1), (2794, .z2), (2921, .z1), (3302, .z1), (3429, .z2), (3683, .z1), (4572, .z2), (4826, .z1), (4953, .z2), (5334, .z2), (5461, .z1), (5715, .z2), (6350, .z2), (6731, .z2), (7239, .z1), (8890, .z1), (9398, .z2), (9779, .z2), (10414, .z2), (10795, .z2), (11303, .z1), (12446, .z1), (12827, .z1), (13335, .z2), (16764, .z2), (18542, .z2), (20574, .z1), (24638, .z1), (65913, .z1), (67691, .z2), (69723, .z1), (73787, .z1), (131445, .z2), (133223, .z1), (135255, .z2), (139319, .z2), (262382, .z2), (262763, .z2), (263271, .z1), (524510, .z1), (524891, .z1), (525399, .z2)], [(1780, .z1), (6733, .z2), (8892, .z1), (9781, .z2), (10797, .z2), (12829, .z1), (17020, .z2), (66169, .z1), (67693, .z2), (69725, .z1), (73789, .z1), (131701, .z2), (262765, .z2), (524893, .z1)], [(1784, .z1), (7245, .z2), (9404, .z1), (9785, .z2), (11309, .z2), (13341, .z1), (17532, .z2), (66681, .z1), (132213, .z2), (133229, .z2), (135261, .z1), (139325, .z1), (263277, .z2), (525405, .z1)], [(2808, .z2), (3316, .z1), (3697, .z2), (6364, .z1), (6745, .z2), (7253, .z1), (10428, .z2), (10809, .z1), (11317, .z2), (18556, .z1), (67705, .z2), (133237, .z1), (262396, .z2), (262777, .z1), (263285, .z2)], [(4856, .z2), (5364, .z1), (5745, .z2), (6380, .z1), (6761, .z2), (7269, .z1), (12476, .z2), (12857, .z1), (13365, .z2), (20604, .z1), (69753, .z2), (135285, .z1), (524540, .z2), (524921, .z1), (525429, .z2)], [(8952, .z2), (9460, .z1), (9841, .z2), (10476, .z1), (10857, .z2), (11365, .z1), (12508, .z2), (12889, .z1), (13397, .z2), (24700, .z1), (73849, .z2), (139381, .z1), (1048828, .z2), (1049209, .z1), (1049717, .z2)], [(2789, .z2), (4821, .z1), (8885, .z2), (17013, .z1), (65781, .z2)], [(1777, .z1), (2793, .z1), (3301, .z1), (4825, .z2), (5333, .z2), (6349, .z2), (8889, .z2), (10413, .z2), (12445, .z1), (16636, .z2), (17017, .z2), (17525, .z2), (18541, .z2), (20573, .z1), (24637, .z1), (65785, .z2), (262381, .z2), (524509, .z1)], [(2801, .z2), (6357, .z1), (10421, .z2), (18549, .z1), (262389, .z2)], [(4849, .z2), (6373, .z1), (12469, .z2), (20597, .z1), (524533, .z2)], [(8945, .z2), (10469, .z1), (12501, .z2), (24693, .z1), (1048821, .z2)], [(2790, .z2), (4949, .z1), (8886, .z1), (9013, .z1), (10791, .z1), (12823, .z1), (17014, .z2), (33397, .z2), (65909, .z2), (66163, .z2), (69719, .z1), (73783, .z1), (262759, .z1), (524887, .z1)], [(1016, .z1), (1524, .z2), (1778, .z2), (1905, .z2), (2540, .z1), (2921, .z1), (3302, .z2), (3429, .z2), (3683, .z2), (4572, .z1), (4826, .z1), (4953, .z1), (5334, .z2), (5715, .z2), (6350, .z1), (6477, .z1), (6731, .z1), (7239, .z2), (8636, .z1), (8890, .z1), (9017, .z1), (10414, .z1), (10541, .z1), (10795, .z1), (12446, .z1), (12827, .z1), (14351, .z1), (16764, .z1), (17526, .z2), (20574, .z1), (24638, .z1), (33020, .z1), (33401, .z2), (34925, .z2), (65913, .z2), (66675, .z2), (69723, .z1), (73787, .z1), (262509, .z2), (263271, .z1), (266319, .z1), (270383, .z1), (524510, .z1), (524891, .z1), (526415, .z1)], [(2802, .z2), (6485, .z1), (10422, .z1), (10549, .z1), (10803, .z1), (14359, .z1), (18550, .z2), (34933, .z2), (67699, .z2), (262517, .z2), (264295, .z1), (266327, .z1), (270391, .z1), (526423, .z1)], [(4596, .z1), (4850, .z1), (4977, .z1), (6374, .z2), (6501, .z2), (6755, .z2), (12470, .z2), (12851, .z2), (14375, .z1), (20598, .z1), (69747, .z1), (266343, .z2), (524534, .z2), (524915, .z2), (526439, .z1)], [(8692, .z1), (8946, .z1), (9073, .z1), (10470, .z2), (10597, .z2), (10851, .z2), (12502, .z2), (12883, .z2), (14407, .z1), (24694, .z1), (73843, .z1), (270439, .z2), (1048822, .z2), (1049203, .z2), (1050727, .z1)], [(1780, .z1), (2796, .z1), (3685, .z1), (4828, .z2), (5717, .z2), (6733, .z2), (8892, .z2), (10797, .z2), (12829, .z1), (17020, .z1), (65788, .z1), (66169, .z1), (66677, .z2), (67693, .z2), (69725, .z1), (73789, .z1), (262765, .z2), (524893, .z1)], [(2804, .z2), (6741, .z1), (10805, .z2), (67701, .z1), (262773, .z2)], [(4852, .z2), (6757, .z1), (12853, .z2), (69749, .z1), (524917, .z2)], [(8948, .z2), (10853, .z1), (12885, .z2), (73845, .z1), (1049205, .z2)], [(2808, .z2), (3316, .z1), (3697, .z2), (6364, .z1), (6745, .z2), (7253, .z1), (10428, .z2), (10809, .z1), (11317, .z2), (18556, .z1), (67705, .z2), (133237, .z1), (262396, .z1), (262777, .z2), (263285, .z1), (264301, .z1), (266333, .z2), (270397, .z1)], [(6332, .z2), (6713, .z1), (7221, .z2), (266301, .z1), (526397, .z2)], [(2808, .z2), (7253, .z1), (10428, .z2), (10809, .z1), (11317, .z1), (14365, .z2), (18556, .z1), (67705, .z2), (133237, .z2), (263285, .z2), (264301, .z2), (266333, .z2), (270397, .z2), (526429, .z2)], [(4856, .z1), (5364, .z1), (5745, .z2), (6380, .z1), (6761, .z2), (7269, .z2), (12476, .z1), (12857, .z2), (14381, .z2), (20604, .z2), (69753, .z1), (266349, .z1), (524540, .z1), (524921, .z2), (526445, .z2)]]
def V3_4 : List MVec := [[(2808, .z1), (6364, .z2), (6745, .z1), (7253, .z1), (11317, .z1), (14365, .z1), (18556, .z2), (67705, .z1), (133237, .z1), (263285, .z1), (264301, .z1), (266333, .z2), (270397, .z2), (1050685, .z2)], [(10460, .z2), (10841, .z1), (11349, .z2), (270429, .z1), (1050717, .z2)], [(8952, .z1), (9460, .z1), (9841, .z2), (10476, .z1), (10857, .z2), (11365, .z2), (12508, .z1), (12889, .z2), (14413, .z2), (24700, .z2), (73849, .z1), (270445, .z1), (1048828, .z1), (1049209, .z2), (1050733, .z2)], [(6388, .z2), (6769, .z1), (14389, .z2), (266357, .z1), (526453, .z2)], [(10484, .z2), (10865, .z1), (14421, .z2), (270453, .z1), (1050741, .z2)], [(4856, .z1), (7269, .z2), (12476, .z1), (12857, .z2), (13365, .z2), (14381, .z1), (20604, .z2), (69753, .z1), (135285, .z1), (266349, .z2), (525429, .z1), (526445, .z2), (528477, .z2), (532541, .z1)], [(4856, .z1), (6380, .z2), (6761, .z1), (7269, .z1), (13365, .z1), (14381, .z1), (20604, .z2), (69753, .z1), (135285, .z1), (525429, .z1), (526445, .z1), (528477, .z2), (532541, .z2), (1052733, .z2)], [(8952, .z2), (9460, .z2), (9841, .z1), (10476, .z1), (10857, .z2), (12508, .z1), (12889, .z2), (13397, .z2), (14413, .z1), (24700, .z1), (73849, .z2), (532573, .z1), (1048828, .z2), (1049209, .z1), (1052765, .z2)], [(12524, .z2), (12905, .z1), (13413, .z2), (532589, .z1), (1052781, .z2)], [(12532, .z2), (12913, .z1), (14437, .z2), (532597, .z1), (1052789, .z2)], [(8952, .z1), (11365, .z2), (12508, .z1), (12889, .z2), (13397, .z2), (14413, .z1), (24700, .z2), (73849, .z1), (139381, .z1), (270445, .z2), (1049717, .z1), (1050733, .z2), (1052765, .z2), (1056829, .z1)], [(3305, .z2), (5337, .z1), (9401, .z2), (17529, .z1), (131321, .z2)], [(3313, .z2), (6361, .z1), (10425, .z2), (18553, .z1), (262393, .z2)], [(5361, .z2), (6377, .z1), (12473, .z2), (20601, .z1), (524537, .z2)], [(9457, .z2), (10473, .z1), (12505, .z2), (24697, .z1), (1048825, .z2)], [(1016, .z2), (1524, .z1), (1778, .z1), (1905, .z1), (2540, .z2), (2794, .z2), (2921, .z2), (3429, .z1), (3683, .z1), (4572, .z2), (4826, .z2), (5334, .z1), (5461, .z1), (5715, .z1), (6350, .z2), (6477, .z2), (6731, .z2), (7239, .z1), (8636, .z2), (9398, .z1), (9525, .z1), (10414, .z2), (10541, .z2), (11303, .z1), (12446, .z2), (13335, .z1), (14351, .z2), (16764, .z2), (17018, .z2), (20574, .z2), (24638, .z2), (33020, .z2), (33909, .z2), (34925, .z1), (131445, .z2), (131699, .z2), (135255, .z1), (139319, .z1), (262509, .z1), (262763, .z1), (266319, .z2), (270383, .z2), (524510, .z2), (525399, .z1), (526415, .z2)], [(3306, .z2), (5465, .z1), (9402, .z1), (9529, .z1), (11307, .z1), (13339, .z1), (17530, .z2), (33913, .z2), (131449, .z2), (132211, .z2), (135259, .z1), (139323, .z1), (263275, .z1), (525403, .z1)], [(3314, .z2), (6489, .z1), (10426, .z1), (10553, .z1), (11315, .z1), (14363, .z1), (18554, .z2), (34937, .z2), (133235, .z2), (262521, .z2), (264299, .z1), (266331, .z1), (270395, .z1), (526427, .z1)], [(4600, .z1), (5362, .z1), (5489, .z1), (6378, .z2), (6505, .z2), (7267, .z2), (12474, .z2), (13363, .z2), (14379, .z1), (20602, .z1), (135283, .z1), (266347, .z2), (524538, .z2), (525427, .z2), (526443, .z1)], [(8696, .z1), (9458, .z1), (9585, .z1), (10474, .z2), (10601, .z2), (11363, .z2), (12506, .z2), (13395, .z2), (14411, .z1), (24698, .z1), (139379, .z1), (270443, .z2), (1048826, .z2), (1049715, .z2), (1050731, .z1)], [(3308, .z2), (5721, .z1), (9404, .z1), (9785, .z1), (11309, .z1), (13341, .z1), (17532, .z2), (66681, .z2), (131705, .z2), (132213, .z2), (135261, .z1), (139325, .z1), (263277, .z1), (525405, .z1)], [(3316, .z2), (6745, .z1), (10428, .z1), (10809, .z1), (11317, .z1), (14365, .z1), (18556, .z2), (67705, .z2), (133237, .z2), (262777, .z2), (264301, .z1), (266333, .z1), (270397, .z1), (526429, .z1)], [(4856, .z1), (5364, .z1), (5745, .z1), (6380, .z2), (6761, .z2), (7269, .z2), (12476, .z2), (13365, .z2), (14381, .z1), (20604, .z1), (135285, .z1), (266349, .z2), (524540, .z2), (525429, .z2), (526445, .z1)], [(8952, .z1), (9460, .z1), (9841, .z1), (10476, .z2), (10857, .z2), (11365, .z2), (12508, .z2), (13397, .z2), (14413, .z1), (24700, .z1), (139381, .z1), (270445, .z2), (1048828, .z2), (1049717, .z2), (1050733, .z1)], [(3320, .z2), (7257, .z1), (11321, .z2), (133241, .z1), (263289, .z2)], [(5368, .z2), (7273, .z1), (13369, .z2), (135289, .z1), (525433, .z2)], [(9464, .z2), (11369, .z1), (13401, .z2), (139385, .z1), (1049721, .z2)], [(6392, .z2), (7281, .z1), (14393, .z2), (266361, .z1), (526457, .z2)], [(10488, .z2), (11377, .z1), (14425, .z2), (270457, .z1), (1050745, .z2)], [(12536, .z2), (13425, .z1), (14441, .z2), (532601, .z1), (1052793, .z2)], [(1846, .z2), (2862, .z1), (4894, .z2), (33342, .z1), (65854, .z2)], [(1878, .z2), (2894, .z1), (8990, .z2), (33374, .z1), (65886, .z2)], [(1850, .z2), (3374, .z1), (5406, .z2), (33854, .z1), (131390, .z2)], [(1882, .z2), (3406, .z1), (9502, .z2), (33886, .z1), (131422, .z2)], [(2874, .z2), (3382, .z1), (6430, .z2), (34878, .z1), (262462, .z2)], [(2906, .z2), (3414, .z1), (10526, .z2), (34910, .z1), (262494, .z2)], [(1906, .z2), (2922, .z1), (3430, .z2), (4954, .z1), (5462, .z2), (6478, .z1), (9018, .z2), (9526, .z1), (10542, .z2), (33148, .z2), (33402, .z2), (33910, .z1), (34926, .z2), (36958, .z2), (41022, .z1), (65914, .z2), (131446, .z1), (262510, .z2)], [(1894, .z2), (4942, .z1), (9006, .z2), (33390, .z1), (65902, .z2)], [(1898, .z2), (5454, .z1), (9518, .z2), (33902, .z1), (131438, .z2)], [(4922, .z2), (5430, .z1), (6446, .z2), (36926, .z1), (524606, .z2)], [(1906, .z1), (2922, .z1), (3430, .z2), (4954, .z1), (5462, .z2), (6478, .z2), (9018, .z1), (9526, .z2), (12574, .z2), (33148, .z1), (33402, .z1), (33910, .z2), (34926, .z2), (36958, .z2), (41022, .z2), (65914, .z1), (131446, .z2), (524638, .z2)], [(4970, .z2), (5478, .z1), (12590, .z2), (36974, .z1), (524654, .z2)], [(1906, .z2), (2922, .z2), (3430, .z1), (4954, .z1), (5462, .z2), (9018, .z1), (9526, .z2), (10542, .z2), (12574, .z1), (33148, .z2), (33402, .z2), (33910, .z1), (34926, .z1), (36958, .z2), (41022, .z2), (65914, .z2), (131446, .z1), (1048894, .z2)], [(9050, .z2), (9558, .z1), (10574, .z2), (41054, .z1), (1048926, .z2)], [(9066, .z2), (9574, .z1), (12622, .z2), (41070, .z1), (1048942, .z2)], [(1852, .z2), (3630, .z1), (5662, .z2), (66622, .z1), (131646, .z2)], [(1884, .z2), (3662, .z1), (9758, .z2), (66654, .z1), (131678, .z2)], [(2876, .z2), (3638, .z1), (6686, .z2), (67646, .z1), (262718, .z2)], [(2908, .z2), (3670, .z1), (10782, .z2), (67678, .z1), (262750, .z2)], [(1908, .z2), (2924, .z1), (3686, .z2), (4956, .z1), (5718, .z2), (6734, .z1), (9020, .z2), (9782, .z1), (10798, .z2), (33404, .z1), (65916, .z1), (66170, .z1), (66678, .z1), (67694, .z2), (69726, .z2), (73790, .z1), (131702, .z1), (262766, .z2)], [(1900, .z2), (5710, .z1), (9774, .z2), (66670, .z1), (131694, .z2)], [(4924, .z2), (5686, .z1), (6702, .z2), (69694, .z1), (524862, .z2)], [(1908, .z1), (2924, .z1), (3686, .z2), (4956, .z1), (5718, .z2), (6734, .z2), (9020, .z1), (9782, .z2), (12830, .z2), (33404, .z2), (65916, .z2), (66170, .z2), (66678, .z2), (67694, .z2), (69726, .z2), (73790, .z2), (131702, .z2), (524894, .z2)], [(4972, .z2), (5734, .z1), (12846, .z2), (69742, .z1), (524910, .z2)], [(1908, .z2), (2924, .z2), (3686, .z1), (4956, .z1), (5718, .z2), (9020, .z1), (9782, .z2), (10798, .z2), (12830, .z1), (33404, .z1), (65916, .z1), (66170, .z1), (66678, .z1), (67694, .z1), (69726, .z2), (73790, .z2), (131702, .z1), (1049150, .z2)], [(9052, .z2), (9814, .z1), (10830, .z2), (73822, .z1), (1049182, .z2)], [(9068, .z2), (9830, .z1), (12878, .z2), (73838, .z1), (1049198, .z2)], [(3388, .z2), (3642, .z1), (7198, .z2), (133182, .z1), (263230, .z2)], [(3420, .z2), (3674, .z1), (11294, .z2), (133214, .z1), (263262, .z2)], [(1912, .z2), (3436, .z1), (3690, .z2), (5468, .z1), (5722, .z2), (7246, .z1), (9532, .z2), (9786, .z1), (11310, .z2), (33916, .z1), (66682, .z2), (131452, .z1), (131706, .z2), (132214, .z2), (133230, .z2), (135262, .z2), (139326, .z1), (263278, .z2)], [(5436, .z2), (5690, .z1), (7214, .z2), (135230, .z1), (525374, .z2)], [(1912, .z1), (3436, .z1), (3690, .z2), (5468, .z1), (5722, .z2), (7246, .z2), (9532, .z1), (9786, .z2), (13342, .z2), (33916, .z2), (66682, .z1), (131452, .z2), (131706, .z1), (132214, .z1), (133230, .z2), (135262, .z2), (139326, .z2), (525406, .z2)], [(5484, .z2), (5738, .z1), (13358, .z2), (135278, .z1), (525422, .z2)], [(1912, .z2), (3436, .z2), (3690, .z1), (5468, .z1), (5722, .z2), (9532, .z1), (9786, .z2), (11310, .z2), (13342, .z1), (33916, .z1), (66682, .z2), (131452, .z1), (131706, .z2), (132214, .z2), (133230, .z1), (135262, .z2), (139326, .z2), (1049662, .z2)], [(9564, .z2), (9818, .z1), (11342, .z2), (139358, .z1), (1049694, .z2)], [(9580, .z2), (9834, .z1), (13390, .z2), (139374, .z1), (1049710, .z2)], [(1906, .z1), (6478, .z2), (9018, .z1), (9526, .z2), (10542, .z2), (12574, .z1), (33148, .z2), (34926, .z2), (36958, .z1), (41022, .z1), (65914, .z1), (131446, .z2), (262510, .z2), (524638, .z1)], [(1908, .z1), (6734, .z2), (9020, .z1), (9782, .z2), (10798, .z2), (12830, .z1), (33404, .z2), (66170, .z1), (67694, .z2), (69726, .z1), (73790, .z1), (131702, .z2), (262766, .z2), (524894, .z1)], [(1912, .z1), (7246, .z2), (9532, .z1), (9786, .z2), (11310, .z2), (13342, .z1), (33916, .z2), (66682, .z1), (132214, .z2), (133230, .z2), (135262, .z1), (139326, .z1), (263278, .z2), (525406, .z1)], [(2936, .z2), (3444, .z1), (3698, .z2), (6492, .z1), (6746, .z2), (7254, .z1), (10556, .z2), (10810, .z1), (11318, .z2), (34940, .z1), (67706, .z2), (133238, .z1), (262524, .z2), (262778, .z1), (263286, .z2)], [(4984, .z2), (5492, .z1), (5746, .z2), (6508, .z1), (6762, .z2), (7270, .z1), (12604, .z2), (12858, .z1), (13366, .z2), (36988, .z1), (69754, .z2), (135286, .z1), (524668, .z2), (524922, .z1), (525430, .z2)], [(9080, .z2), (9588, .z1), (9842, .z2), (10604, .z1), (10858, .z2), (11366, .z1), (12636, .z2), (12890, .z1), (13398, .z2), (41084, .z1), (73850, .z2), (139382, .z1), (1048956, .z2), (1049210, .z1), (1049718, .z2)], [(2918, .z2), (4950, .z1), (9014, .z2), (33398, .z1), (65910, .z2)], [(1906, .z1), (2922, .z1), (3430, .z1), (4954, .z2), (5462, .z2), (6478, .z2), (9018, .z2), (10542, .z2), (12574, .z1), (33148, .z2), (33402, .z2), (33910, .z2), (34926, .z2), (36958, .z1), (41022, .z1), (65914, .z2), (262510, .z2), (524638, .z1)], [(2930, .z2), (6486, .z1), (10550, .z2), (34934, .z1), (262518, .z2)], [(4978, .z2), (6502, .z1), (12598, .z2), (36982, .z1), (524662, .z2)], [(9074, .z2), (10598, .z1), (12630, .z2), (41078, .z1), (1048950, .z2)], [(1908, .z1), (2924, .z1), (3686, .z1), (4956, .z2), (5718, .z2), (6734, .z2), (9020, .z2), (10798, .z2), (12830, .z1), (33404, .z1), (65916, .z1), (66170, .z1), (66678, .z2), (67694, .z2), (69726, .z1), (73790, .z1), (262766, .z2), (524894, .z1)], [(2932, .z2), (6742, .z1), (10806, .z2), (67702, .z1), (262774, .z2)], [(4980, .z2), (6758, .z1), (12854, .z2), (69750, .z1), (524918, .z2)]]
def V3_5 : List MVec := [[(9076, .z2), (10854, .z1), (12886, .z2), (73846, .z1), (1049206, .z2)], [(2936, .z2), (3444, .z1), (3698, .z2), (6492, .z1), (6746, .z2), (7254, .z1), (10556, .z2), (10810, .z1), (11318, .z2), (34940, .z1), (67706, .z2), (133238, .z1), (262524, .z1), (262778, .z2), (263286, .z1), (264302, .z1), (266334, .z2), (270398, .z1)], [(6460, .z2), (6714, .z1), (7222, .z2), (266302, .z1), (526398, .z2)], [(2936, .z2), (7254, .z1), (10556, .z2), (10810, .z1), (11318, .z1), (14366, .z2), (34940, .z1), (67706, .z2), (133238, .z2), (263286, .z2), (264302, .z2), (266334, .z2), (270398, .z2), (526430, .z2)], [(4984, .z1), (5492, .z1), (5746, .z2), (6508, .z1), (6762, .z2), (7270, .z2), (12604, .z1), (12858, .z2), (14382, .z2), (36988, .z2), (69754, .z1), (266350, .z1), (524668, .z1), (524922, .z2), (526446, .z2)], [(2936, .z1), (6492, .z2), (6746, .z1), (7254, .z1), (11318, .z1), (14366, .z1), (34940, .z2), (67706, .z1), (133238, .z1), (263286, .z1), (264302, .z1), (266334, .z2), (270398, .z2), (1050686, .z2)], [(10588, .z2), (10842, .z1), (11350, .z2), (270430, .z1), (1050718, .z2)], [(9080, .z1), (9588, .z1), (9842, .z2), (10604, .z1), (10858, .z2), (11366, .z2), (12636, .z1), (12890, .z2), (14414, .z2), (41084, .z2), (73850, .z1), (270446, .z1), (1048956, .z1), (1049210, .z2), (1050734, .z2)], [(6516, .z2), (6770, .z1), (14390, .z2), (266358, .z1), (526454, .z2)], [(10612, .z2), (10866, .z1), (14422, .z2), (270454, .z1), (1050742, .z2)], [(4984, .z1), (7270, .z2), (12604, .z1), (12858, .z2), (13366, .z2), (14382, .z1), (36988, .z2), (69754, .z1), (135286, .z1), (266350, .z2), (525430, .z1), (526446, .z2), (528478, .z2), (532542, .z1)], [(4984, .z1), (6508, .z2), (6762, .z1), (7270, .z1), (13366, .z1), (14382, .z1), (36988, .z2), (69754, .z1), (135286, .z1), (525430, .z1), (526446, .z1), (528478, .z2), (532542, .z2), (1052734, .z2)], [(9080, .z2), (9588, .z2), (9842, .z1), (10604, .z1), (10858, .z2), (12636, .z1), (12890, .z2), (13398, .z2), (14414, .z1), (41084, .z1), (73850, .z2), (532574, .z1), (1048956, .z2), (1049210, .z1), (1052766, .z2)], [(12652, .z2), (12906, .z1), (13414, .z2), (532590, .z1), (1052782, .z2)], [(12660, .z2), (12914, .z1), (14438, .z2), (532598, .z1), (1052790, .z2)], [(9080, .z1), (11366, .z2), (12636, .z1), (12890, .z2), (13398, .z2), (14414, .z1), (41084, .z2), (73850, .z1), (139382, .z1), (270446, .z2), (1049718, .z1), (1050734, .z2), (1052766, .z2), (1056830, .z1)], [(3434, .z2), (5466, .z1), (9530, .z2), (33914, .z1), (131450, .z2)], [(3442, .z2), (6490, .z1), (10554, .z2), (34938, .z1), (262522, .z2)], [(5490, .z2), (6506, .z1), (12602, .z2), (36986, .z1), (524666, .z2)], [(9586, .z2), (10602, .z1), (12634, .z2), (41082, .z1), (1048954, .z2)], [(3436, .z2), (5722, .z1), (9532, .z1), (9786, .z1), (11310, .z1), (13342, .z1), (33916, .z2), (66682, .z2), (131706, .z2), (132214, .z2), (135262, .z1), (139326, .z1), (263278, .z1), (525406, .z1)], [(3444, .z2), (6746, .z1), (10556, .z1), (10810, .z1), (11318, .z1), (14366, .z1), (34940, .z2), (67706, .z2), (133238, .z2), (262778, .z2), (264302, .z1), (266334, .z1), (270398, .z1), (526430, .z1)], [(4984, .z1), (5492, .z1), (5746, .z1), (6508, .z2), (6762, .z2), (7270, .z2), (12604, .z2), (13366, .z2), (14382, .z1), (36988, .z1), (135286, .z1), (266350, .z2), (524668, .z2), (525430, .z2), (526446, .z1)], [(9080, .z1), (9588, .z1), (9842, .z1), (10604, .z2), (10858, .z2), (11366, .z2), (12636, .z2), (13398, .z2), (14414, .z1), (41084, .z1), (139382, .z1), (270446, .z2), (1048956, .z2), (1049718, .z2), (1050734, .z1)], [(3448, .z2), (7258, .z1), (11322, .z2), (133242, .z1), (263290, .z2)], [(5496, .z2), (7274, .z1), (13370, .z2), (135290, .z1), (525434, .z2)], [(9592, .z2), (11370, .z1), (13402, .z2), (139386, .z1), (1049722, .z2)], [(6520, .z2), (7282, .z1), (14394, .z2), (266362, .z1), (526458, .z2)], [(10616, .z2), (11378, .z1), (14426, .z2), (270458, .z1), (1050746, .z2)], [(12664, .z2), (13426, .z1), (14442, .z2), (532602, .z1), (1052794, .z2)], [(3692, .z2), (5724, .z1), (9788, .z2), (66684, .z1), (131708, .z2)], [(3700, .z2), (6748, .z1), (10812, .z2), (67708, .z1), (262780, .z2)], [(5748, .z2), (6764, .z1), (12860, .z2), (69756, .z1), (524924, .z2)], [(9844, .z2), (10860, .z1), (12892, .z2), (73852, .z1), (1049212, .z2)], [(3704, .z2), (7260, .z1), (11324, .z2), (133244, .z1), (263292, .z2)], [(5752, .z2), (7276, .z1), (13372, .z2), (135292, .z1), (525436, .z2)], [(9848, .z2), (11372, .z1), (13404, .z2), (139388, .z1), (1049724, .z2)], [(6776, .z2), (7284, .z1), (14396, .z2), (266364, .z1), (526460, .z2)], [(10872, .z2), (11380, .z1), (14428, .z2), (270460, .z1), (1050748, .z2)], [(12920, .z2), (13428, .z1), (14444, .z2), (532604, .z1), (1052796, .z2)]]
def V3 : List MVec := V3_0 ++ V3_1 ++ V3_2 ++ V3_3 ++ V3_4 ++ V3_5
def U3_0 : List MVec := [[(923, .z2)], [(939, .z2)], [(971, .z2)], [(925, .z2)], [(941, .z2)], [(973, .z2)], [(1437, .z2)], [(1453, .z2)], [(1485, .z2)], [(953, .z2), (1461, .z1), (1715, .z2), (16574, .z2)], [(985, .z2), (1493, .z1), (1747, .z2), (16606, .z2)], [(1001, .z2), (1509, .z1), (1763, .z2), (16622, .z2)], [(947, .z2)], [(979, .z2)], [(949, .z2)], [(981, .z2)], [(2461, .z2)], [(953, .z1), (1461, .z1), (1715, .z1), (2477, .z2), (16574, .z1)], [(985, .z1), (1493, .z1), (1747, .z1), (2509, .z2), (16606, .z1)], [(2485, .z2)], [(2517, .z2)], [(1009, .z2), (2533, .z1), (2787, .z2), (16630, .z2)], [(995, .z2)], [(997, .z2)], [(1715, .z2), (2477, .z2)], [(4525, .z2)], [(1001, .z1), (1509, .z1), (1763, .z1), (4557, .z2), (16622, .z1)], [(4533, .z2)], [(1009, .z1), (2533, .z1), (2787, .z1), (4565, .z2), (16630, .z1)], [(4581, .z2)], [(1747, .z2), (2509, .z2)], [(1763, .z2), (4557, .z2)], [(8653, .z2)], [(2787, .z2), (4565, .z2)], [(8661, .z2)], [(8677, .z2)], [(926, .z2)], [(942, .z2)], [(974, .z2)], [(1438, .z2)], [(1454, .z2)], [(1486, .z2)], [(1843, .z1), (32958, .z2)], [(1875, .z1), (32990, .z2)], [(1891, .z1), (33006, .z2)], [(950, .z2)], [(982, .z2)], [(2462, .z2)], [(1462, .z2), (1843, .z2), (2478, .z2), (32958, .z1)], [(1494, .z2), (1875, .z2), (2510, .z2), (32990, .z1)], [(2486, .z2)], [(2518, .z2)], [(2915, .z1), (33014, .z2)], [(998, .z2)], [(1843, .z2), (2478, .z2)], [(4526, .z2)], [(1510, .z2), (1891, .z2), (4558, .z2), (33006, .z1)], [(4534, .z2)], [(2534, .z2), (2915, .z2), (4566, .z2), (33014, .z1)], [(4582, .z2)], [(1875, .z2), (2510, .z2)], [(1891, .z2), (4558, .z2)], [(8654, .z2)], [(2915, .z2), (4566, .z2)], [(8662, .z2)], [(8678, .z2)], [(1694, .z2)], [(1710, .z2)], [(1742, .z2)], [(1845, .z1), (65726, .z2)], [(1877, .z1), (65758, .z2)], [(1893, .z1), (65774, .z2)], [(2718, .z2)], [(2734, .z2), (65726, .z1)], [(2766, .z2), (65758, .z1)], [(2742, .z2)], [(2774, .z2)], [(2917, .z1), (65782, .z2)], [(1845, .z2), (2734, .z2)], [(4782, .z2)]]
def U3_1 : List MVec := [[(4814, .z2), (65774, .z1)], [(4790, .z2)], [(4822, .z2), (65782, .z1)], [(4838, .z2)], [(1877, .z2), (2766, .z2)], [(1893, .z2), (4814, .z2)], [(8910, .z2)], [(2917, .z2), (4822, .z2)], [(8918, .z2)], [(8934, .z2)], [(953, .z2), (1461, .z1), (1715, .z1), (16574, .z1)], [(985, .z2), (1493, .z1), (1747, .z1), (16606, .z1)], [(954, .z1), (1462, .z2), (1843, .z2), (32958, .z1)], [(986, .z1), (1494, .z2), (1875, .z2), (32990, .z1)], [(956, .z1), (65726, .z1)], [(988, .z1), (65758, .z1)], [(1849, .z1), (131262, .z1)], [(1881, .z1), (131294, .z1)], [(2873, .z1), (262334, .z1)], [(2905, .z1), (262366, .z1)], [(1905, .z2), (2921, .z1), (33020, .z2), (65786, .z1), (131318, .z1), (262382, .z2), (524510, .z2), (1048766, .z1)], [(1001, .z2), (1509, .z1), (1763, .z1), (16622, .z1)], [(1002, .z1), (1510, .z2), (1891, .z2), (33006, .z1)], [(1004, .z1), (65774, .z1)], [(1897, .z1), (131310, .z1)], [(4921, .z1), (524478, .z1)], [(1778, .z1), (1905, .z2), (2794, .z2), (2921, .z2), (3302, .z2), (3429, .z2), (4953, .z1), (16764, .z1), (33020, .z1), (65786, .z2), (131318, .z2), (262382, .z2), (524510, .z2), (1048766, .z2)], [(4969, .z1), (524526, .z1)], [(1778, .z1), (1905, .z2), (2794, .z2), (2921, .z1), (3302, .z2), (3429, .z2), (4953, .z1), (16764, .z1), (33020, .z2), (65786, .z1), (131318, .z2), (262382, .z1), (524510, .z2), (1048766, .z2)], [(9049, .z1), (1048798, .z1)], [(9065, .z1), (1048814, .z1)], [(1009, .z2), (2533, .z1), (2787, .z1), (16630, .z1)], [(1010, .z1), (2534, .z2), (2915, .z2), (33014, .z1)], [(1012, .z1), (65782, .z1)], [(1016, .z1), (1905, .z1), (131318, .z1)], [(2929, .z1), (262390, .z1)], [(4977, .z1), (524534, .z1)], [(9073, .z1), (1048822, .z1)], [(1459, .z2)], [(1491, .z2)], [(1461, .z2), (1715, .z2)], [(1493, .z2), (1747, .z2)], [(1465, .z2)], [(1497, .z2)], [(2489, .z2)], [(2521, .z2)], [(1521, .z2), (2537, .z1), (3299, .z2), (16634, .z2)], [(1507, .z2)], [(1509, .z2), (1763, .z2)], [(1513, .z2)], [(4537, .z2)], [(1521, .z1), (2537, .z1), (3299, .z1), (4569, .z2), (16634, .z1)], [(4585, .z2)], [(3299, .z2), (4569, .z2)], [(8665, .z2)], [(8681, .z2)], [(1462, .z2), (1843, .z2)], [(1494, .z2), (1875, .z2)], [(1466, .z2)], [(1498, .z2)], [(2490, .z2)], [(2522, .z2)], [(3427, .z1), (33018, .z2)], [(1510, .z2), (1891, .z2)], [(1514, .z2)], [(4538, .z2)], [(2538, .z2), (3427, .z2), (4570, .z2), (33018, .z1)], [(4586, .z2)], [(3427, .z2), (4570, .z2)], [(8666, .z2)], [(8682, .z2)], [(1849, .z1), (131262, .z2)], [(1881, .z1), (131294, .z2)], [(1897, .z1), (131310, .z2)], [(3230, .z2)], [(1468, .z2), (3246, .z2)], [(1500, .z2), (3278, .z2)], [(2746, .z2), (262334, .z2)], [(2778, .z2), (262366, .z2)], [(1778, .z2), (1905, .z2), (2794, .z1), (2921, .z2), (3302, .z2), (3429, .z2), (16764, .z2), (33020, .z2), (131318, .z2), (524510, .z2), (1048766, .z1)]]
def U3_2 : List MVec := [[(1849, .z2), (3246, .z2)], [(5294, .z2)], [(1516, .z2), (5326, .z2)], [(4794, .z2), (4921, .z2), (5302, .z2), (524478, .z2)], [(1016, .z1), (1524, .z2), (1778, .z1), (2794, .z2), (3429, .z2), (4826, .z2), (4953, .z2), (5334, .z2), (65786, .z1), (524510, .z2)], [(4842, .z2), (524526, .z2)], [(1881, .z2), (3278, .z2)], [(1897, .z2), (5326, .z2)], [(9422, .z2)], [(1778, .z2), (1905, .z1), (2794, .z1), (2921, .z1), (3302, .z1), (4826, .z2), (4953, .z2), (5334, .z2), (16764, .z2), (33020, .z1), (65786, .z2), (131318, .z1), (262382, .z2), (524510, .z1), (1048766, .z1)], [(8922, .z2), (9049, .z2), (9430, .z2), (1048798, .z2)], [(8938, .z2), (9065, .z2), (9446, .z2), (1048814, .z2)], [(3258, .z2)], [(3290, .z2)], [(3433, .z1), (131322, .z2)], [(5306, .z2)], [(5338, .z2), (131322, .z1)], [(5354, .z2)], [(3433, .z2), (5338, .z2)], [(9434, .z2)], [(9450, .z2)], [(1521, .z2), (2537, .z1), (3299, .z1), (16634, .z1)], [(1522, .z1), (2538, .z2), (3427, .z2), (33018, .z1)], [(1016, .z1), (16764, .z2), (65786, .z1)], [(1528, .z1), (131322, .z1)], [(3441, .z1), (262394, .z1)], [(5489, .z1), (524538, .z1)], [(9585, .z1), (1048826, .z1)], [(2531, .z2)], [(2533, .z2), (2787, .z2)], [(2537, .z2), (3299, .z2)], [(2545, .z2)], [(4593, .z2)], [(8689, .z2)], [(2534, .z2), (2915, .z2)], [(2538, .z2), (3427, .z2)], [(2546, .z2)], [(4594, .z2)], [(8690, .z2)], [(2492, .z1), (2746, .z2), (3254, .z1), (262334, .z2)], [(2524, .z1), (2778, .z2), (3286, .z1), (262366, .z2)], [(1016, .z1), (1524, .z2), (1778, .z1), (1905, .z1), (2540, .z1), (2794, .z2), (3302, .z1), (262382, .z2)], [(2929, .z1), (262390, .z2)], [(2873, .z2), (3254, .z2)], [(4921, .z2), (5302, .z2)], [(1016, .z1), (1524, .z2), (1778, .z1), (2794, .z2), (3429, .z2), (4953, .z2), (5334, .z2), (33020, .z2), (65786, .z1), (131318, .z2), (262382, .z1), (524510, .z2), (1048766, .z1)], [(6326, .z2)], [(2548, .z2), (6358, .z2)], [(4850, .z2), (524534, .z2)], [(2905, .z2), (3286, .z2)], [(1778, .z2), (1905, .z1), (2794, .z1), (2921, .z1), (3302, .z1), (3429, .z1), (4953, .z2), (5334, .z2), (16764, .z2), (33020, .z1), (65786, .z2), (131318, .z1), (262382, .z2), (524510, .z1), (1048766, .z2)], [(9049, .z2), (9430, .z2)], [(2929, .z2), (6358, .z2)], [(10454, .z2)], [(8946, .z2), (9073, .z2), (10470, .z2), (1048822, .z2)], [(3441, .z1), (262394, .z2)], [(6330, .z2)], [(2552, .z2), (6362, .z2)], [(5362, .z2), (524538, .z2)], [(3441, .z2), (6362, .z2)], [(10458, .z2)], [(9458, .z2), (9585, .z2), (10474, .z2), (1048826, .z2)], [(6386, .z2)], [(10482, .z2)], [(4540, .z1), (4794, .z2), (4921, .z2), (524478, .z2)], [(1778, .z1), (2794, .z2), (3429, .z2), (4572, .z1), (4826, .z2), (4953, .z2), (16764, .z1), (33020, .z2), (65786, .z1), (131318, .z2), (262382, .z1), (524510, .z1), (1048766, .z1)], [(4588, .z1), (4842, .z2), (5350, .z1), (524526, .z2)], [(4596, .z1), (4850, .z2), (6374, .z1), (524534, .z2)], [(1778, .z1), (1905, .z2), (2794, .z2), (2921, .z1), (3302, .z1), (3429, .z2), (16764, .z1), (33020, .z2), (65786, .z1), (131318, .z2), (262382, .z1), (524510, .z2), (1048766, .z1)], [(4969, .z2), (5350, .z2)], [(9065, .z2), (9446, .z2)], [(4977, .z2), (6374, .z2)], [(9073, .z2), (10470, .z2)], [(12518, .z2)], [(4600, .z1), (5362, .z2), (6378, .z1), (524538, .z2)], [(5489, .z2), (6378, .z2)], [(9585, .z2), (10474, .z2)], [(12522, .z2)], [(12530, .z2)], [(1016, .z2), (1524, .z1), (2540, .z2), (3302, .z2), (3429, .z2), (4572, .z1), (4826, .z2), (4953, .z2), (16764, .z1), (33020, .z2), (65786, .z1), (131318, .z2), (262382, .z1), (524510, .z2)]]
def U3_3 : List MVec := [[(8668, .z1), (8922, .z2), (9049, .z2), (1048798, .z2)], [(8684, .z1), (8938, .z2), (9065, .z2), (1048814, .z2)], [(8692, .z1), (8946, .z2), (9073, .z2), (1048822, .z2)], [(8696, .z1), (9458, .z2), (9585, .z2), (1048826, .z2)], [(1717, .z2)], [(1749, .z2)], [(1721, .z2)], [(1753, .z2)], [(2745, .z2)], [(2777, .z2)], [(1777, .z2), (2793, .z1), (3301, .z2), (16636, .z2)], [(1765, .z2)], [(1769, .z2)], [(4793, .z2)], [(1777, .z1), (2793, .z1), (3301, .z1), (4825, .z2), (16636, .z1)], [(4841, .z2)], [(3301, .z2), (4825, .z2)], [(8921, .z2)], [(8937, .z2)], [(1718, .z2), (1845, .z2)], [(1750, .z2), (1877, .z2)], [(1722, .z2), (1849, .z2)], [(1754, .z2), (1881, .z2)], [(2746, .z2), (2873, .z2)], [(2778, .z2), (2905, .z2)], [(1778, .z2), (1905, .z2), (2794, .z1), (2921, .z1), (3302, .z2), (3429, .z2), (16764, .z2), (33020, .z2)], [(1766, .z2), (1893, .z2)], [(1770, .z2), (1897, .z2)], [(4794, .z2), (4921, .z2)], [(1778, .z1), (1905, .z1), (2794, .z1), (2921, .z1), (3302, .z1), (3429, .z1), (4826, .z2), (4953, .z2), (16764, .z1), (33020, .z1)], [(4842, .z2), (4969, .z2)], [(3302, .z2), (3429, .z2), (4826, .z2), (4953, .z2)], [(8922, .z2), (9049, .z2)], [(8938, .z2), (9065, .z2)], [(1724, .z2)], [(1756, .z2)], [(2748, .z2)], [(2780, .z2)], [(3685, .z1), (65788, .z2)], [(1772, .z2)], [(4796, .z2)], [(2796, .z2), (3685, .z2), (4828, .z2), (65788, .z1)], [(4844, .z2)], [(3685, .z2), (4828, .z2)], [(8924, .z2)], [(8940, .z2)], [(3260, .z2)], [(3292, .z2)], [(3689, .z1), (131324, .z2)], [(5308, .z2)], [(5340, .z2), (131324, .z1)], [(5356, .z2)], [(3689, .z2), (5340, .z2)], [(9436, .z2)], [(9452, .z2)], [(1777, .z2), (2793, .z1), (3301, .z1), (16636, .z1)], [(16764, .z2), (33020, .z1)], [(1780, .z1), (2796, .z2), (3685, .z2), (65788, .z1)], [(1784, .z1), (131324, .z1)], [(3697, .z1), (262396, .z1)], [(5745, .z1), (524540, .z1)], [(9841, .z1), (1048828, .z1)], [(2789, .z2)], [(2793, .z2), (3301, .z2)], [(2801, .z2)], [(4849, .z2)], [(8945, .z2)], [(2790, .z2), (2917, .z2)], [(1778, .z1), (1905, .z1), (2794, .z1), (2921, .z1), (3302, .z1), (3429, .z1), (16764, .z1)], [(2802, .z2), (2929, .z2)], [(4850, .z2), (4977, .z2)], [(8946, .z2), (9073, .z2)], [(2796, .z2), (3685, .z2)], [(2804, .z2)], [(4852, .z2)], [(8948, .z2)], [(3697, .z1), (262396, .z2)], [(6332, .z2)], [(2808, .z2), (6364, .z2)], [(5364, .z2), (524540, .z2)]]
def U3_4 : List MVec := [[(3697, .z2), (6364, .z2)], [(10460, .z2)], [(9460, .z2), (9841, .z2), (10476, .z2), (1048828, .z2)], [(6388, .z2)], [(10484, .z2)], [(4856, .z1), (5364, .z2), (6380, .z1), (524540, .z2)], [(5745, .z2), (6380, .z2)], [(9841, .z2), (10476, .z2)], [(12524, .z2)], [(12532, .z2)], [(8952, .z1), (9460, .z2), (9841, .z2), (1048828, .z2)], [(3305, .z2)], [(3313, .z2)], [(5361, .z2)], [(9457, .z2)], [(1778, .z2), (1905, .z2), (2794, .z1), (2921, .z1), (3302, .z1), (3429, .z1), (16764, .z2)], [(3306, .z2), (3433, .z2)], [(3314, .z2), (3441, .z2)], [(5362, .z2), (5489, .z2)], [(9458, .z2), (9585, .z2)], [(3308, .z2), (3689, .z2)], [(3316, .z2), (3697, .z2)], [(5364, .z2), (5745, .z2)], [(9460, .z2), (9841, .z2)], [(3320, .z2)], [(5368, .z2)], [(9464, .z2)], [(6392, .z2)], [(10488, .z2)], [(12536, .z2)], [(1846, .z2)], [(1878, .z2)], [(1850, .z2)], [(1882, .z2)], [(2874, .z2)], [(2906, .z2)], [(1906, .z2), (2922, .z1), (3430, .z2), (33148, .z2)], [(1894, .z2)], [(1898, .z2)], [(4922, .z2)], [(1906, .z1), (2922, .z1), (3430, .z1), (4954, .z2), (33148, .z1)], [(4970, .z2)], [(3430, .z2), (4954, .z2)], [(9050, .z2)], [(9066, .z2)], [(1852, .z2)], [(1884, .z2)], [(2876, .z2)], [(2908, .z2)], [(3686, .z1), (65916, .z2)], [(1900, .z2)], [(4924, .z2)], [(2924, .z2), (3686, .z2), (4956, .z2), (65916, .z1)], [(4972, .z2)], [(3686, .z2), (4956, .z2)], [(9052, .z2)], [(9068, .z2)], [(3388, .z2)], [(3420, .z2)], [(3690, .z1), (131452, .z2)], [(5436, .z2)], [(5468, .z2), (131452, .z1)], [(5484, .z2)], [(3690, .z2), (5468, .z2)], [(9564, .z2)], [(9580, .z2)], [(1906, .z2), (2922, .z1), (3430, .z1), (33148, .z1)], [(1908, .z1), (2924, .z2), (3686, .z2), (65916, .z1)], [(1912, .z1), (131452, .z1)], [(3698, .z1), (262524, .z1)], [(5746, .z1), (524668, .z1)], [(9842, .z1), (1048956, .z1)], [(2918, .z2)], [(2922, .z2), (3430, .z2)], [(2930, .z2)], [(4978, .z2)], [(9074, .z2)], [(2924, .z2), (3686, .z2)], [(2932, .z2)], [(4980, .z2)]]
def U3_5 : List MVec := [[(9076, .z2)], [(3698, .z1), (262524, .z2)], [(6460, .z2)], [(2936, .z2), (6492, .z2)], [(5492, .z2), (524668, .z2)], [(3698, .z2), (6492, .z2)], [(10588, .z2)], [(9588, .z2), (9842, .z2), (10604, .z2), (1048956, .z2)], [(6516, .z2)], [(10612, .z2)], [(4984, .z1), (5492, .z2), (6508, .z1), (524668, .z2)], [(5746, .z2), (6508, .z2)], [(9842, .z2), (10604, .z2)], [(12652, .z2)], [(12660, .z2)], [(9080, .z1), (9588, .z2), (9842, .z2), (1048956, .z2)], [(3434, .z2)], [(3442, .z2)], [(5490, .z2)], [(9586, .z2)], [(3436, .z2), (3690, .z2)], [(3444, .z2), (3698, .z2)], [(5492, .z2), (5746, .z2)], [(9588, .z2), (9842, .z2)], [(3448, .z2)], [(5496, .z2)], [(9592, .z2)], [(6520, .z2)], [(10616, .z2)], [(12664, .z2)], [(3692, .z2)], [(3700, .z2)], [(5748, .z2)], [(9844, .z2)], [(3704, .z2)], [(5752, .z2)], [(9848, .z2)], [(6776, .z2)], [(10872, .z2)], [(12920, .z2)]]
def U3 : List MVec := U3_0 ++ U3_1 ++ U3_2 ++ U3_3 ++ U3_4 ++ U3_5
def V4_0 : List MVec := [[(1975, .z1), (2991, .z2), (5023, .z1), (17215, .z2), (33471, .z1), (65983, .z2)], [(2007, .z1), (3023, .z2), (9119, .z1), (17247, .z2), (33503, .z1), (66015, .z2)], [(1979, .z1), (3503, .z2), (5535, .z1), (17727, .z2), (33983, .z1), (131519, .z2)], [(2011, .z1), (3535, .z2), (9631, .z1), (17759, .z2), (34015, .z1), (131551, .z2)], [(3003, .z1), (3511, .z2), (6559, .z1), (18751, .z2), (35007, .z1), (262591, .z2)], [(3035, .z1), (3543, .z2), (10655, .z1), (18783, .z2), (35039, .z1), (262623, .z2)], [(2035, .z1), (3051, .z2), (3559, .z1), (5083, .z2), (5591, .z1), (6607, .z2), (9147, .z1), (9655, .z2), (10671, .z1), (16894, .z1), (17275, .z1), (17783, .z2), (18799, .z1), (20831, .z1), (24895, .z2), (33277, .z2), (33531, .z2), (34039, .z1), (35055, .z2), (37087, .z2), (41151, .z1), (49279, .z1), (66043, .z2), (131575, .z1), (262639, .z2)], [(2023, .z1), (5071, .z2), (9135, .z1), (17263, .z2), (33519, .z1), (66031, .z2)], [(2027, .z1), (5583, .z2), (9647, .z1), (17775, .z2), (34031, .z1), (131567, .z2)], [(5051, .z1), (5559, .z2), (6575, .z1), (20799, .z2), (37055, .z1), (524735, .z2)], [(2035, .z2), (3051, .z2), (3559, .z1), (5083, .z2), (5591, .z1), (6607, .z1), (9147, .z2), (9655, .z1), (12703, .z1), (16894, .z2), (17275, .z2), (17783, .z1), (18799, .z1), (20831, .z1), (24895, .z1), (33277, .z1), (33531, .z1), (34039, .z2), (35055, .z2), (37087, .z2), (41151, .z2), (49279, .z2), (66043, .z1), (131575, .z2), (524767, .z2)], [(5099, .z1), (5607, .z2), (12719, .z1), (20847, .z2), (37103, .z1), (524783, .z2)], [(2035, .z1), (3051, .z1), (3559, .z2), (5083, .z2), (5591, .z1), (9147, .z2), (9655, .z1), (10671, .z1), (12703, .z2), (16894, .z1), (17275, .z1), (17783, .z2), (18799, .z2), (20831, .z1), (24895, .z1), (33277, .z2), (33531, .z2), (34039, .z1), (35055, .z1), (37087, .z2), (41151, .z2), (49279, .z1), (66043, .z2), (131575, .z1), (1049023, .z2)], [(9179, .z1), (9687, .z2), (10703, .z1), (24927, .z2), (41183, .z1), (1049055, .z2)], [(9195, .z1), (9703, .z2), (12751, .z1), (24943, .z2), (41199, .z1), (1049071, .z2)], [(1981, .z1), (3759, .z2), (5791, .z1), (17983, .z2), (66751, .z1), (131775, .z2)], [(2013, .z1), (3791, .z2), (9887, .z1), (18015, .z2), (66783, .z1), (131807, .z2)], [(3005, .z1), (3767, .z2), (6815, .z1), (19007, .z2), (67775, .z1), (262847, .z2)], [(3037, .z1), (3799, .z2), (10911, .z1), (19039, .z2), (67807, .z1), (262879, .z2)], [(2037, .z1), (3053, .z2), (3815, .z1), (5085, .z2), (5847, .z1), (6863, .z2), (9149, .z1), (9911, .z2), (10927, .z1), (17150, .z1), (17277, .z1), (18039, .z2), (19055, .z1), (21087, .z1), (25151, .z2), (33533, .z1), (66045, .z1), (66299, .z1), (66807, .z1), (67823, .z2), (69855, .z2), (73919, .z1), (82047, .z1), (131831, .z1), (262895, .z2)], [(2029, .z1), (5839, .z2), (9903, .z1), (18031, .z2), (66799, .z1), (131823, .z2)], [(5053, .z1), (5815, .z2), (6831, .z1), (21055, .z2), (69823, .z1), (524991, .z2)], [(2037, .z2), (3053, .z2), (3815, .z1), (5085, .z2), (5847, .z1), (6863, .z1), (9149, .z2), (9911, .z1), (12959, .z1), (17150, .z2), (17277, .z2), (18039, .z1), (19055, .z1), (21087, .z1), (25151, .z1), (33533, .z2), (66045, .z2), (66299, .z2), (66807, .z2), (67823, .z2), (69855, .z2), (73919, .z2), (82047, .z2), (131831, .z2), (525023, .z2)], [(5101, .z1), (5863, .z2), (12975, .z1), (21103, .z2), (69871, .z1), (525039, .z2)], [(2037, .z1), (3053, .z1), (3815, .z2), (5085, .z2), (5847, .z1), (9149, .z2), (9911, .z1), (10927, .z1), (12959, .z2), (17150, .z1), (17277, .z1), (18039, .z2), (19055, .z2), (21087, .z1), (25151, .z1), (33533, .z1), (66045, .z1), (66299, .z1), (66807, .z1), (67823, .z1), (69855, .z2), (73919, .z2), (82047, .z1), (131831, .z1), (1049279, .z2)], [(9181, .z1), (9943, .z2), (10959, .z1), (25183, .z2), (73951, .z1), (1049311, .z2)], [(9197, .z1), (9959, .z2), (13007, .z1), (25199, .z2), (73967, .z1), (1049327, .z2)], [(3517, .z1), (3771, .z2), (7327, .z1), (19519, .z2), (133311, .z1), (263359, .z2)], [(3549, .z1), (3803, .z2), (11423, .z1), (19551, .z2), (133343, .z1), (263391, .z2)], [(2041, .z1), (3565, .z2), (3819, .z1), (5597, .z2), (5851, .z1), (7375, .z2), (9661, .z1), (9915, .z2), (11439, .z1), (17662, .z1), (17789, .z1), (18043, .z2), (19567, .z1), (21599, .z1), (25663, .z2), (34045, .z1), (66811, .z2), (131581, .z1), (131835, .z2), (132343, .z2), (133359, .z2), (135391, .z2), (139455, .z1), (147583, .z1), (263407, .z2)], [(5565, .z1), (5819, .z2), (7343, .z1), (21567, .z2), (135359, .z1), (525503, .z2)], [(2041, .z2), (3565, .z2), (3819, .z1), (5597, .z2), (5851, .z1), (7375, .z1), (9661, .z2), (9915, .z1), (13471, .z1), (17662, .z2), (17789, .z2), (18043, .z1), (19567, .z1), (21599, .z1), (25663, .z1), (34045, .z2), (66811, .z1), (131581, .z2), (131835, .z1), (132343, .z1), (133359, .z2), (135391, .z2), (139455, .z2), (147583, .z2), (525535, .z2)], [(5613, .z1), (5867, .z2), (13487, .z1), (21615, .z2), (135407, .z1), (525551, .z2)], [(2041, .z1), (3565, .z1), (3819, .z2), (5597, .z2), (5851, .z1), (9661, .z2), (9915, .z1), (11439, .z1), (13471, .z2), (17662, .z1), (17789, .z1), (18043, .z2), (19567, .z2), (21599, .z1), (25663, .z1), (34045, .z1), (66811, .z2), (131581, .z1), (131835, .z2), (132343, .z2), (133359, .z1), (135391, .z2), (139455, .z2), (147583, .z1), (1049791, .z2)], [(9693, .z1), (9947, .z2), (11471, .z1), (25695, .z2), (139487, .z1), (1049823, .z2)], [(9709, .z1), (9963, .z2), (13519, .z1), (25711, .z2), (139503, .z1), (1049839, .z2)], [(16893, .z1), (17147, .z2), (17655, .z1), (18671, .z2), (20703, .z1), (24767, .z2)], [(2035, .z2), (6607, .z1), (9147, .z2), (9655, .z1), (10671, .z1), (12703, .z2), (16894, .z2), (17275, .z2), (17783, .z1), (24895, .z1), (33277, .z2), (35055, .z2), (37087, .z1), (41151, .z1), (66043, .z1), (131575, .z2), (262639, .z2), (524767, .z1)], [(2037, .z2), (6863, .z1), (9149, .z2), (9911, .z1), (10927, .z1), (12959, .z2), (17150, .z2), (17277, .z2), (18039, .z1), (25151, .z1), (33533, .z2), (66299, .z1), (67823, .z2), (69855, .z1), (73919, .z1), (131831, .z2), (262895, .z2), (525023, .z1)], [(2041, .z2), (7375, .z1), (9661, .z2), (9915, .z1), (11439, .z1), (13471, .z2), (17662, .z2), (17789, .z2), (18043, .z1), (25663, .z1), (34045, .z2), (66811, .z1), (132343, .z2), (133359, .z2), (135391, .z1), (139455, .z1), (263407, .z2), (525535, .z1)], [(3065, .z1), (3573, .z2), (3827, .z1), (6621, .z2), (6875, .z1), (7383, .z2), (10685, .z1), (10939, .z2), (11447, .z1), (18686, .z1), (18813, .z1), (19067, .z2), (19575, .z1), (22623, .z1), (26687, .z2), (35069, .z1), (67835, .z2), (133367, .z1), (262653, .z2), (262907, .z1), (263415, .z2), (278655, .z2)], [(5113, .z1), (5621, .z2), (5875, .z1), (6637, .z2), (6891, .z1), (7399, .z2), (12733, .z1), (12987, .z2), (13495, .z1), (20734, .z1), (20861, .z1), (21115, .z2), (21623, .z1), (22639, .z1), (28735, .z2), (37117, .z1), (69883, .z2), (135415, .z1), (524797, .z2), (525051, .z1), (525559, .z2), (540799, .z2)], [(9209, .z1), (9717, .z2), (9971, .z1), (10733, .z2), (10987, .z1), (11495, .z2), (12765, .z1), (13019, .z2), (13527, .z1), (24830, .z1), (24957, .z1), (25211, .z2), (25719, .z1), (26735, .z1), (28767, .z2), (41213, .z1), (73979, .z2), (139511, .z1), (1049085, .z2), (1049339, .z1), (1049847, .z2), (1065087, .z2)], [(3047, .z1), (5079, .z2), (9143, .z1), (17271, .z2), (33527, .z1), (66039, .z2)], [(2035, .z2), (3051, .z2), (3559, .z2), (5083, .z1), (5591, .z1), (6607, .z1), (9147, .z1), (10671, .z1), (12703, .z2), (16894, .z1), (17275, .z1), (17783, .z1), (18799, .z1), (20831, .z2), (24895, .z2), (33277, .z2), (33531, .z2), (34039, .z2), (35055, .z2), (37087, .z1), (41151, .z1), (49279, .z1), (66043, .z2), (262639, .z2), (524767, .z1)], [(3059, .z1), (6615, .z2), (10679, .z1), (18807, .z2), (35063, .z1), (262647, .z2)], [(5107, .z1), (6631, .z2), (12727, .z1), (20855, .z2), (37111, .z1), (524791, .z2)], [(9203, .z1), (10727, .z2), (12759, .z1), (24951, .z2), (41207, .z1), (1049079, .z2)], [(2037, .z2), (3053, .z2), (3815, .z2), (5085, .z1), (5847, .z1), (6863, .z1), (9149, .z1), (10927, .z1), (12959, .z2), (17150, .z1), (17277, .z1), (18039, .z1), (19055, .z1), (21087, .z2), (25151, .z2), (33533, .z1), (66045, .z1), (66299, .z1), (66807, .z2), (67823, .z2), (69855, .z1), (73919, .z1), (82047, .z1), (262895, .z2), (525023, .z1)], [(3061, .z1), (6871, .z2), (10935, .z1), (19063, .z2), (67831, .z1), (262903, .z2)], [(5109, .z1), (6887, .z2), (12983, .z1), (21111, .z2), (69879, .z1), (525047, .z2)], [(9205, .z1), (10983, .z2), (13015, .z1), (25207, .z2), (73975, .z1), (1049335, .z2)], [(3065, .z1), (3573, .z2), (3827, .z1), (6621, .z2), (6875, .z1), (7383, .z2), (10685, .z1), (10939, .z2), (11447, .z1), (18686, .z1), (18813, .z1), (19067, .z2), (19575, .z1), (22623, .z1), (26687, .z2), (35069, .z1), (67835, .z2), (133367, .z1), (262653, .z1), (262907, .z2), (263415, .z1), (264431, .z1), (266463, .z2), (270527, .z1), (278655, .z1)], [(6589, .z1), (6843, .z2), (7351, .z1), (22591, .z2), (266431, .z1), (526527, .z2)], [(3065, .z1), (7383, .z2), (10685, .z1), (10939, .z2), (11447, .z2), (14495, .z1), (18686, .z1), (18813, .z1), (19067, .z2), (26687, .z2), (35069, .z1), (67835, .z2), (133367, .z2), (263415, .z2), (264431, .z2), (266463, .z2), (270527, .z2), (526559, .z2)], [(5113, .z2), (5621, .z2), (5875, .z1), (6637, .z2), (6891, .z1), (7399, .z1), (12733, .z2), (12987, .z1), (14511, .z1), (20734, .z2), (20861, .z2), (21115, .z1), (21623, .z1), (22639, .z1), (28735, .z1), (37117, .z2), (69883, .z1), (266479, .z1), (524797, .z1), (525051, .z2), (526575, .z2), (540799, .z1)], [(3065, .z2), (6621, .z1), (6875, .z2), (7383, .z2), (11447, .z2), (14495, .z2), (18686, .z2), (18813, .z2), (19067, .z1), (22623, .z2), (35069, .z2), (67835, .z1), (133367, .z1), (263415, .z1), (264431, .z1), (266463, .z2), (270527, .z2), (1050815, .z2)], [(10717, .z1), (10971, .z2), (11479, .z1), (26719, .z2), (270559, .z1), (1050847, .z2)], [(9209, .z2), (9717, .z2), (9971, .z1), (10733, .z2), (10987, .z1), (11495, .z1), (12765, .z2), (13019, .z1), (14543, .z1), (24830, .z2), (24957, .z2), (25211, .z1), (25719, .z1), (26735, .z1), (28767, .z1), (41213, .z2), (73979, .z1), (270575, .z1), (1049085, .z1), (1049339, .z2), (1050863, .z2), (1065087, .z1)], [(6645, .z1), (6899, .z2), (14519, .z1), (22647, .z2), (266487, .z1), (526583, .z2)], [(10741, .z1), (10995, .z2), (14551, .z1), (26743, .z2), (270583, .z1), (1050871, .z2)], [(5113, .z2), (7399, .z1), (12733, .z2), (12987, .z1), (13495, .z1), (14511, .z2), (20734, .z2), (20861, .z2), (21115, .z1), (28735, .z1), (37117, .z2), (69883, .z1), (135415, .z1), (266479, .z2), (525559, .z1), (526575, .z2), (528607, .z2), (532671, .z1)], [(5113, .z2), (6637, .z1), (6891, .z2), (7399, .z2), (13495, .z2), (14511, .z2), (20734, .z2), (20861, .z2), (21115, .z1), (22639, .z2), (37117, .z2), (69883, .z1), (135415, .z1), (525559, .z1), (526575, .z1), (528607, .z2), (532671, .z2), (1052863, .z2)], [(9209, .z1), (9717, .z1), (9971, .z2), (10733, .z2), (10987, .z1), (12765, .z2), (13019, .z1), (13527, .z1), (14543, .z2), (24830, .z1), (24957, .z1), (25211, .z2), (25719, .z2), (26735, .z1), (28767, .z1), (41213, .z1), (73979, .z2), (532703, .z1), (1049085, .z2), (1049339, .z1), (1052895, .z2), (1065087, .z2)], [(12781, .z1), (13035, .z2), (13543, .z1), (28783, .z2), (532719, .z1), (1052911, .z2)], [(12789, .z1), (13043, .z2), (14567, .z1), (28791, .z2), (532727, .z1), (1052919, .z2)], [(9209, .z2), (11495, .z1), (12765, .z2), (13019, .z1), (13527, .z1), (14543, .z2), (24830, .z2), (24957, .z2), (25211, .z1), (28767, .z1), (41213, .z2), (73979, .z1), (139511, .z1), (270575, .z2), (1049847, .z1), (1050863, .z2), (1052895, .z2), (1056959, .z1)], [(1982, .z1), (3887, .z2), (5919, .z1), (34367, .z2), (66879, .z1), (131903, .z2)], [(2014, .z1), (3919, .z2), (10015, .z1), (34399, .z2), (66911, .z1), (131935, .z2)], [(3006, .z1), (3895, .z2), (6943, .z1), (35391, .z2), (67903, .z1), (262975, .z2)], [(3038, .z1), (3927, .z2), (11039, .z1), (35423, .z2), (67935, .z1), (263007, .z2)], [(2038, .z1), (3054, .z2), (3943, .z1), (5086, .z2), (5975, .z1), (6991, .z2), (9150, .z1), (10039, .z2), (11055, .z1), (17278, .z2), (33534, .z2), (33661, .z2), (34423, .z2), (35439, .z1), (37471, .z1), (41535, .z2), (66046, .z1), (66427, .z1), (66935, .z1), (67951, .z2), (69983, .z2), (74047, .z1), (98431, .z1), (131959, .z1), (263023, .z2)], [(2030, .z1), (5967, .z2), (10031, .z1), (34415, .z2), (66927, .z1), (131951, .z2)], [(5054, .z1), (5943, .z2), (6959, .z1), (37439, .z2), (69951, .z1), (525119, .z2)], [(2038, .z2), (3054, .z2), (3943, .z1), (5086, .z2), (5975, .z1), (6991, .z1), (9150, .z2), (10039, .z1), (13087, .z1), (17278, .z1), (33534, .z1), (33661, .z1), (34423, .z1), (35439, .z1), (37471, .z1), (41535, .z1), (66046, .z2), (66427, .z2), (66935, .z2), (67951, .z2), (69983, .z2), (74047, .z2), (98431, .z2), (131959, .z2), (525151, .z2)], [(5102, .z1), (5991, .z2), (13103, .z1), (37487, .z2), (69999, .z1), (525167, .z2)], [(2038, .z1), (3054, .z1), (3943, .z2), (5086, .z2), (5975, .z1), (9150, .z2), (10039, .z1), (11055, .z1), (13087, .z2), (17278, .z2), (33534, .z2), (33661, .z2), (34423, .z2), (35439, .z2), (37471, .z1), (41535, .z1), (66046, .z1), (66427, .z1), (66935, .z1), (67951, .z1), (69983, .z2), (74047, .z2), (98431, .z1), (131959, .z1), (1049407, .z2)], [(9182, .z1), (10071, .z2), (11087, .z1), (41567, .z2), (74079, .z1), (1049439, .z2)], [(9198, .z1), (10087, .z2), (13135, .z1), (41583, .z2), (74095, .z1), (1049455, .z2)], [(3518, .z1), (3899, .z2), (7455, .z1), (35903, .z2), (133439, .z1), (263487, .z2)]]
def V4_1 : List MVec := [[(3550, .z1), (3931, .z2), (11551, .z1), (35935, .z2), (133471, .z1), (263519, .z2)], [(2042, .z1), (3566, .z2), (3947, .z1), (5598, .z2), (5979, .z1), (7503, .z2), (9662, .z1), (10043, .z2), (11567, .z1), (17790, .z2), (34046, .z2), (34173, .z2), (34427, .z2), (35951, .z1), (37983, .z1), (42047, .z2), (66939, .z2), (131582, .z1), (131963, .z2), (132471, .z2), (133487, .z2), (135519, .z2), (139583, .z1), (163967, .z1), (263535, .z2)], [(5566, .z1), (5947, .z2), (7471, .z1), (37951, .z2), (135487, .z1), (525631, .z2)], [(2042, .z2), (3566, .z2), (3947, .z1), (5598, .z2), (5979, .z1), (7503, .z1), (9662, .z2), (10043, .z1), (13599, .z1), (17790, .z1), (34046, .z1), (34173, .z1), (34427, .z1), (35951, .z1), (37983, .z1), (42047, .z1), (66939, .z1), (131582, .z2), (131963, .z1), (132471, .z1), (133487, .z2), (135519, .z2), (139583, .z2), (163967, .z2), (525663, .z2)], [(5614, .z1), (5995, .z2), (13615, .z1), (37999, .z2), (135535, .z1), (525679, .z2)], [(2042, .z1), (3566, .z1), (3947, .z2), (5598, .z2), (5979, .z1), (9662, .z2), (10043, .z1), (11567, .z1), (13599, .z2), (17790, .z2), (34046, .z2), (34173, .z2), (34427, .z2), (35951, .z2), (37983, .z1), (42047, .z1), (66939, .z2), (131582, .z1), (131963, .z2), (132471, .z2), (133487, .z1), (135519, .z2), (139583, .z2), (163967, .z1), (1049919, .z2)], [(9694, .z1), (10075, .z2), (11599, .z1), (42079, .z2), (139615, .z1), (1049951, .z2)], [(9710, .z1), (10091, .z2), (13647, .z1), (42095, .z2), (139631, .z1), (1049967, .z2)], [(2035, .z1), (6607, .z2), (9147, .z1), (9655, .z2), (10671, .z2), (12703, .z1), (16894, .z2), (18799, .z2), (20831, .z1), (24895, .z1), (33277, .z2), (33531, .z2), (34039, .z1), (41151, .z1), (66043, .z2), (131575, .z1), (262639, .z1), (524767, .z2)], [(33278, .z1), (33659, .z2), (34167, .z1), (35183, .z2), (37215, .z1), (41279, .z2)], [(2038, .z2), (6991, .z1), (9150, .z2), (10039, .z1), (11055, .z1), (13087, .z2), (17278, .z1), (33534, .z1), (33661, .z1), (34423, .z1), (41535, .z1), (66427, .z1), (67951, .z2), (69983, .z1), (74047, .z1), (131959, .z2), (263023, .z2), (525151, .z1)], [(2042, .z2), (7503, .z1), (9662, .z2), (10043, .z1), (11567, .z1), (13599, .z2), (17790, .z1), (34046, .z1), (34173, .z1), (34427, .z1), (42047, .z1), (66939, .z1), (132471, .z2), (133487, .z2), (135519, .z1), (139583, .z1), (263535, .z2), (525663, .z1)], [(3066, .z1), (3574, .z2), (3955, .z1), (6622, .z2), (7003, .z1), (7511, .z2), (10686, .z1), (11067, .z2), (11575, .z1), (18814, .z2), (35070, .z2), (35197, .z2), (35451, .z2), (35959, .z1), (39007, .z1), (43071, .z2), (67963, .z2), (133495, .z1), (262654, .z2), (263035, .z1), (263543, .z2), (295039, .z2)], [(5114, .z1), (5622, .z2), (6003, .z1), (6638, .z2), (7019, .z1), (7527, .z2), (12734, .z1), (13115, .z2), (13623, .z1), (20862, .z2), (37118, .z2), (37245, .z2), (37499, .z2), (38007, .z1), (39023, .z1), (45119, .z2), (70011, .z2), (135543, .z1), (524798, .z2), (525179, .z1), (525687, .z2), (557183, .z2)], [(9210, .z1), (9718, .z2), (10099, .z1), (10734, .z2), (11115, .z1), (11623, .z2), (12766, .z1), (13147, .z2), (13655, .z1), (24958, .z2), (41214, .z2), (41341, .z2), (41595, .z2), (42103, .z1), (43119, .z1), (45151, .z2), (74107, .z2), (139639, .z1), (1049086, .z2), (1049467, .z1), (1049975, .z2), (1081471, .z2)], [(2038, .z2), (3054, .z2), (3943, .z2), (5086, .z1), (5975, .z1), (6991, .z1), (9150, .z1), (11055, .z1), (13087, .z2), (17278, .z2), (33534, .z2), (33661, .z2), (34423, .z1), (35439, .z1), (37471, .z2), (41535, .z2), (66046, .z1), (66427, .z1), (66935, .z2), (67951, .z2), (69983, .z1), (74047, .z1), (98431, .z1), (263023, .z2), (525151, .z1)], [(3062, .z1), (6999, .z2), (11063, .z1), (35447, .z2), (67959, .z1), (263031, .z2)], [(5110, .z1), (7015, .z2), (13111, .z1), (37495, .z2), (70007, .z1), (525175, .z2)], [(9206, .z1), (11111, .z2), (13143, .z1), (41591, .z2), (74103, .z1), (1049463, .z2)], [(3066, .z1), (3574, .z2), (3955, .z1), (6622, .z2), (7003, .z1), (7511, .z2), (10686, .z1), (11067, .z2), (11575, .z1), (18814, .z2), (35070, .z2), (35197, .z2), (35451, .z2), (35959, .z1), (39007, .z1), (43071, .z2), (67963, .z2), (133495, .z1), (262654, .z1), (263035, .z2), (263543, .z1), (264559, .z1), (266591, .z2), (270655, .z1), (295039, .z1)], [(6590, .z1), (6971, .z2), (7479, .z1), (38975, .z2), (266559, .z1), (526655, .z2)], [(3066, .z1), (7511, .z2), (10686, .z1), (11067, .z2), (11575, .z2), (14623, .z1), (18814, .z2), (35070, .z2), (35197, .z2), (35451, .z2), (43071, .z2), (67963, .z2), (133495, .z2), (263543, .z2), (264559, .z2), (266591, .z2), (270655, .z2), (526687, .z2)], [(5114, .z2), (5622, .z2), (6003, .z1), (6638, .z2), (7019, .z1), (7527, .z1), (12734, .z2), (13115, .z1), (14639, .z1), (20862, .z1), (37118, .z1), (37245, .z1), (37499, .z1), (38007, .z1), (39023, .z1), (45119, .z1), (70011, .z1), (266607, .z1), (524798, .z1), (525179, .z2), (526703, .z2), (557183, .z1)], [(3066, .z2), (6622, .z1), (7003, .z2), (7511, .z2), (11575, .z2), (14623, .z2), (18814, .z1), (35070, .z1), (35197, .z1), (35451, .z1), (39007, .z2), (67963, .z1), (133495, .z1), (263543, .z1), (264559, .z1), (266591, .z2), (270655, .z2), (1050943, .z2)], [(10718, .z1), (11099, .z2), (11607, .z1), (43103, .z2), (270687, .z1), (1050975, .z2)], [(9210, .z2), (9718, .z2), (10099, .z1), (10734, .z2), (11115, .z1), (11623, .z1), (12766, .z2), (13147, .z1), (14671, .z1), (24958, .z1), (41214, .z1), (41341, .z1), (41595, .z1), (42103, .z1), (43119, .z1), (45151, .z1), (74107, .z1), (270703, .z1), (1049086, .z1), (1049467, .z2), (1050991, .z2), (1081471, .z1)], [(6646, .z1), (7027, .z2), (14647, .z1), (39031, .z2), (266615, .z1), (526711, .z2)], [(10742, .z1), (11123, .z2), (14679, .z1), (43127, .z2), (270711, .z1), (1050999, .z2)], [(5114, .z2), (7527, .z1), (12734, .z2), (13115, .z1), (13623, .z1), (14639, .z2), (20862, .z1), (37118, .z1), (37245, .z1), (37499, .z1), (45119, .z1), (70011, .z1), (135543, .z1), (266607, .z2), (525687, .z1), (526703, .z2), (528735, .z2), (532799, .z1)], [(5114, .z2), (6638, .z1), (7019, .z2), (7527, .z2), (13623, .z2), (14639, .z2), (20862, .z1), (37118, .z1), (37245, .z1), (37499, .z1), (39023, .z2), (70011, .z1), (135543, .z1), (525687, .z1), (526703, .z1), (528735, .z2), (532799, .z2), (1052991, .z2)], [(9210, .z1), (9718, .z1), (10099, .z2), (10734, .z2), (11115, .z1), (12766, .z2), (13147, .z1), (13655, .z1), (14671, .z2), (24958, .z2), (41214, .z2), (41341, .z2), (41595, .z2), (42103, .z2), (43119, .z1), (45151, .z1), (74107, .z2), (532831, .z1), (1049086, .z2), (1049467, .z1), (1053023, .z2), (1081471, .z2)], [(12782, .z1), (13163, .z2), (13671, .z1), (45167, .z2), (532847, .z1), (1053039, .z2)], [(12790, .z1), (13171, .z2), (14695, .z1), (45175, .z2), (532855, .z1), (1053047, .z2)], [(9210, .z2), (11623, .z1), (12766, .z2), (13147, .z1), (13655, .z1), (14671, .z2), (24958, .z1), (41214, .z1), (41341, .z1), (41595, .z1), (45151, .z1), (74107, .z1), (139639, .z1), (270703, .z2), (1049975, .z1), (1050991, .z2), (1053023, .z2), (1057087, .z1)], [(3774, .z1), (3901, .z2), (7711, .z1), (68671, .z2), (133695, .z1), (263743, .z2)], [(3806, .z1), (3933, .z2), (11807, .z1), (68703, .z2), (133727, .z1), (263775, .z2)], [(2044, .z1), (3822, .z2), (3949, .z1), (5854, .z2), (5981, .z1), (7759, .z2), (9918, .z1), (10045, .z2), (11823, .z1), (18046, .z2), (34429, .z1), (66814, .z2), (66941, .z1), (67195, .z1), (68719, .z1), (70751, .z1), (74815, .z2), (131838, .z1), (131965, .z2), (132727, .z2), (133743, .z2), (135775, .z2), (139839, .z1), (196735, .z1), (263791, .z2)], [(5822, .z1), (5949, .z2), (7727, .z1), (70719, .z2), (135743, .z1), (525887, .z2)], [(2044, .z2), (3822, .z2), (3949, .z1), (5854, .z2), (5981, .z1), (7759, .z1), (9918, .z2), (10045, .z1), (13855, .z1), (18046, .z1), (34429, .z2), (66814, .z1), (66941, .z2), (67195, .z2), (68719, .z1), (70751, .z1), (74815, .z1), (131838, .z2), (131965, .z1), (132727, .z1), (133743, .z2), (135775, .z2), (139839, .z2), (196735, .z2), (525919, .z2)], [(5870, .z1), (5997, .z2), (13871, .z1), (70767, .z2), (135791, .z1), (525935, .z2)], [(2044, .z1), (3822, .z1), (3949, .z2), (5854, .z2), (5981, .z1), (9918, .z2), (10045, .z1), (11823, .z1), (13855, .z2), (18046, .z2), (34429, .z1), (66814, .z2), (66941, .z1), (67195, .z1), (68719, .z2), (70751, .z1), (74815, .z1), (131838, .z1), (131965, .z2), (132727, .z2), (133743, .z1), (135775, .z2), (139839, .z2), (196735, .z1), (1050175, .z2)], [(9950, .z1), (10077, .z2), (11855, .z1), (74847, .z2), (139871, .z1), (1050207, .z2)], [(9966, .z1), (10093, .z2), (13903, .z1), (74863, .z2), (139887, .z1), (1050223, .z2)], [(2037, .z1), (6863, .z2), (9149, .z1), (9911, .z2), (10927, .z2), (12959, .z1), (17150, .z2), (19055, .z2), (21087, .z1), (25151, .z1), (33533, .z1), (66045, .z1), (66299, .z1), (66807, .z1), (73919, .z1), (131831, .z1), (262895, .z1), (525023, .z2)], [(2038, .z1), (6991, .z2), (9150, .z1), (10039, .z2), (11055, .z2), (13087, .z1), (17278, .z2), (33661, .z1), (35439, .z2), (37471, .z1), (41535, .z1), (66046, .z1), (66427, .z1), (66935, .z1), (74047, .z1), (131959, .z1), (263023, .z1), (525151, .z2)], [(66302, .z1), (66429, .z2), (67191, .z1), (68207, .z2), (70239, .z1), (74303, .z2)], [(2044, .z2), (7759, .z1), (9918, .z2), (10045, .z1), (11823, .z1), (13855, .z2), (18046, .z1), (34429, .z2), (66814, .z1), (66941, .z2), (67195, .z2), (74815, .z1), (132727, .z2), (133743, .z2), (135775, .z1), (139839, .z1), (263791, .z2), (525919, .z1)], [(3068, .z1), (3830, .z2), (3957, .z1), (6878, .z2), (7005, .z1), (7767, .z2), (10942, .z1), (11069, .z2), (11831, .z1), (19070, .z2), (35453, .z1), (67838, .z2), (67965, .z1), (68219, .z1), (68727, .z1), (71775, .z1), (75839, .z2), (133751, .z1), (262910, .z2), (263037, .z1), (263799, .z2), (327807, .z2)], [(5116, .z1), (5878, .z2), (6005, .z1), (6894, .z2), (7021, .z1), (7783, .z2), (12990, .z1), (13117, .z2), (13879, .z1), (21118, .z2), (37501, .z1), (69886, .z2), (70013, .z1), (70267, .z1), (70775, .z1), (71791, .z1), (77887, .z2), (135799, .z1), (525054, .z2), (525181, .z1), (525943, .z2), (589951, .z2)], [(9212, .z1), (9974, .z2), (10101, .z1), (10990, .z2), (11117, .z1), (11879, .z2), (13022, .z1), (13149, .z2), (13911, .z1), (25214, .z2), (41597, .z1), (73982, .z2), (74109, .z1), (74363, .z1), (74871, .z1), (75887, .z1), (77919, .z2), (139895, .z1), (1049342, .z2), (1049469, .z1), (1050231, .z2), (1114239, .z2)], [(3068, .z1), (3830, .z2), (3957, .z1), (6878, .z2), (7005, .z1), (7767, .z2), (10942, .z1), (11069, .z2), (11831, .z1), (19070, .z2), (35453, .z1), (67838, .z2), (67965, .z1), (68219, .z1), (68727, .z1), (71775, .z1), (75839, .z2), (133751, .z1), (262910, .z1), (263037, .z2), (263799, .z1), (264815, .z1), (266847, .z2), (270911, .z1), (327807, .z1)], [(6846, .z1), (6973, .z2), (7735, .z1), (71743, .z2), (266815, .z1), (526911, .z2)], [(3068, .z1), (7767, .z2), (10942, .z1), (11069, .z2), (11831, .z2), (14879, .z1), (19070, .z2), (35453, .z1), (67838, .z2), (67965, .z1), (68219, .z1), (75839, .z2), (133751, .z2), (263799, .z2), (264815, .z2), (266847, .z2), (270911, .z2), (526943, .z2)], [(5116, .z2), (5878, .z2), (6005, .z1), (6894, .z2), (7021, .z1), (7783, .z1), (12990, .z2), (13117, .z1), (14895, .z1), (21118, .z1), (37501, .z2), (69886, .z1), (70013, .z2), (70267, .z2), (70775, .z1), (71791, .z1), (77887, .z1), (266863, .z1), (525054, .z1), (525181, .z2), (526959, .z2), (589951, .z1)], [(3068, .z2), (6878, .z1), (7005, .z2), (7767, .z2), (11831, .z2), (14879, .z2), (19070, .z1), (35453, .z2), (67838, .z1), (67965, .z2), (68219, .z2), (71775, .z2), (133751, .z1), (263799, .z1), (264815, .z1), (266847, .z2), (270911, .z2), (1051199, .z2)], [(10974, .z1), (11101, .z2), (11863, .z1), (75871, .z2), (270943, .z1), (1051231, .z2)], [(9212, .z2), (9974, .z2), (10101, .z1), (10990, .z2), (11117, .z1), (11879, .z1), (13022, .z2), (13149, .z1), (14927, .z1), (25214, .z1), (41597, .z2), (73982, .z1), (74109, .z2), (74363, .z2), (74871, .z1), (75887, .z1), (77919, .z1), (270959, .z1), (1049342, .z1), (1049469, .z2), (1051247, .z2), (1114239, .z1)], [(6902, .z1), (7029, .z2), (14903, .z1), (71799, .z2), (266871, .z1), (526967, .z2)], [(10998, .z1), (11125, .z2), (14935, .z1), (75895, .z2), (270967, .z1), (1051255, .z2)], [(5116, .z2), (7783, .z1), (12990, .z2), (13117, .z1), (13879, .z1), (14895, .z2), (21118, .z1), (37501, .z2), (69886, .z1), (70013, .z2), (70267, .z2), (77887, .z1), (135799, .z1), (266863, .z2), (525943, .z1), (526959, .z2), (528991, .z2), (533055, .z1)], [(5116, .z2), (6894, .z1), (7021, .z2), (7783, .z2), (13879, .z2), (14895, .z2), (21118, .z1), (37501, .z2), (69886, .z1), (70013, .z2), (70267, .z2), (71791, .z2), (135799, .z1), (525943, .z1), (526959, .z1), (528991, .z2), (533055, .z2), (1053247, .z2)], [(9212, .z1), (9974, .z1), (10101, .z2), (10990, .z2), (11117, .z1), (13022, .z2), (13149, .z1), (13911, .z1), (14927, .z2), (25214, .z2), (41597, .z1), (73982, .z2), (74109, .z1), (74363, .z1), (74871, .z2), (75887, .z1), (77919, .z1), (533087, .z1), (1049342, .z2), (1049469, .z1), (1053279, .z2), (1114239, .z2)], [(13038, .z1), (13165, .z2), (13927, .z1), (77935, .z2), (533103, .z1), (1053295, .z2)], [(13046, .z1), (13173, .z2), (14951, .z1), (77943, .z2), (533111, .z1), (1053303, .z2)], [(9212, .z2), (11879, .z1), (13022, .z2), (13149, .z1), (13911, .z1), (14927, .z2), (25214, .z1), (41597, .z2), (73982, .z1), (74109, .z2), (74363, .z2), (77919, .z1), (139895, .z1), (270959, .z2), (1050231, .z1), (1051247, .z2), (1053279, .z2), (1057343, .z1)], [(3565, .z2), (3819, .z1), (5597, .z2), (5851, .z1), (11439, .z2), (13471, .z2), (17662, .z2), (17789, .z1), (18043, .z2), (19567, .z2), (25663, .z1), (131581, .z2), (131835, .z1), (132343, .z2), (135391, .z1), (139455, .z1), (263407, .z1), (525535, .z1)], [(3573, .z2), (3827, .z1), (6621, .z2), (6875, .z1), (11447, .z2), (14495, .z2), (18686, .z2), (18813, .z1), (19067, .z2), (19575, .z2), (26687, .z1), (133367, .z2), (262653, .z2), (262907, .z1), (264431, .z1), (266463, .z1), (270527, .z1), (526559, .z1)], [(5113, .z2), (7399, .z1), (12733, .z2), (12987, .z1), (13495, .z1), (14511, .z2), (20734, .z1), (21623, .z1), (22639, .z2), (28735, .z2), (37117, .z2), (69883, .z1), (135415, .z1), (266479, .z2), (524797, .z1), (525051, .z2), (525559, .z2), (526575, .z1), (540799, .z2)], [(9209, .z2), (11495, .z1), (12765, .z2), (13019, .z1), (13527, .z1), (14543, .z2), (24830, .z1), (25719, .z1), (26735, .z2), (28767, .z2), (41213, .z2), (73979, .z1), (139511, .z1), (270575, .z2), (1049085, .z1), (1049339, .z2), (1049847, .z2), (1050863, .z1), (1065087, .z2)], [(3566, .z2), (3947, .z1), (5598, .z2), (5979, .z1), (11567, .z2), (13599, .z2), (34046, .z2), (34173, .z1), (34427, .z2), (35951, .z2), (42047, .z1), (131582, .z2), (131963, .z1), (132471, .z2), (135519, .z1), (139583, .z1), (263535, .z1), (525663, .z1)], [(3574, .z2), (3955, .z1), (6622, .z2), (7003, .z1), (11575, .z2), (14623, .z2), (35070, .z2), (35197, .z1), (35451, .z2), (35959, .z2), (43071, .z1), (133495, .z2), (262654, .z2), (263035, .z1), (264559, .z1), (266591, .z1), (270655, .z1), (526687, .z1)], [(5114, .z2), (7527, .z1), (12734, .z2), (13115, .z1), (13623, .z1), (14639, .z2), (20862, .z1), (37245, .z2), (38007, .z1), (39023, .z2), (45119, .z2), (70011, .z1), (135543, .z1), (266607, .z2), (524798, .z1), (525179, .z2), (525687, .z2), (526703, .z1), (557183, .z2)], [(9210, .z2), (11623, .z1), (12766, .z2), (13147, .z1), (13655, .z1), (14671, .z2), (24958, .z1), (41341, .z2), (42103, .z1), (43119, .z2), (45151, .z2), (74107, .z1), (139639, .z1), (270703, .z2), (1049086, .z1), (1049467, .z2), (1049975, .z2), (1050991, .z1), (1081471, .z2)], [(3822, .z2), (3949, .z1), (5854, .z2), (5981, .z1), (11823, .z2), (13855, .z2), (66814, .z2), (66941, .z1), (67195, .z2), (68719, .z2), (74815, .z1), (131838, .z2), (131965, .z1), (132727, .z2), (135775, .z1), (139839, .z1), (263791, .z1), (525919, .z1)], [(3830, .z2), (3957, .z1), (6878, .z2), (7005, .z1), (11831, .z2), (14879, .z2), (67838, .z2), (67965, .z1), (68219, .z2), (68727, .z2), (75839, .z1), (133751, .z2), (262910, .z2), (263037, .z1), (264815, .z1), (266847, .z1), (270911, .z1), (526943, .z1)], [(5116, .z2), (7783, .z1), (12990, .z2), (13117, .z1), (13879, .z1), (14895, .z2), (21118, .z1), (37501, .z2), (70267, .z1), (70775, .z1), (71791, .z2), (77887, .z2), (135799, .z1), (266863, .z2), (525054, .z1), (525181, .z2), (525943, .z2), (526959, .z1), (589951, .z2)], [(9212, .z2), (11879, .z1), (13022, .z2), (13149, .z1), (13911, .z1), (14927, .z2), (25214, .z1), (41597, .z2), (74363, .z1), (74871, .z1), (75887, .z2), (77919, .z2), (139895, .z1), (270959, .z2), (1049342, .z1), (1049469, .z2), (1050231, .z2), (1051247, .z1), (1114239, .z2)], [(3580, .z1), (3834, .z2), (3961, .z1), (7390, .z2), (7517, .z1), (7771, .z2), (11454, .z1), (11581, .z2), (11835, .z1), (19582, .z2), (35965, .z1), (68731, .z2), (133374, .z1), (133501, .z2), (133755, .z1), (263422, .z2), (263549, .z1), (263803, .z2)], [(5628, .z1), (5882, .z2), (6009, .z1), (7406, .z2), (7533, .z1), (7787, .z2), (13502, .z1), (13629, .z2), (13883, .z1), (21630, .z2), (38013, .z1), (70779, .z2), (135422, .z1), (135549, .z2), (135803, .z1), (525566, .z2), (525693, .z1), (525947, .z2)], [(9724, .z1), (9978, .z2), (10105, .z1), (11502, .z2), (11629, .z1), (11883, .z2), (13534, .z1), (13661, .z2), (13915, .z1), (25726, .z2), (42109, .z1), (74875, .z2), (139518, .z1), (139645, .z2), (139899, .z1), (1049854, .z2), (1049981, .z1), (1050235, .z2)]]
def V4_2 : List MVec := [[(6652, .z1), (6906, .z2), (7033, .z1), (7414, .z2), (7541, .z1), (7795, .z2), (14526, .z1), (14653, .z2), (14907, .z1), (22654, .z2), (39037, .z1), (71803, .z2), (266494, .z1), (266621, .z2), (266875, .z1), (526590, .z2), (526717, .z1), (526971, .z2)], [(10748, .z1), (11002, .z2), (11129, .z1), (11510, .z2), (11637, .z1), (11891, .z2), (14558, .z1), (14685, .z2), (14939, .z1), (26750, .z2), (43133, .z1), (75899, .z2), (270590, .z1), (270717, .z2), (270971, .z1), (1050878, .z2), (1051005, .z1), (1051259, .z2)], [(12796, .z1), (13050, .z2), (13177, .z1), (13558, .z2), (13685, .z1), (13939, .z2), (14574, .z1), (14701, .z2), (14955, .z1), (28798, .z2), (45181, .z1), (77947, .z2), (532734, .z1), (532861, .z2), (533115, .z1), (1052926, .z2), (1053053, .z1), (1053307, .z2)], [(3563, .z1), (5595, .z2), (9659, .z1), (17787, .z2), (34043, .z1), (131579, .z2)], [(3571, .z1), (6619, .z2), (10683, .z1), (18811, .z2), (35067, .z1), (262651, .z2)], [(5619, .z1), (6635, .z2), (12731, .z1), (20859, .z2), (37115, .z1), (524795, .z2)], [(9715, .z1), (10731, .z2), (12763, .z1), (24955, .z2), (41211, .z1), (1049083, .z2)], [(3565, .z1), (5851, .z2), (9661, .z2), (9915, .z2), (11439, .z2), (13471, .z2), (17662, .z2), (17789, .z2), (19567, .z2), (25663, .z1), (34045, .z2), (66811, .z2), (131835, .z2), (132343, .z2), (135391, .z1), (139455, .z1), (263407, .z1), (525535, .z1)], [(3573, .z1), (6875, .z2), (10685, .z2), (10939, .z2), (11447, .z2), (14495, .z2), (18686, .z2), (18813, .z2), (19575, .z2), (26687, .z1), (35069, .z2), (67835, .z2), (133367, .z2), (262907, .z2), (264431, .z1), (266463, .z1), (270527, .z1), (526559, .z1)], [(5113, .z2), (5621, .z2), (5875, .z2), (6637, .z1), (6891, .z1), (7399, .z1), (12733, .z1), (13495, .z1), (14511, .z2), (20734, .z1), (20861, .z1), (21115, .z1), (21623, .z1), (22639, .z2), (28735, .z2), (37117, .z1), (135415, .z1), (266479, .z2), (524797, .z2), (525559, .z2), (526575, .z1), (540799, .z2)], [(9209, .z2), (9717, .z2), (9971, .z2), (10733, .z1), (10987, .z1), (11495, .z1), (12765, .z1), (13527, .z1), (14543, .z2), (24830, .z1), (24957, .z1), (25211, .z1), (25719, .z1), (26735, .z2), (28767, .z2), (41213, .z1), (139511, .z1), (270575, .z2), (1049085, .z2), (1049847, .z2), (1050863, .z1), (1065087, .z2)], [(3577, .z1), (7387, .z2), (11451, .z1), (19579, .z2), (133371, .z1), (263419, .z2)], [(5625, .z1), (7403, .z2), (13499, .z1), (21627, .z2), (135419, .z1), (525563, .z2)], [(9721, .z1), (11499, .z2), (13531, .z1), (25723, .z2), (139515, .z1), (1049851, .z2)], [(6649, .z1), (7411, .z2), (14523, .z1), (22651, .z2), (266491, .z1), (526587, .z2)], [(10745, .z1), (11507, .z2), (14555, .z1), (26747, .z2), (270587, .z1), (1050875, .z2)], [(12793, .z1), (13555, .z2), (14571, .z1), (28795, .z2), (532731, .z1), (1052923, .z2)], [(3566, .z1), (5979, .z2), (9662, .z2), (10043, .z2), (11567, .z2), (13599, .z2), (17790, .z1), (34046, .z1), (34173, .z1), (35951, .z2), (42047, .z1), (66939, .z2), (131963, .z2), (132471, .z2), (135519, .z1), (139583, .z1), (263535, .z1), (525663, .z1)], [(3574, .z1), (7003, .z2), (10686, .z2), (11067, .z2), (11575, .z2), (14623, .z2), (18814, .z1), (35070, .z1), (35197, .z1), (35959, .z2), (43071, .z1), (67963, .z2), (133495, .z2), (263035, .z2), (264559, .z1), (266591, .z1), (270655, .z1), (526687, .z1)], [(5114, .z2), (5622, .z2), (6003, .z2), (6638, .z1), (7019, .z1), (7527, .z1), (12734, .z1), (13623, .z1), (14639, .z2), (20862, .z2), (37118, .z2), (37245, .z2), (37499, .z1), (38007, .z1), (39023, .z2), (45119, .z2), (135543, .z1), (266607, .z2), (524798, .z2), (525687, .z2), (526703, .z1), (557183, .z2)], [(9210, .z2), (9718, .z2), (10099, .z2), (10734, .z1), (11115, .z1), (11623, .z1), (12766, .z1), (13655, .z1), (14671, .z2), (24958, .z2), (41214, .z2), (41341, .z2), (41595, .z1), (42103, .z1), (43119, .z2), (45151, .z2), (139639, .z1), (270703, .z2), (1049086, .z2), (1049975, .z2), (1050991, .z1), (1081471, .z2)], [(3578, .z1), (7515, .z2), (11579, .z1), (35963, .z2), (133499, .z1), (263547, .z2)], [(5626, .z1), (7531, .z2), (13627, .z1), (38011, .z2), (135547, .z1), (525691, .z2)], [(9722, .z1), (11627, .z2), (13659, .z1), (42107, .z2), (139643, .z1), (1049979, .z2)], [(6650, .z1), (7539, .z2), (14651, .z1), (39035, .z2), (266619, .z1), (526715, .z2)], [(10746, .z1), (11635, .z2), (14683, .z1), (43131, .z2), (270715, .z1), (1051003, .z2)], [(12794, .z1), (13683, .z2), (14699, .z1), (45179, .z2), (532859, .z1), (1053051, .z2)], [(132350, .z1), (132477, .z2), (132731, .z1), (134255, .z2), (136287, .z1), (140351, .z2)], [(3580, .z1), (3834, .z2), (3961, .z1), (7390, .z2), (7517, .z1), (7771, .z2), (11454, .z1), (11581, .z2), (11835, .z1), (19582, .z2), (35965, .z1), (68731, .z2), (133374, .z2), (133501, .z1), (133755, .z2), (134263, .z2), (137311, .z1), (141375, .z2), (263422, .z2), (263549, .z1), (263803, .z2), (393343, .z2)], [(5628, .z1), (5882, .z2), (6009, .z1), (7406, .z2), (7533, .z1), (7787, .z2), (13502, .z1), (13629, .z2), (13883, .z1), (21630, .z2), (38013, .z1), (70779, .z2), (135422, .z2), (135549, .z1), (135803, .z2), (136311, .z2), (137327, .z1), (143423, .z2), (525566, .z2), (525693, .z1), (525947, .z2), (655487, .z2)], [(9724, .z1), (9978, .z2), (10105, .z1), (11502, .z2), (11629, .z1), (11883, .z2), (13534, .z1), (13661, .z2), (13915, .z1), (25726, .z2), (42109, .z1), (74875, .z2), (139518, .z2), (139645, .z1), (139899, .z2), (140407, .z2), (141423, .z1), (143455, .z2), (1049854, .z2), (1049981, .z1), (1050235, .z2), (1179775, .z2)], [(3580, .z1), (3834, .z2), (3961, .z1), (7390, .z2), (7517, .z1), (7771, .z2), (11454, .z1), (11581, .z2), (11835, .z1), (19582, .z2), (35965, .z1), (68731, .z2), (133374, .z2), (133501, .z1), (133755, .z2), (134263, .z2), (137311, .z1), (141375, .z2), (263422, .z1), (263549, .z2), (263803, .z1), (265327, .z1), (267359, .z2), (271423, .z1), (393343, .z1)], [(7358, .z1), (7485, .z2), (7739, .z1), (137279, .z2), (267327, .z1), (527423, .z2)], [(3834, .z1), (3961, .z2), (7390, .z1), (7517, .z2), (11835, .z1), (15391, .z1), (68731, .z2), (133374, .z1), (133501, .z2), (133755, .z2), (134263, .z2), (141375, .z2), (263422, .z1), (263549, .z2), (265327, .z2), (267359, .z2), (271423, .z2), (527455, .z2)], [(5628, .z1), (7787, .z2), (13502, .z1), (13629, .z2), (13883, .z2), (15407, .z1), (21630, .z2), (38013, .z1), (70779, .z1), (135803, .z1), (136311, .z1), (137327, .z1), (143423, .z1), (267375, .z1), (525566, .z2), (525693, .z1), (525947, .z1), (527471, .z2), (655487, .z1)], [(3834, .z2), (3961, .z1), (7771, .z1), (11454, .z1), (11581, .z2), (15391, .z2), (68731, .z1), (133374, .z2), (133501, .z1), (133755, .z1), (134263, .z1), (137311, .z2), (263422, .z2), (263549, .z1), (265327, .z1), (267359, .z2), (271423, .z2), (1051711, .z2)], [(11486, .z1), (11613, .z2), (11867, .z1), (141407, .z2), (271455, .z1), (1051743, .z2)], [(9724, .z1), (11883, .z2), (13534, .z1), (13661, .z2), (13915, .z2), (15439, .z1), (25726, .z2), (42109, .z1), (74875, .z1), (139899, .z1), (140407, .z1), (141423, .z1), (143455, .z1), (271471, .z1), (1049854, .z2), (1049981, .z1), (1050235, .z1), (1051759, .z2), (1179775, .z1)], [(6652, .z2), (6906, .z2), (7033, .z1), (7414, .z2), (7541, .z1), (7795, .z1), (14526, .z2), (14653, .z1), (15415, .z1), (22654, .z1), (39037, .z2), (137335, .z2), (266494, .z2), (266621, .z1), (267383, .z1), (526590, .z1), (526717, .z2), (527479, .z2)], [(10748, .z2), (11002, .z2), (11129, .z1), (11510, .z2), (11637, .z1), (11891, .z1), (14558, .z2), (14685, .z1), (15447, .z1), (26750, .z1), (43133, .z2), (141431, .z2), (270590, .z2), (270717, .z1), (271479, .z1), (1050878, .z1), (1051005, .z2), (1051767, .z2)], [(5882, .z2), (6009, .z1), (7406, .z2), (7533, .z1), (13883, .z2), (15407, .z2), (70779, .z1), (135422, .z2), (135549, .z1), (135803, .z1), (136311, .z1), (143423, .z1), (267375, .z2), (525566, .z2), (525693, .z1), (527471, .z2), (529503, .z2), (533567, .z1)], [(5882, .z2), (6009, .z1), (7787, .z1), (13502, .z1), (13629, .z2), (15407, .z2), (70779, .z1), (135422, .z2), (135549, .z1), (135803, .z1), (136311, .z1), (137327, .z2), (525566, .z2), (525693, .z1), (527471, .z1), (529503, .z2), (533567, .z2), (1053759, .z2)], [(9724, .z2), (11502, .z1), (11629, .z2), (11883, .z2), (13915, .z2), (15439, .z2), (25726, .z1), (42109, .z2), (74875, .z2), (139899, .z2), (140407, .z2), (141423, .z1), (143455, .z1), (533599, .z1), (1049854, .z1), (1049981, .z2), (1050235, .z2), (1053791, .z2), (1179775, .z2)], [(13550, .z1), (13677, .z2), (13931, .z1), (143471, .z2), (533615, .z1), (1053807, .z2)], [(12796, .z2), (13050, .z2), (13177, .z1), (13558, .z2), (13685, .z1), (13939, .z1), (14574, .z2), (14701, .z1), (15463, .z1), (28798, .z1), (45181, .z2), (143479, .z2), (532734, .z2), (532861, .z1), (533623, .z1), (1052926, .z1), (1053053, .z2), (1053815, .z2)], [(9978, .z2), (10105, .z1), (11502, .z2), (11629, .z1), (13915, .z2), (15439, .z2), (74875, .z1), (139518, .z2), (139645, .z1), (139899, .z1), (140407, .z1), (143455, .z1), (271471, .z2), (1049854, .z2), (1049981, .z1), (1051759, .z2), (1053791, .z2), (1057855, .z1)], [(7418, .z1), (7545, .z2), (15419, .z1), (137339, .z2), (267387, .z1), (527483, .z2)], [(11514, .z1), (11641, .z2), (15451, .z1), (141435, .z2), (271483, .z1), (1051771, .z2)], [(13562, .z1), (13689, .z2), (15467, .z1), (143483, .z2), (533627, .z1), (1053819, .z2)], [(264446, .z1), (264573, .z2), (264827, .z1), (265335, .z2), (268383, .z1), (272447, .z2)], [(6652, .z2), (7795, .z1), (14526, .z2), (14653, .z1), (14907, .z1), (15415, .z2), (22654, .z1), (39037, .z2), (71803, .z2), (137335, .z1), (266875, .z2), (267383, .z1), (268399, .z1), (274495, .z2), (526590, .z1), (526717, .z2), (526971, .z2), (527479, .z1), (786559, .z2)], [(10748, .z2), (11891, .z1), (14558, .z2), (14685, .z1), (14939, .z1), (15447, .z2), (26750, .z1), (43133, .z2), (75899, .z2), (141431, .z1), (270971, .z2), (271479, .z1), (272495, .z1), (274527, .z2), (1050878, .z1), (1051005, .z2), (1051259, .z2), (1051767, .z1), (1310847, .z2)], [(6906, .z2), (7033, .z1), (7414, .z2), (7541, .z1), (14907, .z2), (15415, .z2), (71803, .z1), (137335, .z1), (266494, .z2), (266621, .z1), (266875, .z1), (268399, .z2), (274495, .z1), (526590, .z2), (526717, .z1), (527479, .z2), (530527, .z2), (534591, .z1)], [(6652, .z1), (7414, .z1), (7541, .z2), (14526, .z2), (14653, .z1), (15415, .z1), (22654, .z2), (39037, .z1), (71803, .z1), (137335, .z1), (266875, .z1), (268399, .z2), (526590, .z1), (526717, .z2), (527479, .z2), (530527, .z2), (534591, .z2), (1054783, .z2)], [(10748, .z2), (11510, .z1), (11637, .z2), (11891, .z2), (14939, .z2), (15447, .z2), (26750, .z1), (43133, .z2), (75899, .z2), (270971, .z2), (271479, .z2), (272495, .z1), (274527, .z1), (534623, .z1), (1050878, .z1), (1051005, .z2), (1051259, .z2), (1054815, .z2), (1310847, .z2)], [(12796, .z1), (13050, .z1), (13177, .z2), (13558, .z2), (13685, .z1), (14574, .z2), (14701, .z1), (14955, .z1), (15463, .z2), (28798, .z2), (45181, .z1), (274543, .z2), (532734, .z1), (532861, .z2), (534639, .z1), (1052926, .z2), (1053053, .z1), (1054831, .z2)], [(14582, .z1), (14709, .z2), (14963, .z1), (274551, .z2), (534647, .z1), (1054839, .z2)], [(11002, .z2), (11129, .z1), (11510, .z2), (11637, .z1), (14939, .z2), (15447, .z2), (75899, .z1), (141431, .z1), (270590, .z2), (270717, .z1), (270971, .z1), (272495, .z2), (274527, .z1), (1050878, .z2), (1051005, .z1), (1051767, .z2), (1054815, .z2), (1058879, .z1)], [(14586, .z1), (14713, .z2), (15475, .z1), (274555, .z2), (534651, .z1), (1054843, .z2)], [(528638, .z1), (528765, .z2), (529019, .z1), (529527, .z2), (530543, .z1), (536639, .z2)], [(12796, .z2), (13939, .z1), (14574, .z2), (14701, .z1), (14955, .z1), (15463, .z2), (28798, .z1), (45181, .z2), (77947, .z2), (143479, .z1), (533115, .z2), (533623, .z1), (534639, .z1), (536671, .z2), (1052926, .z1), (1053053, .z2), (1053307, .z2), (1053815, .z1), (1572991, .z2)], [(12796, .z1), (13558, .z1), (13685, .z2), (14574, .z2), (14701, .z1), (15463, .z1), (28798, .z2), (45181, .z1), (77947, .z1), (143479, .z1), (274543, .z2), (533115, .z1), (536671, .z1), (1052926, .z1), (1053053, .z2), (1053815, .z2), (1054831, .z1), (1060927, .z1)], [(1057022, .z1), (1057149, .z2), (1057403, .z1), (1057911, .z2), (1058927, .z1), (1060959, .z2)], [(3821, .z1), (5853, .z2), (9917, .z1), (18045, .z2), (66813, .z1), (131837, .z2)], [(3829, .z1), (6877, .z2), (10941, .z1), (19069, .z2), (67837, .z1), (262909, .z2)], [(5877, .z1), (6893, .z2), (12989, .z1), (21117, .z2), (69885, .z1), (525053, .z2)], [(9973, .z1), (10989, .z2), (13021, .z1), (25213, .z2), (73981, .z1), (1049341, .z2)], [(3833, .z1), (7389, .z2), (11453, .z1), (19581, .z2), (133373, .z1), (263421, .z2)], [(5881, .z1), (7405, .z2), (13501, .z1), (21629, .z2), (135421, .z1), (525565, .z2)], [(9977, .z1), (11501, .z2), (13533, .z1), (25725, .z2), (139517, .z1), (1049853, .z2)], [(6905, .z1), (7413, .z2), (14525, .z1), (22653, .z2), (266493, .z1), (526589, .z2)], [(11001, .z1), (11509, .z2), (14557, .z1), (26749, .z2), (270589, .z1), (1050877, .z2)], [(13049, .z1), (13557, .z2), (14573, .z1), (28797, .z2), (532733, .z1), (1052925, .z2)], [(2044, .z2), (3822, .z1), (5981, .z2), (7759, .z1), (9918, .z1), (13855, .z1), (18046, .z2), (66814, .z1), (70751, .z2), (131965, .z2), (132727, .z1), (133743, .z2), (135775, .z2), (139839, .z2), (196735, .z1), (525919, .z2)], [(3068, .z1), (3957, .z1), (6878, .z2), (7767, .z2), (11069, .z1), (14879, .z2), (35453, .z2), (67838, .z2), (67965, .z2), (68219, .z2), (68727, .z1), (75839, .z1), (262910, .z2), (263799, .z2), (264815, .z1), (266847, .z1), (270911, .z1), (526943, .z1)], [(5878, .z1), (7021, .z2), (12990, .z2), (13117, .z2), (13879, .z2), (14895, .z2), (21118, .z1), (37501, .z1), (70013, .z1), (70267, .z1), (71791, .z2), (77887, .z2), (135799, .z2), (266863, .z2), (525054, .z1), (525181, .z1), (525943, .z1), (526959, .z1), (589951, .z2)], [(9974, .z1), (11117, .z2), (13022, .z2), (13149, .z2), (13911, .z2), (14927, .z2), (25214, .z1), (41597, .z1), (74109, .z1), (74363, .z1), (75887, .z2), (77919, .z2), (139895, .z2), (270959, .z2), (1049342, .z1), (1049469, .z1), (1050231, .z1), (1051247, .z1), (1114239, .z2)], [(3580, .z1), (3961, .z1), (7390, .z2), (7771, .z2), (11581, .z1), (15391, .z2), (35965, .z2), (133374, .z2), (133501, .z2), (133755, .z2), (134263, .z1), (141375, .z1), (263422, .z2), (263803, .z2), (265327, .z1), (267359, .z1), (271423, .z1), (527455, .z1)], [(5882, .z1), (7533, .z2), (13502, .z2), (13629, .z2), (13883, .z2), (15407, .z2), (21630, .z1), (38013, .z1), (70779, .z1), (135549, .z1), (136311, .z2), (137327, .z2), (143423, .z2), (267375, .z2), (525566, .z1), (525693, .z1), (525947, .z1), (527471, .z1), (655487, .z2)], [(9978, .z1), (11629, .z2), (13534, .z2), (13661, .z2), (13915, .z2), (15439, .z2), (25726, .z1), (42109, .z1), (74875, .z1), (139645, .z1), (140407, .z2), (141423, .z2), (143455, .z2), (271471, .z2), (1049854, .z1), (1049981, .z1), (1050235, .z1), (1051759, .z1), (1179775, .z2)]]
def V4_3 : List MVec := [[(6652, .z2), (6906, .z2), (7033, .z2), (7414, .z1), (7541, .z1), (7795, .z1), (14526, .z1), (14907, .z1), (15415, .z2), (22654, .z2), (71803, .z2), (137335, .z1), (266494, .z1), (266875, .z1), (267383, .z2), (526590, .z2), (526971, .z2), (527479, .z1)], [(10748, .z2), (11002, .z2), (11129, .z2), (11510, .z1), (11637, .z1), (11891, .z1), (14558, .z1), (14939, .z1), (15447, .z2), (26750, .z2), (75899, .z2), (141431, .z1), (270590, .z1), (270971, .z1), (271479, .z2), (1050878, .z2), (1051259, .z2), (1051767, .z1)], [(12796, .z2), (13050, .z2), (13177, .z2), (13558, .z1), (13685, .z1), (13939, .z1), (14574, .z1), (14955, .z1), (15463, .z2), (28798, .z2), (77947, .z2), (143479, .z1), (532734, .z1), (533115, .z1), (533623, .z2), (1052926, .z2), (1053307, .z2), (1053815, .z1)], [(3836, .z1), (7773, .z2), (11837, .z1), (68733, .z2), (133757, .z1), (263805, .z2)], [(5884, .z1), (7789, .z2), (13885, .z1), (70781, .z2), (135805, .z1), (525949, .z2)], [(9980, .z1), (11885, .z2), (13917, .z1), (74877, .z2), (139901, .z1), (1050237, .z2)], [(6908, .z1), (7797, .z2), (14909, .z1), (71805, .z2), (266877, .z1), (526973, .z2)], [(11004, .z1), (11893, .z2), (14941, .z1), (75901, .z2), (270973, .z1), (1051261, .z2)], [(13052, .z1), (13941, .z2), (14957, .z1), (77949, .z2), (533117, .z1), (1053309, .z2)], [(7420, .z1), (7801, .z2), (15421, .z1), (137341, .z2), (267389, .z1), (527485, .z2)], [(11516, .z1), (11897, .z2), (15453, .z1), (141437, .z2), (271485, .z1), (1051773, .z2)], [(13564, .z1), (13945, .z2), (15469, .z1), (143485, .z2), (533629, .z1), (1053821, .z2)], [(14588, .z1), (14969, .z2), (15477, .z1), (274557, .z2), (534653, .z1), (1054845, .z2)], [(3950, .z1), (5982, .z2), (10046, .z1), (34430, .z2), (66942, .z1), (131966, .z2)], [(3958, .z1), (7006, .z2), (11070, .z1), (35454, .z2), (67966, .z1), (263038, .z2)], [(6006, .z1), (7022, .z2), (13118, .z1), (37502, .z2), (70014, .z1), (525182, .z2)], [(10102, .z1), (11118, .z2), (13150, .z1), (41598, .z2), (74110, .z1), (1049470, .z2)], [(3962, .z1), (7518, .z2), (11582, .z1), (35966, .z2), (133502, .z1), (263550, .z2)], [(6010, .z1), (7534, .z2), (13630, .z1), (38014, .z2), (135550, .z1), (525694, .z2)], [(10106, .z1), (11630, .z2), (13662, .z1), (42110, .z2), (139646, .z1), (1049982, .z2)], [(7034, .z1), (7542, .z2), (14654, .z1), (39038, .z2), (266622, .z1), (526718, .z2)], [(11130, .z1), (11638, .z2), (14686, .z1), (43134, .z2), (270718, .z1), (1051006, .z2)], [(13178, .z1), (13686, .z2), (14702, .z1), (45182, .z2), (532862, .z1), (1053054, .z2)], [(3964, .z1), (7774, .z2), (11838, .z1), (68734, .z2), (133758, .z1), (263806, .z2)], [(6012, .z1), (7790, .z2), (13886, .z1), (70782, .z2), (135806, .z1), (525950, .z2)], [(10108, .z1), (11886, .z2), (13918, .z1), (74878, .z2), (139902, .z1), (1050238, .z2)], [(7036, .z1), (7798, .z2), (14910, .z1), (71806, .z2), (266878, .z1), (526974, .z2)], [(11132, .z1), (11894, .z2), (14942, .z1), (75902, .z2), (270974, .z1), (1051262, .z2)], [(13180, .z1), (13942, .z2), (14958, .z1), (77950, .z2), (533118, .z1), (1053310, .z2)], [(7548, .z1), (7802, .z2), (15422, .z1), (137342, .z2), (267390, .z1), (527486, .z2)], [(11644, .z1), (11898, .z2), (15454, .z1), (141438, .z2), (271486, .z1), (1051774, .z2)], [(13692, .z1), (13946, .z2), (15470, .z1), (143486, .z2), (533630, .z1), (1053822, .z2)], [(14716, .z1), (14970, .z2), (15478, .z1), (274558, .z2), (534654, .z1), (1054846, .z2)]]
def V4 : List MVec := V4_0 ++ V4_1 ++ V4_2 ++ V4_3
def U4_0 : List MVec := [[(1975, .z1)], [(2007, .z1)], [(1979, .z1)], [(2011, .z1)], [(3003, .z1)], [(3035, .z1)], [(3559, .z2), (16894, .z1), (33277, .z2)], [(2023, .z1)], [(2027, .z1)], [(5051, .z1)], [(3051, .z1), (3559, .z1), (5083, .z1), (16894, .z2), (33277, .z1)], [(5099, .z1)], [(3559, .z1), (5083, .z1)], [(9179, .z1)], [(9195, .z1)], [(1981, .z1)], [(2013, .z1)], [(3005, .z1)], [(3037, .z1)], [(2037, .z2), (3053, .z1), (17150, .z1), (66045, .z2)], [(2029, .z1)], [(5053, .z1)], [(2037, .z1), (5085, .z1), (17150, .z2), (66045, .z1)], [(5101, .z1)], [(3815, .z1), (5085, .z1)], [(9181, .z1)], [(9197, .z1)], [(3517, .z1)], [(3549, .z1)], [(3819, .z2), (131581, .z2)], [(5565, .z1)], [(2041, .z2), (3565, .z1), (3819, .z1), (5597, .z1), (17662, .z1), (131581, .z1)], [(5613, .z1)], [(3819, .z1), (5597, .z1)], [(9693, .z1)], [(9709, .z1)], [(16893, .z1)], [(2035, .z1), (3051, .z2), (3559, .z2), (33277, .z1)], [(2037, .z2), (3053, .z1), (3815, .z1), (66045, .z1)], [(3565, .z2), (3819, .z2), (17662, .z2), (131581, .z1)], [(3065, .z2), (3573, .z1), (18686, .z1), (262653, .z1)], [(5113, .z2), (5621, .z1), (20734, .z1), (524797, .z1)], [(9209, .z2), (9717, .z1), (24830, .z1), (1049085, .z1)], [(3047, .z1)], [(3051, .z1), (3559, .z1)], [(3059, .z1)], [(5107, .z1)], [(9203, .z1)], [(3053, .z1), (3815, .z1)], [(3061, .z1)], [(5109, .z1)], [(9205, .z1)], [(3827, .z2), (262653, .z2)], [(6589, .z1)], [(3065, .z2), (3573, .z2), (3827, .z2), (6621, .z1), (18686, .z2)], [(5113, .z1), (5875, .z2), (20734, .z2), (524797, .z2)], [(3827, .z1), (6621, .z1)], [(10717, .z1)], [(9209, .z1), (10733, .z1), (24830, .z2), (1049085, .z2)], [(6645, .z1)], [(10741, .z1)], [(5113, .z2), (5621, .z1), (6637, .z2), (524797, .z2)], [(5875, .z1), (6637, .z1)], [(9971, .z1), (10733, .z1)], [(12781, .z1)], [(12789, .z1)], [(9209, .z2), (9717, .z1), (9971, .z1), (1049085, .z2)], [(1982, .z1)], [(2014, .z1)], [(3006, .z1)], [(3038, .z1)], [(2038, .z1), (3054, .z2), (3943, .z1), (33534, .z1), (66046, .z2)], [(2030, .z1)], [(5054, .z1)], [(2038, .z2), (3054, .z2), (3943, .z2), (5086, .z1), (33534, .z2), (66046, .z1)], [(5102, .z1)], [(3943, .z1), (5086, .z1)], [(9182, .z1)], [(9198, .z1)], [(3518, .z1)]]
def U4_1 : List MVec := [[(3550, .z1)], [(3947, .z2), (131582, .z2)], [(5566, .z1)], [(2042, .z1), (3566, .z2), (3947, .z2), (5598, .z1), (34046, .z1), (131582, .z1)], [(5614, .z1)], [(3947, .z1), (5598, .z1)], [(9694, .z1)], [(9710, .z1)], [(2035, .z2), (3051, .z1), (3559, .z1), (16894, .z1)], [(33278, .z1)], [(2038, .z2), (3054, .z1), (3943, .z1), (66046, .z1)], [(2042, .z1), (3566, .z1), (3947, .z1), (34046, .z2), (131582, .z1)], [(3066, .z1), (3574, .z2), (3955, .z1), (35070, .z1), (262654, .z1)], [(5114, .z1), (5622, .z2), (6003, .z1), (37118, .z1), (524798, .z1)], [(9210, .z1), (9718, .z2), (10099, .z1), (41214, .z1), (1049086, .z1)], [(3054, .z1), (3943, .z1)], [(3062, .z1)], [(5110, .z1)], [(9206, .z1)], [(3955, .z2), (262654, .z2)], [(6590, .z1)], [(3574, .z1), (3955, .z1), (6622, .z1), (35070, .z2)], [(5114, .z2), (5622, .z2), (6003, .z1), (37118, .z2), (524798, .z2)], [(3955, .z1), (6622, .z1)], [(10718, .z1)], [(9210, .z2), (9718, .z2), (10099, .z2), (10734, .z1), (41214, .z2), (1049086, .z2)], [(6646, .z1)], [(10742, .z1)], [(5114, .z2), (5622, .z1), (6638, .z2), (524798, .z2)], [(6003, .z1), (6638, .z1)], [(10099, .z1), (10734, .z1)], [(12782, .z1)], [(12790, .z1)], [(9210, .z2), (9718, .z1), (10099, .z1), (1049086, .z2)], [(3774, .z1)], [(3806, .z1)], [(3949, .z2), (131838, .z2)], [(5822, .z1)], [(2044, .z1), (5854, .z1), (66814, .z1), (131838, .z1)], [(5870, .z1)], [(3949, .z1), (5854, .z1)], [(9950, .z1)], [(9966, .z1)], [(2037, .z2), (3053, .z1), (3815, .z1), (17150, .z1)], [(2038, .z1), (3054, .z2), (3943, .z2), (33534, .z1)], [(66302, .z1)], [(2044, .z1), (3822, .z2), (3949, .z2), (66814, .z2), (131838, .z1)], [(3068, .z1), (3830, .z2), (3957, .z1), (67838, .z1), (262910, .z1)], [(5116, .z1), (5878, .z2), (6005, .z1), (69886, .z1), (525054, .z1)], [(9212, .z1), (9974, .z2), (10101, .z1), (73982, .z1), (1049342, .z1)], [(3957, .z2), (262910, .z2)], [(6846, .z1)], [(6878, .z1), (67838, .z2)], [(5116, .z2), (5878, .z1), (69886, .z2), (525054, .z2)], [(3957, .z1), (6878, .z1)], [(10974, .z1)], [(9212, .z2), (9974, .z1), (10101, .z1), (10990, .z1), (73982, .z2), (1049342, .z2)], [(6902, .z1)], [(10998, .z1)], [(5116, .z2), (5878, .z1), (6894, .z2), (525054, .z2)], [(6005, .z1), (6894, .z1)], [(10101, .z1), (10990, .z1)], [(13038, .z1)], [(13046, .z1)], [(9212, .z2), (9974, .z1), (10101, .z1), (1049342, .z2)], [(2041, .z1), (3565, .z2), (3819, .z2), (17662, .z2)], [(3065, .z1), (3573, .z2), (3827, .z2), (18686, .z2)], [(5113, .z1), (5621, .z2), (5875, .z2), (20734, .z2)], [(9209, .z1), (9717, .z2), (9971, .z2), (24830, .z2)], [(2042, .z2), (3566, .z1), (3947, .z1), (34046, .z2)], [(3066, .z2), (3574, .z1), (3955, .z1), (35070, .z2)], [(5114, .z2), (5622, .z1), (6003, .z1), (37118, .z2)], [(9210, .z2), (9718, .z1), (10099, .z1), (41214, .z2)], [(2044, .z2), (66814, .z2)], [(3068, .z2), (67838, .z2)], [(5116, .z2), (69886, .z2)], [(9212, .z2), (73982, .z2)], [(3961, .z2), (133374, .z2)], [(6009, .z2), (135422, .z2)], [(10105, .z2), (139518, .z2)]]
def U4_2 : List MVec := [[(7033, .z2), (266494, .z2)], [(11129, .z2), (270590, .z2)], [(13177, .z2), (532734, .z2)], [(3563, .z1)], [(3571, .z1)], [(5619, .z1)], [(9715, .z1)], [(3565, .z1), (3819, .z1)], [(3573, .z1), (3827, .z1)], [(5621, .z1), (5875, .z1)], [(9717, .z1), (9971, .z1)], [(3577, .z1)], [(5625, .z1)], [(9721, .z1)], [(6649, .z1)], [(10745, .z1)], [(12793, .z1)], [(3566, .z1), (3947, .z1)], [(3574, .z1), (3955, .z1)], [(5622, .z1), (6003, .z1)], [(9718, .z1), (10099, .z1)], [(3578, .z1)], [(5626, .z1)], [(9722, .z1)], [(6650, .z1)], [(10746, .z1)], [(12794, .z1)], [(132350, .z1)], [(3580, .z1), (3834, .z2), (3961, .z1), (133374, .z1), (263422, .z1)], [(5628, .z1), (5882, .z2), (6009, .z1), (135422, .z1), (525566, .z1)], [(9724, .z1), (9978, .z2), (10105, .z1), (139518, .z1), (1049854, .z1)], [(3961, .z2), (263422, .z2)], [(7358, .z1)], [(3580, .z1), (7390, .z1)], [(5882, .z1), (525566, .z2)], [(3961, .z1), (7390, .z1)], [(11486, .z1)], [(9978, .z1), (10105, .z1), (11502, .z1), (1049854, .z2)], [(6652, .z1), (7414, .z1), (266494, .z1), (526590, .z1)], [(10748, .z1), (11129, .z2), (270590, .z1), (1050878, .z1)], [(5628, .z2), (5882, .z1), (7406, .z2), (525566, .z2)], [(6009, .z1), (7406, .z1)], [(10105, .z1), (11502, .z1)], [(13550, .z1)], [(12796, .z1), (13558, .z1), (532734, .z1), (1052926, .z1)], [(9724, .z2), (9978, .z1), (10105, .z1), (1049854, .z2)], [(7418, .z1)], [(11514, .z1)], [(13562, .z1)], [(264446, .z1)], [(6652, .z1), (6906, .z2), (7033, .z2), (266494, .z1), (526590, .z2)], [(10748, .z1), (11002, .z2), (11129, .z1), (11510, .z2), (270590, .z1), (1050878, .z2)], [(6652, .z2), (6906, .z1), (7414, .z2), (526590, .z2)], [(7033, .z1), (7414, .z1)], [(11129, .z1), (11510, .z1)], [(12796, .z1), (13050, .z2), (13558, .z1), (1052926, .z1)], [(14582, .z1)], [(10748, .z2), (11002, .z1), (11129, .z1), (1050878, .z2)], [(14586, .z1)], [(528638, .z1)], [(12796, .z1), (13050, .z2), (13177, .z2), (532734, .z1), (1052926, .z2)], [(12796, .z2), (13050, .z1), (13177, .z1), (1052926, .z2)], [(1057022, .z1)], [(3821, .z1)], [(3829, .z1)], [(5877, .z1)], [(9973, .z1)], [(3833, .z1)], [(5881, .z1)], [(9977, .z1)], [(6905, .z1)], [(11001, .z1)], [(13049, .z1)], [(3822, .z1), (3949, .z1)], [(3830, .z1), (3957, .z1)], [(5878, .z1), (6005, .z1)], [(9974, .z1), (10101, .z1)], [(3834, .z1), (3961, .z1)], [(5882, .z1), (6009, .z1)], [(9978, .z1), (10105, .z1)]]
def U4_3 : List MVec := [[(6906, .z1), (7033, .z1)], [(11002, .z1), (11129, .z1)], [(13050, .z1), (13177, .z1)], [(3836, .z1)], [(5884, .z1)], [(9980, .z1)], [(6908, .z1)], [(11004, .z1)], [(13052, .z1)], [(7420, .z1)], [(11516, .z1)], [(13564, .z1)], [(14588, .z1)], [(3950, .z1)], [(3958, .z1)], [(6006, .z1)], [(10102, .z1)], [(3962, .z1)], [(6010, .z1)], [(10106, .z1)], [(7034, .z1)], [(11130, .z1)], [(13178, .z1)], [(3964, .z1)], [(6012, .z1)], [(10108, .z1)], [(7036, .z1)], [(11132, .z1)], [(13180, .z1)], [(7548, .z1)], [(11644, .z1)], [(13692, .z1)], [(14716, .z1)]]
def U4 : List MVec := U4_0 ++ U4_1 ++ U4_2 ++ U4_3
def V5 : List MVec := [[(4079, .z1), (6111, .z2), (10175, .z1), (18303, .z2), (34559, .z1), (67071, .z2), (132095, .z1)], [(4087, .z1), (7135, .z2), (11199, .z1), (19327, .z2), (35583, .z1), (68095, .z2), (263167, .z1)], [(6135, .z1), (7151, .z2), (13247, .z1), (21375, .z2), (37631, .z1), (70143, .z2), (525311, .z1)], [(10231, .z1), (11247, .z2), (13279, .z1), (25471, .z2), (41727, .z1), (74239, .z2), (1049599, .z1)], [(4091, .z1), (7647, .z2), (11711, .z1), (19839, .z2), (36095, .z1), (133631, .z2), (263679, .z1)], [(6139, .z1), (7663, .z2), (13759, .z1), (21887, .z2), (38143, .z1), (135679, .z2), (525823, .z1)], [(10235, .z1), (11759, .z2), (13791, .z1), (25983, .z2), (42239, .z1), (139775, .z2), (1050111, .z1)], [(7163, .z1), (7671, .z2), (14783, .z1), (22911, .z2), (39167, .z1), (266751, .z2), (526847, .z1)], [(11259, .z1), (11767, .z2), (14815, .z1), (27007, .z2), (43263, .z1), (270847, .z2), (1051135, .z1)], [(13307, .z1), (13815, .z2), (14831, .z1), (29055, .z2), (45311, .z1), (532991, .z2), (1053183, .z1)], [(4093, .z1), (7903, .z2), (11967, .z1), (20095, .z2), (68863, .z1), (133887, .z2), (263935, .z1)], [(6141, .z1), (7919, .z2), (14015, .z1), (22143, .z2), (70911, .z1), (135935, .z2), (526079, .z1)], [(10237, .z1), (12015, .z2), (14047, .z1), (26239, .z2), (75007, .z1), (140031, .z2), (1050367, .z1)], [(7165, .z1), (7927, .z2), (15039, .z1), (23167, .z2), (71935, .z1), (267007, .z2), (527103, .z1)], [(11261, .z1), (12023, .z2), (15071, .z1), (27263, .z2), (76031, .z1), (271103, .z2), (1051391, .z1)], [(13309, .z1), (14071, .z2), (15087, .z1), (29311, .z2), (78079, .z1), (533247, .z2), (1053439, .z1)], [(7677, .z1), (7931, .z2), (15551, .z1), (23679, .z2), (137471, .z1), (267519, .z2), (527615, .z1)], [(11773, .z1), (12027, .z2), (15583, .z1), (27775, .z2), (141567, .z1), (271615, .z2), (1051903, .z1)], [(13821, .z1), (14075, .z2), (15599, .z1), (29823, .z2), (143615, .z1), (533759, .z2), (1053951, .z1)], [(14845, .z1), (15099, .z2), (15607, .z1), (30847, .z2), (274687, .z1), (534783, .z2), (1054975, .z1)], [(4094, .z1), (8031, .z2), (12095, .z1), (36479, .z2), (68991, .z1), (134015, .z2), (264063, .z1)], [(6142, .z1), (8047, .z2), (14143, .z1), (38527, .z2), (71039, .z1), (136063, .z2), (526207, .z1)], [(10238, .z1), (12143, .z2), (14175, .z1), (42623, .z2), (75135, .z1), (140159, .z2), (1050495, .z1)], [(7166, .z1), (8055, .z2), (15167, .z1), (39551, .z2), (72063, .z1), (267135, .z2), (527231, .z1)], [(11262, .z1), (12151, .z2), (15199, .z1), (43647, .z2), (76159, .z1), (271231, .z2), (1051519, .z1)], [(13310, .z1), (14199, .z2), (15215, .z1), (45695, .z2), (78207, .z1), (533375, .z2), (1053567, .z1)], [(7678, .z1), (8059, .z2), (15679, .z1), (40063, .z2), (137599, .z1), (267647, .z2), (527743, .z1)], [(11774, .z1), (12155, .z2), (15711, .z1), (44159, .z2), (141695, .z1), (271743, .z2), (1052031, .z1)], [(13822, .z1), (14203, .z2), (15727, .z1), (46207, .z2), (143743, .z1), (533887, .z2), (1054079, .z1)]]
def U5 : List MVec := [[(4079, .z1)], [(4087, .z1)], [(6135, .z1)], [(10231, .z1)], [(4091, .z1)], [(6139, .z1)], [(10235, .z1)], [(7163, .z1)], [(11259, .z1)], [(13307, .z1)], [(4093, .z1)], [(6141, .z1)], [(10237, .z1)], [(7165, .z1)], [(11261, .z1)], [(13309, .z1)], [(7677, .z1)], [(11773, .z1)], [(13821, .z1)], [(14845, .z1)], [(4094, .z1)], [(6142, .z1)], [(10238, .z1)], [(7166, .z1)], [(11262, .z1)], [(13310, .z1)], [(7678, .z1)], [(11774, .z1)], [(13822, .z1)]]
def G2 : List (List (Nat × Nat)) := [[(0, 3), (0, 4), (0, 5), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(0, 5), (0, 6), (1, 5), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(1, 5), (1, 6), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(1, 6), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(1, 6), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [], []]
def G3_0 : List (List (Nat × Nat)) := [[(1, 4), (1, 5), (1, 6), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(1, 5), (1, 6), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(1, 6), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(0, 5), (0, 6), (1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(1, 5), (1, 6), (2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(1, 6), (2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [(2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 5), (4, 6), (5, 6)], [(5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(5, 6)], [(5, 6)], [], [], [], [(4, 5), (4, 6), (5, 6)], [(5, 6)], [], [(3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(5, 6)], [], [(4, 5), (4, 6), (5, 6)], [], [(5, 6)], [], [(4, 5), (4, 6), (5, 6)], [(5, 6)], [], [], [(5, 6)], [], [], [], [], [], [(2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)]]
def G3_1 : List (List (Nat × Nat)) := [[(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [(2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [(5, 6)], [], [(4, 5), (4, 6), (5, 6)], [], [(5, 6)], [], [(5, 6)], [], [], [], [], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [], [(2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(5, 6)]]
def G3_2 : List (List (Nat × Nat)) := [[(5, 6)], [], [], [], [(5, 6)], [], [(4, 5), (4, 6), (5, 6)], [], [(5, 6)], [], [(5, 6)], [], [], [], [], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [], [], []]
def G3 : List (List (Nat × Nat)) := G3_0 ++ G3_1 ++ G3_2
def G4_0 : List (List (Nat × Nat)) := [[(2, 5), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(2, 6), (3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(5, 6)], [(5, 6)], [], [], [], [(5, 6)], [], [(4, 5), (4, 6), (5, 6)], [], [(5, 6)], [], [(5, 6)], [], [], [], [], [], [(3, 5), (3, 6), (4, 5), (4, 6), (5, 6)], [(3, 6), (4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(5, 6)], [(5, 6)], [], [], [(5, 6)], [], [(4, 5), (4, 6), (5, 6)], [], [(5, 6)], [], [(5, 6)], [], [], [], [], [], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(5, 6)], [(5, 6)], [], [(5, 6)], []]
def G4_1 : List (List (Nat × Nat)) := [[(4, 5), (4, 6), (5, 6)], [], [(5, 6)], [], [(5, 6)], [], [], [], [], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [], [(5, 6)], [], [], [], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [(5, 6)], [], [], [], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [], [(5, 6)], [(4, 5), (4, 6), (5, 6)], [(4, 5), (4, 6), (5, 6)], [(5, 6)], [(5, 6)], []]
def G4_2 : List (List (Nat × Nat)) := [[(5, 6)], [], [(4, 5), (4, 6), (5, 6)], [], [(5, 6)], [], [(5, 6)], [], [], [], [], [], [(5, 6)], [(5, 6)], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(4, 6), (5, 6)], [(5, 6)], [], [], [(5, 6)], [], [(4, 5), (4, 6), (5, 6)], [], [(5, 6)], [], [(5, 6)], [], [], [], [], [], [], [], [(5, 6)], [], [], [], [], [], [], [(5, 6)], [(5, 6)], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], []]
def G4_3 : List (List (Nat × Nat)) := [[(5, 6)], [], [], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [(5, 6)], [], [], [], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [(5, 6)], [], [], [], [], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [(5, 6)], [], [], [], [], [(5, 6)], [(5, 6)], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(5, 6)], []]
def G4_4 : List (List (Nat × Nat)) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [(5, 6)], [], [], [], [], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [(5, 6)], [], [], [], [], [(5, 6)], [(5, 6)], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def G4_5 : List (List (Nat × Nat)) := [[], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def G4 : List (List (Nat × Nat)) := G4_0 ++ G4_1 ++ G4_2 ++ G4_3 ++ G4_4 ++ G4_5
def G5_0 : List (List (Nat × Nat)) := [[(3, 6), (4, 6), (5, 6)], [(5, 6)], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [], [(5, 6)], [], [], [], [], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [(5, 6)], [], [], [], [], [(5, 6)], [(5, 6)], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [], [], [(4, 6), (5, 6)], [(5, 6)], [(5, 6)], [(5, 6)], [], [], [], [(5, 6)], [], [], [], [], [(5, 6)]]
def G5_1 : List (List (Nat × Nat)) := [[(5, 6)], [], [], [(5, 6)], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def G5_2 : List (List (Nat × Nat)) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def G5_3 : List (List (Nat × Nat)) := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []]
def G5 : List (List (Nat × Nat)) := G5_0 ++ G5_1 ++ G5_2 ++ G5_3

lemma checkMVecDeg_append (d : ℕ) (a b : List MVec) :
    checkMVecDeg d (a ++ b) = (checkMVecDeg d a && checkMVecDeg d b) := by
  simp [checkMVecDeg]

lemma all_append {α : Type} (p : α → Bool) (a b : List α) :
    (a ++ b).all p = (a.all p && b.all p) := by
  simp

set_option maxRecDepth 4096 in
theorem ok_step1 : listMVecEq V1 (T1.map fun (i, j, k) => encodeSVec (assocOddGenS [([i], .z1)] j k)) = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_step2 : listMVecEq V2 (stepGrouped V1 G2) = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_step3 : listMVecEq V3 (stepGrouped V2 G3) = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_step4 : listMVecEq V4 (stepGrouped V3 G4) = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_step5 : listMVecEq V5 (stepGrouped V4 G5) = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem ok_dual1 : checkDualFast V1 U1 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_dual2 : checkDualFast V2 U2 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_dual3 : checkDualFast V3 U3 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_dual4 : checkDualFast V4 U4 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_dual5 : checkDualFast V5 U5 = true := by decide +kernel

theorem ok_ht1 : T1.all (fun p => p.1 < 7 && p.2.1 < 7 && p.2.2 < 7) = true := by decide +kernel
theorem ok_hg2 : G2.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg3_0 : G3_0.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg3_1 : G3_1.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg3_2 : G3_2.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg3 : G3.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by
  simp only [G3, all_append, ok_hg3_0, ok_hg3_1, ok_hg3_2, Bool.and_self]
theorem ok_hg4_0 : G4_0.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg4_1 : G4_1.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg4_2 : G4_2.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg4_3 : G4_3.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg4_4 : G4_4.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg4_5 : G4_5.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg4 : G4.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by
  simp only [G4, all_append, ok_hg4_0, ok_hg4_1, ok_hg4_2, ok_hg4_3, ok_hg4_4, ok_hg4_5, Bool.and_self]
theorem ok_hg5_0 : G5_0.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg5_1 : G5_1.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg5_2 : G5_2.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg5_3 : G5_3.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by decide +kernel
theorem ok_hg5 : G5.all (fun ps => ps.all fun p => p.1 < 7 && p.2 < 7) = true := by
  simp only [G5, all_append, ok_hg5_0, ok_hg5_1, ok_hg5_2, ok_hg5_3, Bool.and_self]

set_option maxRecDepth 4096 in
theorem ok_hdV1 : checkMVecDeg 3 V1 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU1 : checkMVecDeg 3 U1 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV2_0 : checkMVecDeg 5 V2_0 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV2_1 : checkMVecDeg 5 V2_1 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV2_2 : checkMVecDeg 5 V2_2 = true := by decide +kernel
theorem ok_hdV2 : checkMVecDeg 5 V2 = true := by
  simp only [V2, checkMVecDeg_append, ok_hdV2_0, ok_hdV2_1, ok_hdV2_2, Bool.and_self]
set_option maxRecDepth 4096 in
theorem ok_hdU2_0 : checkMVecDeg 5 U2_0 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU2_1 : checkMVecDeg 5 U2_1 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU2_2 : checkMVecDeg 5 U2_2 = true := by decide +kernel
theorem ok_hdU2 : checkMVecDeg 5 U2 = true := by
  simp only [U2, checkMVecDeg_append, ok_hdU2_0, ok_hdU2_1, ok_hdU2_2, Bool.and_self]

set_option maxRecDepth 4096 in
theorem ok_hdV3_0 : checkMVecDeg 7 V3_0 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV3_1 : checkMVecDeg 7 V3_1 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV3_2 : checkMVecDeg 7 V3_2 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV3_3 : checkMVecDeg 7 V3_3 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV3_4 : checkMVecDeg 7 V3_4 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV3_5 : checkMVecDeg 7 V3_5 = true := by decide +kernel
theorem ok_hdV3 : checkMVecDeg 7 V3 = true := by
  simp only [V3, checkMVecDeg_append, ok_hdV3_0, ok_hdV3_1, ok_hdV3_2, ok_hdV3_3, ok_hdV3_4, ok_hdV3_5, Bool.and_self]

set_option maxRecDepth 4096 in
theorem ok_hdU3_0 : checkMVecDeg 7 U3_0 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU3_1 : checkMVecDeg 7 U3_1 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU3_2 : checkMVecDeg 7 U3_2 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU3_3 : checkMVecDeg 7 U3_3 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU3_4 : checkMVecDeg 7 U3_4 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU3_5 : checkMVecDeg 7 U3_5 = true := by decide +kernel
theorem ok_hdU3 : checkMVecDeg 7 U3 = true := by
  simp only [U3, checkMVecDeg_append, ok_hdU3_0, ok_hdU3_1, ok_hdU3_2, ok_hdU3_3, ok_hdU3_4, ok_hdU3_5, Bool.and_self]

set_option maxRecDepth 4096 in
theorem ok_hdV4_0 : checkMVecDeg 9 V4_0 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV4_1 : checkMVecDeg 9 V4_1 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV4_2 : checkMVecDeg 9 V4_2 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdV4_3 : checkMVecDeg 9 V4_3 = true := by decide +kernel
theorem ok_hdV4 : checkMVecDeg 9 V4 = true := by
  simp only [V4, checkMVecDeg_append, ok_hdV4_0, ok_hdV4_1, ok_hdV4_2, ok_hdV4_3, Bool.and_self]

set_option maxRecDepth 4096 in
theorem ok_hdU4_0 : checkMVecDeg 9 U4_0 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU4_1 : checkMVecDeg 9 U4_1 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU4_2 : checkMVecDeg 9 U4_2 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU4_3 : checkMVecDeg 9 U4_3 = true := by decide +kernel
theorem ok_hdU4 : checkMVecDeg 9 U4 = true := by
  simp only [U4, checkMVecDeg_append, ok_hdU4_0, ok_hdU4_1, ok_hdU4_2, ok_hdU4_3, Bool.and_self]

set_option maxRecDepth 4096 in
theorem ok_hdV5 : checkMVecDeg 11 V5 = true := by decide +kernel
set_option maxRecDepth 4096 in
theorem ok_hdU5 : checkMVecDeg 11 U5 = true := by decide +kernel

theorem ok_len1 : U1.length = V1.length := by decide +kernel
theorem ok_len2 : U2.length = V2.length := by decide +kernel
theorem ok_len3 : U3.length = V3.length := by decide +kernel
theorem ok_len4 : U4.length = V4.length := by decide +kernel
theorem ok_len5 : U5.length = V5.length := by decide +kernel
theorem ok_total : V1.length + V2.length + V3.length + V4.length + V5.length = 1001 := by decide +kernel

theorem disproof_prediction : ¬ prediction :=
  contradiction_of_checks T1 G2 G3 G4 G5 V1 V2 V3 V4 V5 U1 U2 U3 U4 U5
    ok_ht1 ok_hg2 ok_hg3 ok_hg4 ok_hg5
    ok_step1 ok_step2 ok_step3 ok_step4 ok_step5
    ok_hdV1 ok_hdU1 ok_hdV2 ok_hdU2 ok_hdV3 ok_hdU3 ok_hdV4 ok_hdU4 ok_hdV5 ok_hdU5
    ok_dual1 ok_dual2 ok_dual3 ok_dual4 ok_dual5
    ok_len1 ok_len2 ok_len3 ok_len4 ok_len5 ok_total

end OMA.P_oeis_a000373

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000373.main) :=
  OMA.P_oeis_a000373.disproof_prediction
