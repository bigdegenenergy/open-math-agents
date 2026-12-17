import OMAStatements.S_mo_338000

open OMA.S_mo_338000

namespace OMA.P_mo_338000

section OrdAbGrpHelpers

lemma oag_neg_add_cancel {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a : V) :
    Vops.add (Vops.neg a) a = Vops.zero := by
  rw [hV.add_comm, hV.add_neg_cancel]

lemma oag_neg_unique {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {a b : V} (h : Vops.add a b = Vops.zero) : b = Vops.neg a := by
  calc
    b = Vops.add Vops.zero b := (hV.zero_add b).symm
    _ = Vops.add (Vops.add (Vops.neg a) a) b := by rw [oag_neg_add_cancel hV]
    _ = Vops.add (Vops.neg a) (Vops.add a b) := hV.add_assoc _ _ _
    _ = Vops.add (Vops.neg a) Vops.zero := by rw [h]
    _ = Vops.neg a := hV.add_zero _

lemma oag_neg_neg {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a : V) :
    Vops.neg (Vops.neg a) = a := by
  symm
  exact oag_neg_unique hV (oag_neg_add_cancel hV a)

lemma oag_neg_zero {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) :
    Vops.neg Vops.zero = Vops.zero := by
  symm
  exact oag_neg_unique hV (hV.zero_add Vops.zero)

lemma oag_neg_add {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a b : V) :
    Vops.neg (Vops.add a b) = Vops.add (Vops.neg a) (Vops.neg b) := by
  symm
  apply oag_neg_unique hV
  calc
    Vops.add (Vops.add a b) (Vops.add (Vops.neg a) (Vops.neg b))
      = Vops.add (Vops.add a (Vops.neg a)) (Vops.add b (Vops.neg b)) := by
          rw [hV.add_assoc, ← hV.add_assoc b, hV.add_comm b (Vops.neg a),
              hV.add_assoc (Vops.neg a) b, ← hV.add_assoc]
    _ = Vops.add Vops.zero Vops.zero := by rw [hV.add_neg_cancel, hV.add_neg_cancel]
    _ = Vops.zero := hV.zero_add _

lemma oag_add_le_add_right {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (a b c : V) (h : Vops.le a b) : Vops.le (Vops.add a c) (Vops.add b c) := by
  rw [hV.add_comm a c, hV.add_comm b c]
  exact hV.add_le_add_left a b c h

lemma oag_add_le_add {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {a b c d : V} (hab : Vops.le a b) (hcd : Vops.le c d) :
    Vops.le (Vops.add a c) (Vops.add b d) :=
  hV.le_trans _ _ _ (oag_add_le_add_right hV a b c hab) (hV.add_le_add_left c d b hcd)

lemma oag_neg_le_neg {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {a b : V} (h : Vops.le a b) : Vops.le (Vops.neg b) (Vops.neg a) := by
  have h1 := oag_add_le_add_right hV a b (Vops.add (Vops.neg a) (Vops.neg b)) h
  have lhs : Vops.add a (Vops.add (Vops.neg a) (Vops.neg b)) = Vops.neg b := by
    rw [← hV.add_assoc, hV.add_neg_cancel, hV.zero_add]
  have rhs : Vops.add b (Vops.add (Vops.neg a) (Vops.neg b)) = Vops.neg a := by
    rw [hV.add_comm (Vops.neg a) (Vops.neg b), ← hV.add_assoc, hV.add_neg_cancel, hV.zero_add]
  rw [lhs, rhs] at h1
  exact h1

lemma oag_osub_self {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a : V) :
    osub Vops a a = Vops.zero :=
  hV.add_neg_cancel a

lemma oag_osub_zero {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a : V) :
    osub Vops a Vops.zero = a := by
  dsimp [osub]
  rw [oag_neg_zero hV, hV.add_zero]

lemma oag_zero_osub {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a : V) :
    osub Vops Vops.zero a = Vops.neg a :=
  hV.zero_add _

lemma oag_neg_osub {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a b : V) :
    Vops.neg (osub Vops a b) = osub Vops b a := by
  dsimp [osub]
  rw [oag_neg_add hV, oag_neg_neg hV, hV.add_comm]

lemma oag_osub_add_osub {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a b c : V) :
    Vops.add (osub Vops a b) (osub Vops b c) = osub Vops a c := by
  dsimp [osub]
  calc
    Vops.add (Vops.add a (Vops.neg b)) (Vops.add b (Vops.neg c))
      = Vops.add a (Vops.add (Vops.add (Vops.neg b) b) (Vops.neg c)) := by
          rw [hV.add_assoc, ← hV.add_assoc (Vops.neg b)]
    _ = Vops.add a (Vops.neg c) := by rw [oag_neg_add_cancel hV, hV.zero_add]

lemma oag_osub_osub_right {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a b : V) :
    osub Vops a (osub Vops a b) = b := by
  dsimp [osub]
  rw [oag_neg_add hV, oag_neg_neg hV, ← hV.add_assoc, hV.add_neg_cancel, hV.zero_add]

lemma oag_osub_add_cancel {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a b : V) :
    Vops.add (osub Vops a b) b = a := by
  dsimp [osub]
  rw [hV.add_assoc, oag_neg_add_cancel hV, hV.add_zero]

lemma oag_eq_of_osub_eq_zero {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {a b : V} (h : osub Vops a b = Vops.zero) : a = b := by
  calc
    a = Vops.add (osub Vops a b) b := (oag_osub_add_cancel hV a b).symm
    _ = Vops.add Vops.zero b := by rw [h]
    _ = b := hV.zero_add b

lemma oag_le_of_zero_le_osub {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {a b : V} (h : Vops.le Vops.zero (osub Vops b a)) : Vops.le a b := by
  have h1 := oag_add_le_add_right hV Vops.zero (osub Vops b a) a h
  rw [hV.zero_add, oag_osub_add_cancel hV] at h1
  exact h1

lemma oag_zero_le_osub_of_le {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {a b : V} (h : Vops.le a b) : Vops.le Vops.zero (osub Vops b a) := by
  have h1 := oag_add_le_add_right hV a b (Vops.neg a) h
  rw [hV.add_neg_cancel] at h1
  exact h1

lemma oag_absLe_zero {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {d : V} (hd : Vops.le Vops.zero d) : absLe Vops Vops.zero d :=
  ⟨by simpa [oag_neg_zero hV] using oag_neg_le_neg hV hd, hd⟩

lemma oag_absLe_neg {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {x d : V} (h : absLe Vops x d) : absLe Vops (Vops.neg x) d := by
  refine ⟨oag_neg_le_neg hV h.2, ?_⟩
  have h1 := oag_neg_le_neg hV h.1
  rw [oag_neg_neg hV] at h1
  exact h1

lemma oag_absLe_add {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {x y d₁ d₂ : V} (hx : absLe Vops x d₁) (hy : absLe Vops y d₂) :
    absLe Vops (Vops.add x y) (Vops.add d₁ d₂) := by
  refine ⟨?_, oag_add_le_add hV hx.2 hy.2⟩
  rw [oag_neg_add hV]
  exact oag_add_le_add hV hx.1 hy.1

lemma oag_absLe_osub {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {x y d₁ d₂ : V} (hx : absLe Vops x d₁) (hy : absLe Vops y d₂) :
    absLe Vops (osub Vops x y) (Vops.add d₁ d₂) :=
  oag_absLe_add hV hx (oag_absLe_neg hV hy)

lemma oag_absLe_mono {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {x d₁ d₂ : V} (hx : absLe Vops x d₁) (hd : Vops.le d₁ d₂) :
    absLe Vops x d₂ :=
  ⟨hV.le_trans _ _ _ (oag_neg_le_neg hV hd) hx.1, hV.le_trans _ _ _ hx.2 hd⟩

lemma oag_nsmul_zero {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (n : Nat) :
    nsmul Vops n Vops.zero = Vops.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nsmul, ih, hV.zero_add]

lemma oag_nsmul_add {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (n : Nat) (x y : V) :
    nsmul Vops n (Vops.add x y) = Vops.add (nsmul Vops n x) (nsmul Vops n y) := by
  induction n with
  | zero => simp [nsmul, hV.zero_add]
  | succ n ih =>
      simp only [nsmul, ih]
      calc
        Vops.add (Vops.add x y) (Vops.add (nsmul Vops n x) (nsmul Vops n y))
          = Vops.add (Vops.add x (nsmul Vops n x)) (Vops.add y (nsmul Vops n y)) := by
              rw [hV.add_assoc, ← hV.add_assoc y, hV.add_comm y (nsmul Vops n x),
                  hV.add_assoc (nsmul Vops n x) y, ← hV.add_assoc]

lemma oag_nsmul_neg {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (n : Nat) (x : V) :
    nsmul Vops n (Vops.neg x) = Vops.neg (nsmul Vops n x) := by
  induction n with
  | zero => simp [nsmul, oag_neg_zero hV]
  | succ n ih => simp [nsmul, ih, oag_neg_add hV]

lemma oag_nsmul_osub {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (n : Nat) (x y : V) :
    nsmul Vops n (osub Vops x y) = osub Vops (nsmul Vops n x) (nsmul Vops n y) := by
  dsimp [osub]
  rw [oag_nsmul_add hV, oag_nsmul_neg hV]

lemma oag_nsmul_add_nat {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (m n : Nat) (x : V) :
    nsmul Vops (m + n) x = Vops.add (nsmul Vops m x) (nsmul Vops n x) := by
  induction m with
  | zero => simp [nsmul, hV.zero_add]
  | succ m ih =>
      rw [Nat.succ_add]
      simp [nsmul, ih, hV.add_assoc]

lemma oag_nsmul_mul {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (m n : Nat) (x : V) :
    nsmul Vops (m * n) x = nsmul Vops m (nsmul Vops n x) := by
  induction m with
  | zero => simp [nsmul]
  | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm, oag_nsmul_add_nat hV, ih]
      rfl

lemma oag_nsmul_le_nsmul {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (n : Nat) {x y : V} (h : Vops.le x y) :
    Vops.le (nsmul Vops n x) (nsmul Vops n y) := by
  induction n with
  | zero => exact hV.le_refl _
  | succ n ih => exact oag_add_le_add hV h ih

lemma oag_nsmul_nonneg {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (n : Nat) {x : V} (hx : Vops.le Vops.zero x) :
    Vops.le Vops.zero (nsmul Vops n x) := by
  have h := oag_nsmul_le_nsmul hV n hx
  rw [oag_nsmul_zero hV] at h
  exact h

lemma oag_nsmul_mono_nat {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    {m n : Nat} (hmn : m ≤ n) {x : V} (hx : Vops.le Vops.zero x) :
    Vops.le (nsmul Vops m x) (nsmul Vops n x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [oag_nsmul_add_nat hV]
  have h1 := hV.add_le_add_left Vops.zero (nsmul Vops k x) (nsmul Vops m x) (oag_nsmul_nonneg hV k hx)
  rw [hV.add_zero] at h1
  exact h1

lemma oag_absLe_nsmul {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (n : Nat) {x d : V} (h : absLe Vops x d) :
    absLe Vops (nsmul Vops n x) (nsmul Vops n d) := by
  refine ⟨?_, oag_nsmul_le_nsmul hV n h.2⟩
  rw [← oag_nsmul_neg hV]
  exact oag_nsmul_le_nsmul hV n h.1

lemma oag_le_of_nsmul_le_nsmul {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (n : Nat) (hn : n ≥ 1) {x y : V}
    (h : Vops.le (nsmul Vops n x) (nsmul Vops n y)) : Vops.le x y := by
  rcases hV.le_total x y with hxy | hyx
  · exact hxy
  · have hpos : Vops.le Vops.zero (osub Vops x y) := oag_zero_le_osub_of_le hV hyx
    have hnonpos : Vops.le (nsmul Vops n (osub Vops x y)) Vops.zero := by
      rw [oag_nsmul_osub hV]
      have h1 := oag_add_le_add_right hV (nsmul Vops n x) (nsmul Vops n y) (Vops.neg (nsmul Vops n y)) h
      rw [hV.add_neg_cancel] at h1
      exact h1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm] at hnonpos
    have hstep : Vops.le (osub Vops x y) (nsmul Vops (k + 1) (osub Vops x y)) := by
      simp only [nsmul]
      have h2 := hV.add_le_add_left Vops.zero (nsmul Vops k (osub Vops x y)) (osub Vops x y)
        (oag_nsmul_nonneg hV k hpos)
      rw [hV.add_zero] at h2
      exact h2
    have hle0 : Vops.le (osub Vops x y) Vops.zero := hV.le_trans _ _ _ hstep hnonpos
    have heq0 : osub Vops x y = Vops.zero := hV.le_antisymm _ _ hle0 hpos
    rw [oag_eq_of_osub_eq_zero hV heq0]
    exact hV.le_refl y

lemma oag_absLe_of_absLe_nsmul {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (n : Nat) (hn : n ≥ 1) {x d : V}
    (h : absLe Vops (nsmul Vops n x) (nsmul Vops n d)) : absLe Vops x d := by
  refine ⟨?_, oag_le_of_nsmul_le_nsmul hV n hn h.2⟩
  apply oag_le_of_nsmul_le_nsmul hV n hn
  rw [oag_nsmul_neg hV]
  exact h.1

lemma oag_eq_zero_of_absLe_nsmul {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops)
    (x y : V) (hy : Vops.le Vops.zero y)
    (h : ∀ n : Nat, absLe Vops (nsmul Vops n x) y) : x = Vops.zero := by
  rcases hV.le_total Vops.zero x with hx | hx
  · exact hV.archimedean x y hx hy (fun n => (h n).2)
  · have hnx : Vops.le Vops.zero (Vops.neg x) := by
      simpa [oag_neg_zero hV] using oag_neg_le_neg hV hx
    have hneg : Vops.neg x = Vops.zero := by
      apply hV.archimedean (Vops.neg x) y hnx hy
      intro n
      rw [oag_nsmul_neg hV]
      have h1 := oag_neg_le_neg hV (h n).1
      rw [oag_neg_neg hV] at h1
      exact h1
    calc
      x = Vops.neg (Vops.neg x) := (oag_neg_neg hV x).symm
      _ = Vops.neg Vops.zero := by rw [hneg]
      _ = Vops.zero := oag_neg_zero hV

lemma oag_osub_add_left_cancel {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a b c : V) :
    osub Vops (Vops.add c a) (Vops.add c b) = osub Vops a b := by
  dsimp [osub]
  rw [oag_neg_add hV, hV.add_assoc c a, ← hV.add_assoc a (Vops.neg c) (Vops.neg b),
      hV.add_comm a (Vops.neg c), hV.add_assoc (Vops.neg c) a (Vops.neg b),
      ← hV.add_assoc c (Vops.neg c), hV.add_neg_cancel, hV.zero_add]

lemma oag_osub_add_right_cancel {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a b c : V) :
    osub Vops (Vops.add a c) (Vops.add b c) = osub Vops a b := by
  rw [hV.add_comm a c, hV.add_comm b c]
  exact oag_osub_add_left_cancel hV a b c

lemma oag_swap23 {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a b c d : V) :
    Vops.add (Vops.add a b) (Vops.add c d) = Vops.add (Vops.add a c) (Vops.add b d) := by
  rw [hV.add_assoc a, ← hV.add_assoc b, hV.add_comm b c, hV.add_assoc c, ← hV.add_assoc a]

lemma oag_neg_add_add_cancel_mid {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a b c : V) :
    Vops.add (Vops.add a (Vops.neg b)) (Vops.add b c) = Vops.add a c := by
  rw [hV.add_assoc a, ← hV.add_assoc (Vops.neg b), oag_neg_add_cancel hV, hV.zero_add]

lemma oag_osub_add_osub_cancel {V : Type} {Vops : OrdAbOps V} (hV : IsOrdAbGrp Vops) (a b c d : V) :
    Vops.add (osub Vops a b) (osub Vops (Vops.add c b) d) = osub Vops (Vops.add a c) d := by
  dsimp [osub]
  rw [hV.add_comm c b, hV.add_assoc b c (Vops.neg d), oag_neg_add_add_cancel_mid hV,
      hV.add_assoc a c (Vops.neg d)]

end OrdAbGrpHelpers

section Part1To3

lemma coboundary_isTwoCocycle {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hG : IsGroup Gops) (hV : IsOrdAbGrp Vops) (φ : G → V) :
    IsTwoCocycle Gops Vops (coboundary Gops Vops φ) := by
  intro g h k
  dsimp [coboundary]
  rw [oag_osub_add_osub_cancel hV, hV.add_comm (osub _ _ _),
      hV.add_comm (φ (Gops.mul g h)) (φ k), oag_osub_add_osub_cancel hV,
      hG.mul_assoc g h k, hV.add_comm (Vops.add (φ h) (φ k)) (φ g), hV.add_assoc (φ g)]

lemma coboundary_osub {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hV : IsOrdAbGrp Vops) (φ ψ : G → V) (g h : G) :
    coboundary Gops Vops (fun x => osub Vops (φ x) (ψ x)) g h =
      osub Vops (coboundary Gops Vops φ g h) (coboundary Gops Vops ψ g h) := by
  dsimp [coboundary, osub]
  rw [oag_neg_add hV, oag_neg_add hV, oag_neg_neg hV,
      oag_swap23 hV (φ g) (Vops.neg (ψ g)) (φ h) (Vops.neg (ψ h)),
      oag_swap23 hV (Vops.add (φ g) (φ h)) (Vops.add (Vops.neg (ψ g)) (Vops.neg (ψ h)))
        (Vops.neg (φ (Gops.mul g h))) (ψ (Gops.mul g h)),
      ← oag_neg_add hV (ψ g) (ψ h)]

lemma isHom_of_coboundary_zero {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hV : IsOrdAbGrp Vops) {h : G → V}
    (hz : ∀ g₁ g₂ : G, coboundary Gops Vops h g₁ g₂ = Vops.zero) :
    IsHom Gops Vops h := by
  intro g₁ g₂
  exact (oag_eq_of_osub_eq_zero hV (hz g₁ g₂)).symm

lemma coboundary_of_isHom {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hV : IsOrdAbGrp Vops) {h : G → V} (hh : IsHom Gops Vops h) (g₁ g₂ : G) :
    coboundary Gops Vops h g₁ g₂ = Vops.zero := by
  dsimp [coboundary]
  rw [hh g₁ g₂, oag_osub_self hV]

theorem part1 {G V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (hG : IsGroup Gops) (hV : IsOrdAbGrp Vops) :
    ComparisonKernelTrivial Gops Vops ↔
      ∀ φ : G → V, IsQuasimorphism Gops Vops φ → CloseToHom Gops Vops φ := by
  constructor
  · intro hker φ hφ
    have hin : InComparisonKernel Gops Vops (coboundary Gops Vops φ) :=
      ⟨coboundary_isTwoCocycle hG hV φ, hφ, ⟨φ, fun _ _ => rfl⟩⟩
    obtain ⟨b, hbB, hcb⟩ := hker _ hin
    refine ⟨fun x => osub Vops (φ x) (b x), ?_, ?_⟩
    · apply isHom_of_coboundary_zero hV
      intro g₁ g₂
      rw [coboundary_osub hV, hcb g₁ g₂, oag_osub_self hV]
    · rcases hbB with ⟨B, hB0, hB⟩
      refine ⟨B, hB0, fun g => ?_⟩
      dsimp only
      rw [oag_osub_osub_right hV]
      exact hB g
  · intro hclose f ⟨_, hfB, ⟨φ, hfcb⟩⟩
    have hφ : IsQuasimorphism Gops Vops φ := by
      rcases hfB with ⟨B, hB0, hB⟩
      refine ⟨B, hB0, fun g h => ?_⟩
      rw [← hfcb g h]
      exact hB g h
    obtain ⟨h, hh, hb⟩ := hclose φ hφ
    refine ⟨fun x => osub Vops (φ x) (h x), hb, fun g₁ g₂ => ?_⟩
    rw [coboundary_osub hV, coboundary_of_isHom hV hh g₁ g₂, oag_osub_zero hV, hfcb g₁ g₂]

lemma qm_one_absLe {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hG : IsGroup Gops) (hV : IsOrdAbGrp Vops) {φ : G → V} {B : V}
    (hB : ∀ g h : G, absLe Vops (coboundary Gops Vops φ g h) B) :
    absLe Vops (φ Gops.one) B := by
  have h1 := hB Gops.one Gops.one
  have heq : coboundary Gops Vops φ Gops.one Gops.one = φ Gops.one := by
    dsimp [coboundary, osub]
    rw [hG.one_mul, hV.add_assoc, hV.add_neg_cancel, hV.add_zero]
  rwa [heq] at h1

lemma qm_add_inv_absLe {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hG : IsGroup Gops) (hV : IsOrdAbGrp Vops) {φ : G → V} {B : V}
    (hB : ∀ g h : G, absLe Vops (coboundary Gops Vops φ g h) B) (g : G) :
    absLe Vops (Vops.add (φ g) (φ (Gops.inv g))) (Vops.add B B) := by
  have h1 := hB g (Gops.inv g)
  have h2 := qm_one_absLe hG hV hB
  have heq : Vops.add (coboundary Gops Vops φ g (Gops.inv g)) (φ Gops.one) =
      Vops.add (φ g) (φ (Gops.inv g)) := by
    dsimp [coboundary]
    rw [hG.mul_inv_cancel, oag_osub_add_cancel hV]
  rw [← heq]
  exact oag_absLe_add hV h1 h2

lemma qm_mul_diff_absLe {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hV : IsOrdAbGrp Vops) {φ : G → V} {B : V}
    (hB : ∀ g h : G, absLe Vops (coboundary Gops Vops φ g h) B) (g h : G) :
    absLe Vops (osub Vops (φ (Gops.mul g h)) (Vops.add (φ g) (φ h))) B := by
  have h1 := oag_absLe_neg hV (hB g h)
  dsimp [coboundary] at h1
  rwa [oag_neg_osub hV] at h1

lemma qm_comm_absLe {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hG : IsGroup Gops) (hV : IsOrdAbGrp Vops) {φ : G → V} {B : V}
    (hB : ∀ g h : G, absLe Vops (coboundary Gops Vops φ g h) B) (a b : G) :
    absLe Vops (φ (comm Gops a b)) (nsmul Vops 7 B) := by
  have ha := qm_add_inv_absLe hG hV hB a
  have hb := qm_add_inv_absLe hG hV hB b
  have h1 := qm_mul_diff_absLe hV hB a b
  have h2 := qm_mul_diff_absLe hV hB (Gops.mul a b) (Gops.inv a)
  have h3 := qm_mul_diff_absLe hV hB (Gops.mul (Gops.mul a b) (Gops.inv a)) (Gops.inv b)
  rw [← oag_osub_add_right_cancel hV _ _ (φ (Gops.inv a))] at h1
  rw [← oag_osub_add_right_cancel hV _ _ (φ (Gops.inv b))] at h1 h2
  have h12 := oag_absLe_add hV h2 h1
  rw [oag_osub_add_osub hV] at h12
  have h123 := oag_absLe_add hV h3 h12
  rw [oag_osub_add_osub hV] at h123
  have h4 := oag_absLe_add hV h123 (oag_absLe_add hV ha hb)
  have heq : Vops.add (Vops.add (Vops.add (φ a) (φ b)) (φ (Gops.inv a))) (φ (Gops.inv b)) =
      Vops.add (Vops.add (φ a) (φ (Gops.inv a))) (Vops.add (φ b) (φ (Gops.inv b))) := by
    rw [hV.add_assoc (φ a) (φ b), hV.add_comm (φ b) (φ (Gops.inv a)),
        ← hV.add_assoc (φ a), hV.add_assoc (Vops.add (φ a) (φ (Gops.inv a)))]
  rw [heq, oag_osub_add_cancel hV] at h4
  have hns : Vops.add (Vops.add B (Vops.add B B)) (Vops.add (Vops.add B B) (Vops.add B B)) =
      nsmul Vops 7 B := by
    simp only [nsmul, hV.add_zero, hV.add_assoc]
  rwa [hns] at h4

lemma qm_prod_comm_absLe {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hG : IsGroup Gops) (hV : IsOrdAbGrp Vops) {φ : G → V} {B : V}
    (hB : ∀ g h : G, absLe Vops (coboundary Gops Vops φ g h) B)
    {k : Nat} {x : G} (hx : IsProdOfCommutators Gops k x) :
    absLe Vops (φ x) (nsmul Vops (8 * k + 1) B) := by
  induction hx with
  | zero =>
      simpa [nsmul, hV.add_zero] using qm_one_absLe hG hV hB
  | @succ k x a b _ ih =>
      have hcomm := qm_comm_absLe hG hV hB a b
      have hcb := qm_mul_diff_absLe hV hB (comm Gops a b) x
      have hsum := oag_absLe_add hV hcb (oag_absLe_add hV hcomm ih)
      rw [oag_osub_add_cancel hV] at hsum
      have hbd : Vops.add B (Vops.add (nsmul Vops 7 B) (nsmul Vops (8 * k + 1) B)) =
          nsmul Vops (8 * (k + 1) + 1) B := by
        rw [← oag_nsmul_add_nat hV 7 (8 * k + 1) B]
        have hnat : 8 * (k + 1) + 1 = (7 + (8 * k + 1)) + 1 := by omega
        rw [hnat]
        rfl
      rwa [hbd] at hsum

lemma qm_gpow_absLe {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hG : IsGroup Gops) (hV : IsOrdAbGrp Vops) {φ : G → V} {B : V}
    (hB : ∀ g h : G, absLe Vops (coboundary Gops Vops φ g h) B)
    (g : G) (n : Nat) :
    absLe Vops (osub Vops (φ (gpow Gops g n)) (nsmul Vops n (φ g))) (nsmul Vops (n + 1) B) := by
  induction n with
  | zero =>
      simp only [gpow, nsmul]
      rw [oag_osub_zero hV, hV.add_zero]
      exact qm_one_absLe hG hV hB
  | succ n ih =>
      have hcb := qm_mul_diff_absLe hV hB g (gpow Gops g n)
      rw [← oag_osub_add_left_cancel hV _ _ (φ g)] at ih
      have hdiff := oag_absLe_add hV hcb ih
      rw [oag_osub_add_osub hV] at hdiff
      have hbd : Vops.add B (nsmul Vops (n + 1) B) = nsmul Vops (n + 2) B := rfl
      rw [hbd] at hdiff
      exact hdiff

theorem part2 {G V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (hG : IsGroup Gops) (hV : IsOrdAbGrp Vops) :
    (IsUniformlyPerfect Gops → ComparisonKernelTrivial Gops Vops) ∧
    (HasBoundedExponent Gops → ComparisonKernelTrivial Gops Vops) := by
  constructor
  · intro hUP
    rw [part1 Gops Vops hG hV]
    intro φ ⟨B, hB0, hB⟩
    rcases hUP with ⟨K, hK⟩
    refine ⟨fun _ => Vops.zero, fun _ _ => (hV.zero_add _).symm,
      nsmul Vops (8 * K + 1) B, oag_nsmul_nonneg hV _ hB0, fun g => ?_⟩
    dsimp only
    rw [oag_osub_zero hV]
    obtain ⟨k, hk, hprod⟩ := hK g
    have h1 := qm_prod_comm_absLe hG hV hB hprod
    have hmono : 8 * k + 1 ≤ 8 * K + 1 := by omega
    exact oag_absLe_mono hV h1 (oag_nsmul_mono_nat hV hmono hB0)
  · intro hBE
    rw [part1 Gops Vops hG hV]
    intro φ ⟨B, hB0, hB⟩
    rcases hBE with ⟨N, hN, hpow⟩
    refine ⟨fun _ => Vops.zero, fun _ _ => (hV.zero_add _).symm,
      nsmul Vops 3 B, oag_nsmul_nonneg hV 3 hB0, fun g => ?_⟩
    dsimp only
    rw [oag_osub_zero hV]
    have hpow_g := qm_gpow_absLe hG hV hB g N
    rw [hpow g] at hpow_g
    have hone := qm_one_absLe hG hV hB
    have hsub := oag_absLe_osub hV hone hpow_g
    have heq : osub Vops (φ Gops.one) (osub Vops (φ Gops.one) (nsmul Vops N (φ g))) =
        nsmul Vops N (φ g) := oag_osub_osub_right hV _ _
    rw [heq] at hsub
    have hbd : Vops.add B (nsmul Vops (N + 1) B) = nsmul Vops (N + 2) B := rfl
    rw [hbd] at hsub
    have hmono : N + 2 ≤ N * 3 := by omega
    have hle : absLe Vops (nsmul Vops N (φ g)) (nsmul Vops N (nsmul Vops 3 B)) := by
      rw [← oag_nsmul_mul hV]
      exact oag_absLe_mono hV hsub (oag_nsmul_mono_nat hV hmono hB0)
    exact oag_absLe_of_absLe_nsmul hV N hN hle

lemma gpow_conj {G : Type} {Gops : GroupOps G} (hG : IsGroup Gops) (a b : G) (n : Nat) :
    Gops.mul (Gops.mul a (gpow Gops b n)) (Gops.inv a) =
      gpow Gops (Gops.mul (Gops.mul a b) (Gops.inv a)) n := by
  induction n with
  | zero =>
      simp only [gpow]
      rw [hG.mul_one, hG.mul_inv_cancel]
  | succ n ih =>
      simp only [gpow, ← ih]
      calc
        Gops.mul (Gops.mul a (Gops.mul b (gpow Gops b n))) (Gops.inv a)
          = Gops.mul (Gops.mul (Gops.mul a b) (gpow Gops b n)) (Gops.inv a) := by
              rw [hG.mul_assoc a b]
        _ = Gops.mul (Gops.mul (Gops.mul (Gops.mul a b) Gops.one) (gpow Gops b n)) (Gops.inv a) := by
              rw [hG.mul_one]
        _ = Gops.mul (Gops.mul (Gops.mul (Gops.mul a b) (Gops.mul (Gops.inv a) a)) (gpow Gops b n)) (Gops.inv a) := by
              rw [hG.inv_mul_cancel]
        _ = Gops.mul (Gops.mul (Gops.mul a b) (Gops.inv a)) (Gops.mul (Gops.mul a (gpow Gops b n)) (Gops.inv a)) := by
              simp only [hG.mul_assoc]

lemma gpow_mul_comm {G : Type} {Gops : GroupOps G} (hG : IsGroup Gops)
    (hAb : IsAbelian Gops) (g₁ g₂ : G) (n : Nat) :
    gpow Gops (Gops.mul g₁ g₂) n = Gops.mul (gpow Gops g₁ n) (gpow Gops g₂ n) := by
  induction n with
  | zero =>
      simp only [gpow]
      rw [hG.one_mul]
  | succ n ih =>
      simp only [gpow, ih]
      calc
        Gops.mul (Gops.mul g₁ g₂) (Gops.mul (gpow Gops g₁ n) (gpow Gops g₂ n))
          = Gops.mul g₁ (Gops.mul (Gops.mul g₂ (gpow Gops g₁ n)) (gpow Gops g₂ n)) := by
              simp only [hG.mul_assoc]
        _ = Gops.mul g₁ (Gops.mul (Gops.mul (gpow Gops g₁ n) g₂) (gpow Gops g₂ n)) := by
              rw [hAb g₂ (gpow Gops g₁ n)]
        _ = Gops.mul (Gops.mul g₁ (gpow Gops g₁ n)) (Gops.mul g₂ (gpow Gops g₂ n)) := by
              simp only [hG.mul_assoc]

lemma hqm_conj {G V : Type} {Gops : GroupOps G} {Vops : OrdAbOps V}
    (hG : IsGroup Gops) (hV : IsOrdAbGrp Vops) {φ : G → V}
    (hH : IsHomogeneousQM Gops Vops φ) (a b : G) :
    φ (Gops.mul (Gops.mul a b) (Gops.inv a)) = φ b := by
  rcases hH with ⟨⟨B, hB0, hB⟩, hhom, hinv⟩
  apply oag_eq_of_osub_eq_zero hV
  have hBB : Vops.le Vops.zero (Vops.add B B) := by
    simpa [hV.zero_add] using oag_add_le_add hV hB0 hB0
  apply oag_eq_zero_of_absLe_nsmul hV _ (Vops.add B B) hBB
  intro n
  rw [oag_nsmul_osub hV, ← hhom _ n, ← hhom _ n, ← gpow_conj hG a b n]
  have h1 := qm_mul_diff_absLe hV hB a (gpow Gops b n)
  have h2 := qm_mul_diff_absLe hV hB (Gops.mul a (gpow Gops b n)) (Gops.inv a)
  rw [← oag_osub_add_right_cancel hV _ _ (φ (Gops.inv a))] at h1
  have hsum := oag_absLe_add hV h2 h1
  rw [oag_osub_add_osub hV] at hsum
  have heq : Vops.add (Vops.add (φ a) (φ (gpow Gops b n))) (φ (Gops.inv a)) = φ (gpow Gops b n) := by
    rw [hinv a, hV.add_assoc (φ a), hV.add_comm (φ (gpow Gops b n)) (Vops.neg (φ a)),
        ← hV.add_assoc (φ a), hV.add_neg_cancel, hV.zero_add]
  rwa [heq] at hsum

theorem part3 {G V : Type} (Gops : GroupOps G) (Vops : OrdAbOps V)
    (hG : IsGroup Gops) (hV : IsOrdAbGrp Vops) :
    (∀ φ : G → V, IsHomogeneousQM Gops Vops φ →
      ∀ a b : G, φ (Gops.mul (Gops.mul a b) (Gops.inv a)) = φ b) ∧
    (IsAbelian Gops → ∀ φ : G → V, IsHomogeneousQM Gops Vops φ → IsHom Gops Vops φ) ∧
    (HasVanishingScl Gops → ∀ φ : G → V, IsHomogeneousQM Gops Vops φ →
      ∀ g : G, φ g = Vops.zero) := by
  refine ⟨fun φ hH => hqm_conj hG hV hH, ?_, ?_⟩
  · intro hAb φ ⟨⟨B, hB0, hB⟩, hhom, _⟩ g₁ g₂
    symm
    apply oag_eq_of_osub_eq_zero hV
    apply oag_eq_zero_of_absLe_nsmul hV _ B hB0
    intro n
    rw [oag_nsmul_osub hV, oag_nsmul_add hV, ← hhom g₁ n, ← hhom g₂ n,
        ← hhom (Gops.mul g₁ g₂) n, gpow_mul_comm hG hAb g₁ g₂ n]
    exact hB (gpow Gops g₁ n) (gpow Gops g₂ n)
  · intro hScl φ hH g
    have hconj := hqm_conj hG hV hH
    rcases hH with ⟨⟨B, hB0, hB⟩, hhom, hinv⟩
    have hcomm_bd : ∀ a b : G, absLe Vops (φ (comm Gops a b)) B := by
      intro a b
      have hcb := hB (Gops.mul (Gops.mul a b) (Gops.inv a)) (Gops.inv b)
      have heq : coboundary Gops Vops φ (Gops.mul (Gops.mul a b) (Gops.inv a)) (Gops.inv b) =
          Vops.neg (φ (comm Gops a b)) := by
        dsimp [coboundary, S_mo_338000.comm, osub]
        rw [hconj a b, hinv b, hV.add_neg_cancel, hV.zero_add]
      rw [heq] at hcb
      simpa [oag_neg_neg hV] using oag_absLe_neg hV hcb
    have hprod_bd : ∀ {k : Nat} {x : G}, IsProdOfCommutators Gops k x →
        absLe Vops (φ x) (nsmul Vops (2 * k) B) := by
      intro k x hx
      induction hx with
      | zero =>
          have hzero : φ Gops.one = Vops.zero := by
            have := hhom g 0
            simpa [gpow, nsmul] using this
          rw [hzero]
          exact oag_absLe_zero hV (hV.le_refl Vops.zero)
      | @succ k x a b _ ih =>
          have hc := hcomm_bd a b
          have hcb := qm_mul_diff_absLe hV hB (comm Gops a b) x
          have hsum := oag_absLe_add hV hcb (oag_absLe_add hV hc ih)
          rw [oag_osub_add_cancel hV] at hsum
          have hbd : Vops.add B (Vops.add B (nsmul Vops (2 * k) B)) =
              nsmul Vops (2 * (k + 1)) B := by
            have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
            rw [h1]
            rfl
          rwa [hbd] at hsum
    apply oag_eq_zero_of_absLe_nsmul hV _ B hB0
    intro m
    cases m with
    | zero =>
        simp only [nsmul]
        exact oag_absLe_zero hV hB0
    | succ m' =>
        let m := m' + 1
        have hm : 2 * m ≥ 1 := by omega
        obtain ⟨n, k, hn, hprod, hlt⟩ := hScl g (2 * m) hm
        have hp := hprod_bd hprod
        rw [hhom g n] at hp
        have hmul := oag_absLe_nsmul hV m hp
        rw [← oag_nsmul_mul hV m n, Nat.mul_comm m n, oag_nsmul_mul hV n m] at hmul
        rw [← oag_nsmul_mul hV m (2 * k)] at hmul
        have hle : m * (2 * k) ≤ n := by
          rw [Nat.mul_left_comm]
          exact Nat.le_of_lt (by simpa [Nat.mul_assoc] using hlt)
        have hmono := oag_absLe_mono hV hmul (oag_nsmul_mono_nat hV hle hB0)
        exact oag_absLe_of_absLe_nsmul hV n hn hmono

end Part1To3

section Part4

lemma int_nsmul_eq (n : Nat) (x : Int) : nsmul intOrdAbOps n x = (n : Int) * x := by
  induction n with
  | zero => simp [nsmul, intOrdAbOps]
  | succ n ih =>
      change Int.add x (nsmul intOrdAbOps n x) = ((n + 1 : Nat) : Int) * x
      rw [ih]
      change x + (n : Int) * x = ((n + 1 : Nat) : Int) * x
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

lemma intOrdAbOps_isOrdAbGrp : IsOrdAbGrp intOrdAbOps where
  add_assoc a b c := Int.add_assoc a b c
  zero_add a := Int.zero_add a
  add_zero a := Int.add_zero a
  add_neg_cancel a := Int.add_right_neg a
  add_comm a b := Int.add_comm a b
  le_refl a := Int.le_refl a
  le_trans a b c := Int.le_trans
  le_antisymm a b := Int.le_antisymm
  le_total a b := Int.le_total a b
  add_le_add_left a b c h := Int.add_le_add_left h c
  archimedean x y hx hy h := by
    change (0 : Int) ≤ x at hx
    change (0 : Int) ≤ y at hy
    by_contra hne
    change x ≠ (0 : Int) at hne
    have hx1 : (1 : Int) ≤ x := by omega
    have hn := h (y.toNat + 1)
    rw [int_nsmul_eq] at hn
    change ((y.toNat + 1 : Nat) : Int) * x ≤ y at hn
    have hmul : ((y.toNat + 1 : Nat) : Int) * 1 ≤ ((y.toNat + 1 : Nat) : Int) * x :=
      Int.mul_le_mul_of_nonneg_left hx1 (by omega)
    omega

lemma s3_isGroup : IsGroup s3Ops where
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_inv_cancel a := by cases a <;> rfl

lemma s3_not_abelian : ¬ IsAbelian s3Ops := by
  intro h
  have h1 := h .r .s
  cases h1

lemma s3_bounded_exponent : HasBoundedExponent s3Ops := by
  refine ⟨6, by omega, fun g => ?_⟩
  cases g <;> rfl

theorem part4 :
    IsOrdAbGrp intOrdAbOps ∧ IsGroup s3Ops ∧ ¬ IsAbelian s3Ops ∧
      HasBoundedExponent s3Ops ∧ ComparisonKernelTrivial s3Ops intOrdAbOps :=
  ⟨intOrdAbOps_isOrdAbGrp, s3_isGroup, s3_not_abelian, s3_bounded_exponent,
    (part2 s3Ops intOrdAbOps s3_isGroup intOrdAbOps_isOrdAbGrp).2 s3_bounded_exponent⟩

end Part4

section Part5

lemma f2LetterInv_inv (x : F2Letter) : f2LetterInv (f2LetterInv x) = x := by
  cases x <;> rfl

lemma f2LetterInv_inj {x y : F2Letter} (h : f2LetterInv x = f2LetterInv y) : x = y := by
  have := congrArg f2LetterInv h
  simpa [f2LetterInv_inv] using this

lemma isReduced_tail {x : F2Letter} {xs : List F2Letter}
    (h : isReduced (x :: xs) = true) : isReduced xs = true := by
  cases xs with
  | nil => rfl
  | cons y ys =>
      simp only [isReduced, Bool.and_eq_true] at h
      exact h.2

lemma isReduced_f2Cons (x : F2Letter) (w : List F2Letter) (hw : isReduced w = true) :
    isReduced (f2Cons x w) = true := by
  cases w with
  | nil => rfl
  | cons y ys =>
      dsimp [f2Cons]
      by_cases h : (y == f2LetterInv x) = true
      · simp [h, isReduced_tail hw]
      · simp only [h, Bool.false_eq_true, ↓reduceIte, isReduced, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨?_, hw⟩
        intro heq
        apply h
        simp [heq]

lemma isReduced_f2Reduce (w : List F2Letter) : isReduced (f2Reduce w) = true := by
  induction w with
  | nil => rfl
  | cons x xs ih => exact isReduced_f2Cons x _ ih

lemma f2Reduce_eq_self (w : List F2Letter) (hw : isReduced w = true) : f2Reduce w = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      have hxs : isReduced xs = true := isReduced_tail hw
      simp only [f2Reduce, ih hxs]
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hw
          dsimp [f2Cons]
          have hne : (y == f2LetterInv x) = false := by
            simp [hw.1]
          simp [hne]

lemma f2Cons_inv_self (x : F2Letter) (w : List F2Letter) (hw : isReduced w = true) :
    f2Cons x (f2Cons (f2LetterInv x) w) = w := by
  cases w with
  | nil => simp [f2Cons, f2LetterInv_inv]
  | cons y ys =>
      dsimp [f2Cons]
      by_cases hy : (y == f2LetterInv (f2LetterInv x)) = true
      · have hyx : y = x := by
          simp only [beq_iff_eq, f2LetterInv_inv] at hy
          exact hy
        subst hyx
        simp only [f2LetterInv_inv, beq_self_eq_true, ↓reduceIte]
        cases ys with
        | nil => rfl
        | cons z zs =>
            simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hw
            dsimp [f2Cons]
            have hne : (z == f2LetterInv y) = false := by simp [hw.1]
            simp [hne]
      · simp only [hy, Bool.false_eq_true, ↓reduceIte, f2Cons, beq_self_eq_true]

lemma f2Reduce_f2Cons_append (x : F2Letter) (u v : List F2Letter) :
    f2Reduce (f2Cons x u ++ v) = f2Reduce (x :: (u ++ v)) := by
  cases u with
  | nil => rfl
  | cons y ys =>
      dsimp [f2Cons]
      by_cases hy : (y == f2LetterInv x) = true
      · have hyx : y = f2LetterInv x := by simp only [beq_iff_eq] at hy; exact hy
        subst hyx
        simp only [beq_self_eq_true, ↓reduceIte, List.cons_append, f2Reduce]
        symm
        exact f2Cons_inv_self x _ (isReduced_f2Reduce _)
      · simp [hy]

lemma f2Reduce_append_left (u v : List F2Letter) :
    f2Reduce (f2Reduce u ++ v) = f2Reduce (u ++ v) := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
      simp only [f2Reduce, List.cons_append]
      rw [f2Reduce_f2Cons_append, f2Reduce, ih]

lemma f2Reduce_append_right (u v : List F2Letter) :
    f2Reduce (u ++ f2Reduce v) = f2Reduce (u ++ v) := by
  induction u with
  | nil => exact f2Reduce_eq_self _ (isReduced_f2Reduce v)
  | cons x xs ih => simp only [List.cons_append, f2Reduce, ih]

lemma f2InvList_cons (x : F2Letter) (w : List F2Letter) :
    f2InvList (x :: w) = f2InvList w ++ [f2LetterInv x] := by
  simp [f2InvList, List.reverse_cons, List.map_append]

lemma f2InvList_inv (w : List F2Letter) : f2InvList (f2InvList w) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      rw [f2InvList_cons]
      simp only [f2InvList, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.map_append, List.map_cons, List.map_nil, f2LetterInv_inv]
      change x :: f2InvList (f2InvList xs) = x :: xs
      rw [ih]

lemma isReduced_append_two (l : List F2Letter) (a b : F2Letter) :
    isReduced ((l ++ [a]) ++ [b]) = true ↔ isReduced (l ++ [a]) = true ∧ b ≠ f2LetterInv a := by
  induction l with
  | nil =>
      simp [isReduced]
  | cons c cs ih =>
      cases cs with
      | nil =>
          simp only [List.cons_append, List.nil_append, isReduced, Bool.and_eq_true,
            decide_eq_true_eq, and_true, true_and, and_comm]
      | cons d ds =>
          simp only [List.cons_append] at ih
          simp only [List.cons_append, isReduced, Bool.and_eq_true, decide_eq_true_eq]
          rw [ih]
          simp only [and_assoc]

lemma isReduced_f2InvList (w : List F2Letter) (hw : isReduced w = true) :
    isReduced (f2InvList w) = true := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      rw [f2InvList_cons]
      cases xs with
      | nil => rfl
      | cons y ys =>
          have hxs : isReduced (y :: ys) = true := isReduced_tail hw
          have ih' := ih hxs
          rw [f2InvList_cons] at ih' ⊢
          rw [isReduced_append_two]
          refine ⟨ih', ?_⟩
          simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hw
          intro heq
          apply hw.1
          rw [f2LetterInv_inv] at heq
          exact heq.symm

lemma f2Reduce_inv_mul (u : List F2Letter) : f2Reduce (f2InvList u ++ u) = [] := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
      rw [f2InvList_cons, List.append_assoc, List.singleton_append]
      rw [← f2Reduce_append_right (f2InvList xs) (f2LetterInv x :: x :: xs)]
      have hc : f2Reduce (f2LetterInv x :: x :: xs) = f2Reduce xs := by
        simp only [f2Reduce]
        simpa [f2LetterInv_inv] using f2Cons_inv_self (f2LetterInv x) _ (isReduced_f2Reduce xs)
      rw [hc, f2Reduce_append_right, ih]

lemma f2Reduce_mul_inv (u : List F2Letter) : f2Reduce (u ++ f2InvList u) = [] := by
  have h := f2Reduce_inv_mul (f2InvList u)
  rwa [f2InvList_inv] at h

def f2Ops : GroupOps F2 where
  mul u v := ⟨f2Reduce (u.val ++ v.val), isReduced_f2Reduce _⟩
  one := ⟨[], rfl⟩
  inv u := ⟨f2InvList u.val, isReduced_f2InvList u.val u.property⟩

lemma f2Ops_isF2Ops : IsF2Ops f2Ops := ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩

lemma f2Ops_isGroup : IsGroup f2Ops where
  mul_assoc a b c := by
    apply Subtype.ext
    dsimp [f2Ops]
    rw [f2Reduce_append_left, List.append_assoc, ← f2Reduce_append_right]
  one_mul a := by
    apply Subtype.ext
    dsimp [f2Ops]
    exact f2Reduce_eq_self _ a.property
  mul_one a := by
    apply Subtype.ext
    dsimp [f2Ops]
    rw [List.append_nil]
    exact f2Reduce_eq_self _ a.property
  inv_mul_cancel a := by
    apply Subtype.ext
    exact f2Reduce_inv_mul a.val
  mul_inv_cancel a := by
    apply Subtype.ext
    exact f2Reduce_mul_inv a.val

lemma f2Ops_not_abelian : ¬ IsAbelian f2Ops := by
  intro h
  let a : F2 := ⟨[.a], rfl⟩
  let b : F2 := ⟨[.b], rfl⟩
  have h1 := congrArg Subtype.val (h a b)
  dsimp [f2Ops, f2Reduce, f2Cons, f2LetterInv] at h1
  cases h1

lemma brooksPairScore_bound (x y : F2Letter) :
    absLe intOrdAbOps (brooksPairScore x y) 1 := by
  change (-1 : Int) ≤ brooksPairScore x y ∧ brooksPairScore x y ≤ (1 : Int)
  cases x <;> cases y <;> decide

lemma brooksPairScore_inv (x y : F2Letter) :
    brooksPairScore (f2LetterInv y) (f2LetterInv x) = - brooksPairScore x y := by
  cases x <;> cases y <;> rfl

lemma brooksCount_append_bound (u v : List F2Letter) :
    absLe intOrdAbOps (brooksCount (u ++ v) - (brooksCount u + brooksCount v)) 1 := by
  induction u with
  | nil =>
      simp only [List.nil_append, brooksCount]
      change (-1 : Int) ≤ brooksCount v - (0 + brooksCount v) ∧
        brooksCount v - (0 + brooksCount v) ≤ (1 : Int)
      omega
  | cons a u' ih =>
      cases u' with
      | nil =>
          cases v with
          | nil =>
              simp only [List.singleton_append, brooksCount]
              change (-1 : Int) ≤ (0 : Int) - (0 + 0) ∧ (0 : Int) - (0 + 0) ≤ (1 : Int)
              omega
          | cons b v' =>
              simp only [List.singleton_append, brooksCount]
              have heq : brooksPairScore a b + brooksCount (b :: v') - (0 + brooksCount (b :: v')) =
                  brooksPairScore a b := by omega
              rw [heq]
              exact brooksPairScore_bound a b
      | cons b u'' =>
          simp only [List.cons_append, brooksCount] at ih ⊢
          have heq :
              brooksPairScore a b + brooksCount (b :: (u'' ++ v)) -
                (brooksPairScore a b + brooksCount (b :: u'') + brooksCount v)
              = brooksCount ((b :: u'') ++ v) - (brooksCount (b :: u'') + brooksCount v) := by
            simp only [List.cons_append]
            omega
          rw [heq]
          exact ih

lemma brooksCount_append_two (u : List F2Letter) (a b : F2Letter) :
    brooksCount (u ++ [a, b]) = brooksCount (u ++ [a]) + brooksPairScore a b := by
  induction u with
  | nil =>
      simp [brooksCount]
  | cons c cs ih =>
      cases cs with
      | nil =>
          simp [brooksCount]
      | cons d ds =>
          simp only [List.cons_append, brooksCount] at ih ⊢
          omega

lemma brooksCount_f2InvList_aux (w : List F2Letter) :
    brooksCount (f2InvList w) = - brooksCount w ∧
    (∀ h : F2Letter, ∀ t : List F2Letter, w = h :: t →
      ∀ z : F2Letter, brooksCount (f2InvList w ++ [z]) =
        - brooksCount w + brooksPairScore (f2LetterInv h) z) := by
  induction w with
  | nil =>
      exact ⟨rfl, fun _ _ h _ => by cases h⟩
  | cons x xs ih =>
      rcases ih with ⟨ih1, ih2⟩
      cases xs with
      | nil =>
          refine ⟨by simp [f2InvList, brooksCount], fun h t heq z => ?_⟩
          cases heq
          simp [f2InvList, brooksCount]
      | cons y ys =>
          have h1 : brooksCount (f2InvList (x :: y :: ys)) = - brooksCount (x :: y :: ys) := by
            rw [f2InvList_cons]
            rw [ih2 y ys rfl (f2LetterInv x), brooksPairScore_inv]
            simp only [brooksCount]
            omega
          refine ⟨h1, fun h t heq z => ?_⟩
          cases heq
          rw [f2InvList_cons, List.append_assoc]
          change brooksCount (f2InvList (y :: ys) ++ [f2LetterInv x, z]) = _
          rw [brooksCount_append_two, ih2 y ys rfl (f2LetterInv x), brooksPairScore_inv]
          simp only [brooksCount]
          omega

lemma brooksCount_f2InvList (w : List F2Letter) :
    brooksCount (f2InvList w) = - brooksCount w :=
  (brooksCount_f2InvList_aux w).1

lemma isReduced_of_append_singleton (u : List F2Letter) (x : F2Letter)
    (h : isReduced (u ++ [x]) = true) : isReduced u = true := by
  induction u with
  | nil => rfl
  | cons a as ih =>
      cases as with
      | nil => rfl
      | cons b bs =>
          simp only [List.cons_append, isReduced, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
          exact ⟨h.1, ih h.2⟩

lemma isReduced_append_of_neq (u : List F2Letter) (x y : F2Letter) (v : List F2Letter)
    (hu : isReduced (u ++ [x]) = true) (hv : isReduced (y :: v) = true)
    (hne : y ≠ f2LetterInv x) :
    isReduced ((u ++ [x]) ++ (y :: v)) = true := by
  induction u with
  | nil =>
      simp [isReduced, hne, hv]
  | cons a as ih =>
      cases as with
      | nil =>
          simp only [List.cons_append, List.nil_append, isReduced, Bool.and_eq_true,
            decide_eq_true_eq] at hu ⊢
          exact ⟨hu.1, hne, hv⟩
      | cons b bs =>
          simp only [List.cons_append, isReduced, Bool.and_eq_true, decide_eq_true_eq] at hu ⊢
          exact ⟨hu.1, ih hu.2⟩

lemma f2_cancel_decomp (r : List F2Letter) :
    ∀ u v : List F2Letter, u.reverse = r → isReduced u = true → isReduced v = true →
      ∃ u' c v' : List F2Letter, u = u' ++ c ∧ v = f2InvList c ++ v' ∧
        f2Reduce (u ++ v) = u' ++ v' := by
  induction r with
  | nil =>
      intro u v hu _ hv
      have hu_nil : u = [] := List.reverse_eq_nil_iff.mp hu
      subst hu_nil
      exact ⟨[], [], v, rfl, rfl, f2Reduce_eq_self v hv⟩
  | cons x r' ih =>
      intro u v hu_rev hu hv
      have hu_eq : u = r'.reverse ++ [x] := by
        have := congrArg List.reverse hu_rev
        simpa [List.reverse_cons] using this
      subst hu_eq
      have hu0_rev : r'.reverse.reverse = r' := List.reverse_reverse r'
      have hu0 : isReduced r'.reverse = true := isReduced_of_append_singleton r'.reverse x hu
      cases v with
      | nil =>
          exact ⟨r'.reverse ++ [x], [], [], by simp, rfl, by
            rw [List.append_nil]
            exact f2Reduce_eq_self _ hu⟩
      | cons y v0 =>
          by_cases hxy : y = f2LetterInv x
          · subst hxy
            have hv0 : isReduced v0 = true := isReduced_tail hv
            obtain ⟨u', c0, v', h1, h2, h3⟩ := ih r'.reverse v0 hu0_rev hu0 hv0
            refine ⟨u', c0 ++ [x], v', ?_, ?_, ?_⟩
            · rw [h1, List.append_assoc]
            · rw [f2InvList, List.reverse_append, List.reverse_cons, List.reverse_nil,
                  List.nil_append, List.map_append, List.map_cons, List.map_nil,
                  List.singleton_append, List.cons_append]
              change f2LetterInv x :: v0 = f2LetterInv x :: (f2InvList c0 ++ v')
              rw [← h2]
            · rw [List.append_assoc, ← f2Reduce_append_right r'.reverse ([x] ++ f2LetterInv x :: v0)]
              have hmid : f2Reduce ([x] ++ f2LetterInv x :: v0) = f2Reduce v0 := by
                simp only [List.singleton_append, f2Reduce]
                exact f2Cons_inv_self x _ (isReduced_f2Reduce v0)
              rw [hmid, f2Reduce_append_right, h3]
          · have hred : isReduced ((r'.reverse ++ [x]) ++ (y :: v0)) = true :=
              isReduced_append_of_neq r'.reverse x y v0 hu hv hxy
            exact ⟨r'.reverse ++ [x], [], y :: v0, by simp, rfl, f2Reduce_eq_self _ hred⟩

lemma brooks_isQuasimorphism :
    IsQuasimorphism f2Ops intOrdAbOps (fun w => brooksCount w.val) := by
  refine ⟨3, by change (0 : Int) ≤ 3; omega, fun u v => ?_⟩
  obtain ⟨u', c, v', hu, hv, hred⟩ :=
    f2_cancel_decomp u.val.reverse u.val v.val rfl u.property v.property
  have h1 := brooksCount_append_bound u' c
  have h2 := brooksCount_append_bound (f2InvList c) v'
  have h3 := brooksCount_append_bound u' v'
  rw [brooksCount_f2InvList] at h2
  have hcb :
      coboundary f2Ops intOrdAbOps (fun w => brooksCount w.val) u v =
        (brooksCount (u' ++ c) - (brooksCount u' + brooksCount c)) +
        (brooksCount (f2InvList c ++ v') - (- brooksCount c + brooksCount v')) -
        (brooksCount (u' ++ v') - (brooksCount u' + brooksCount v')) := by
    change brooksCount u.val + brooksCount v.val + -(brooksCount (f2Reduce (u.val ++ v.val))) = _
    rw [hred, ← hu, ← hv]
    omega
  rw [hcb]
  rcases h1 with ⟨h1l, h1r⟩
  rcases h2 with ⟨h2l, h2r⟩
  rcases h3 with ⟨h3l, h3r⟩
  change (-1 : Int) ≤ _ at h1l h2l h3l
  change _ ≤ (1 : Int) at h1r h2r h3r
  change (-3 : Int) ≤ _ ∧ _ ≤ (3 : Int)
  omega

lemma isHom_f2_gpow {h : F2 → Int} (hh : IsHom f2Ops intOrdAbOps h) (g : F2) (n : Nat) :
    h (gpow f2Ops g n) = (n : Int) * h g := by
  induction n with
  | zero =>
      have h0 : h f2Ops.one = 0 := by
        have := hh f2Ops.one f2Ops.one
        have h1 : f2Ops.mul f2Ops.one f2Ops.one = f2Ops.one := f2Ops_isGroup.one_mul f2Ops.one
        rw [h1] at this
        change h f2Ops.one = h f2Ops.one + h f2Ops.one at this
        omega
      simpa [gpow] using h0
  | succ n ih =>
      simp only [gpow]
      rw [hh g (gpow f2Ops g n), ih]
      change h g + (n : Int) * h g = ((n + 1 : Nat) : Int) * h g
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul, Int.add_comm]

lemma gpow_single_val (x : F2Letter) (hx : isReduced [x] = true) (n : Nat) :
    (gpow f2Ops ⟨[x], hx⟩ n).val = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [gpow]
      change f2Reduce ([x] ++ (gpow f2Ops ⟨[x], hx⟩ n).val) = x :: List.replicate n x
      rw [ih]
      cases n with
      | zero => rfl
      | succ n' =>
          have hred : isReduced (x :: x :: List.replicate n' x) = true := by
            clear ih
            induction n' with
            | zero => cases x <;> rfl
            | succ k ihk =>
                simp only [List.replicate_succ, isReduced, Bool.and_eq_true, decide_eq_true_eq] at ihk ⊢
                refine ⟨by cases x <;> decide, ihk⟩
          exact f2Reduce_eq_self _ hred

lemma brooksCount_replicate (x : F2Letter) (n : Nat) :
    brooksCount (List.replicate n x) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ n' =>
          simp only [List.replicate_succ, brooksCount] at ih ⊢
          have hs : brooksPairScore x x = 0 := by cases x <;> rfl
          omega

def abList : Nat → List F2Letter
  | 0 => []
  | n + 1 => .a :: .b :: abList n

lemma isReduced_abList (n : Nat) : isReduced (abList n) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ k =>
          simp only [abList, isReduced, Bool.and_eq_true, decide_eq_true_eq] at ih ⊢
          exact ⟨by decide, by decide, ih⟩

lemma gpow_ab_val (n : Nat) :
    (gpow f2Ops ⟨[.a, .b], rfl⟩ n).val = abList n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [gpow]
      change f2Reduce ([.a, .b] ++ (gpow f2Ops ⟨[.a, .b], rfl⟩ n).val) = abList (n + 1)
      rw [ih]
      have heq : [.a, .b] ++ abList n = abList (n + 1) := rfl
      rw [heq]
      exact f2Reduce_eq_self _ (isReduced_abList (n + 1))

lemma brooksCount_abList (n : Nat) : brooksCount (abList n) = (n : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      cases n with
      | zero => rfl
      | succ k =>
          simp only [abList, brooksCount] at ih ⊢
          have h1 : brooksPairScore .a .b = 1 := rfl
          have h2 : brooksPairScore .b .a = 0 := rfl
          rw [h1, h2]
          omega

lemma brooks_multiple_not_boundedCoboundary (m : Int) (hm : m ≠ 0) :
    ¬ IsBoundedCoboundary f2Ops intOrdAbOps
        (fun g h => m * coboundary f2Ops intOrdAbOps (fun w => brooksCount w.val) g h) := by
  intro ⟨b, ⟨B, hB0, hB⟩, hcb⟩
  let ψ : F2 → Int := fun w => m * brooksCount w.val - b w
  have hψ : IsHom f2Ops intOrdAbOps ψ := by
    intro g₁ g₂
    have heq := hcb g₁ g₂
    change m * (brooksCount g₁.val + brooksCount g₂.val + -(brooksCount (f2Ops.mul g₁ g₂).val)) =
      b g₁ + b g₂ + -(b (f2Ops.mul g₁ g₂)) at heq
    change ψ (f2Ops.mul g₁ g₂) = ψ g₁ + ψ g₂
    dsimp [ψ]
    have hmul : m * (brooksCount g₁.val + brooksCount g₂.val + -(brooksCount (f2Ops.mul g₁ g₂).val)) =
        m * brooksCount g₁.val + m * brooksCount g₂.val - m * brooksCount (f2Ops.mul g₁ g₂).val := by
      rw [Int.mul_add, Int.mul_add, Int.mul_neg]
      omega
    omega
  let ga : F2 := ⟨[.a], rfl⟩
  let gb : F2 := ⟨[.b], rfl⟩
  let gab : F2 := ⟨[.a, .b], rfl⟩
  have hgab_eq : f2Ops.mul ga gb = gab := by
    apply Subtype.ext
    rfl
  have h_bound : ∀ w : F2, -B ≤ ψ w - m * brooksCount w.val ∧ ψ w - m * brooksCount w.val ≤ B := by
    intro w
    have hw := hB w
    change -B ≤ b w ∧ b w ≤ B at hw
    dsimp [ψ]
    omega
  have hψa : ψ ga = 0 := by
    by_contra hne
    let N := B.toNat + 1
    have h1 := h_bound (gpow f2Ops ga N)
    rw [isHom_f2_gpow hψ ga N, gpow_single_val .a rfl N, brooksCount_replicate] at h1
    change (0 : Int) ≤ B at hB0
    have hN : (N : Int) > B := by omega
    have hmul : (N : Int) ≤ (N : Int) * (if ψ ga ≥ 0 then ψ ga else -ψ ga) := by
      have hpos : (1 : Int) ≤ (if ψ ga ≥ 0 then ψ ga else -ψ ga) := by split <;> omega
      have := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ (N : Int))
      simpa using this
    split at hmul
    · omega
    · rw [Int.mul_neg] at hmul
      omega
  have hψb : ψ gb = 0 := by
    by_contra hne
    let N := B.toNat + 1
    have h1 := h_bound (gpow f2Ops gb N)
    rw [isHom_f2_gpow hψ gb N, gpow_single_val .b rfl N, brooksCount_replicate] at h1
    change (0 : Int) ≤ B at hB0
    have hN : (N : Int) > B := by omega
    have hmul : (N : Int) ≤ (N : Int) * (if ψ gb ≥ 0 then ψ gb else -ψ gb) := by
      have hpos : (1 : Int) ≤ (if ψ gb ≥ 0 then ψ gb else -ψ gb) := by split <;> omega
      have := Int.mul_le_mul_of_nonneg_left hpos (by omega : (0 : Int) ≤ (N : Int))
      simpa using this
    split at hmul
    · omega
    · rw [Int.mul_neg] at hmul
      omega
  have hψab : ψ gab = 0 := by
    rw [← hgab_eq, hψ ga gb, hψa, hψb]
    rfl
  let N := B.toNat + 1
  have h1 := h_bound (gpow f2Ops gab N)
  rw [isHom_f2_gpow hψ gab N, hψab, gpow_ab_val N, brooksCount_abList N, Int.mul_zero] at h1
  change (0 : Int) ≤ B at hB0
  have hN : (N : Int) > B := by omega
  have hpos : (1 : Int) ≤ (if m ≥ 0 then m else -m) := by split <;> omega
  have hmul : (N : Int) ≤ (if m ≥ 0 then m else -m) * (N : Int) := by
    have := Int.mul_le_mul_of_nonneg_right hpos (by omega : (0 : Int) ≤ (N : Int))
    simpa using this
  split at hmul
  · omega
  · rw [Int.neg_mul] at hmul
    omega

theorem part5 :
    ∃ ops : GroupOps F2,
      IsF2Ops ops ∧ IsGroup ops ∧ ¬ IsAbelian ops ∧
      IsQuasimorphism ops intOrdAbOps (fun w => brooksCount w.val) ∧
      ¬ CloseToHom ops intOrdAbOps (fun w => brooksCount w.val) ∧
      ¬ ComparisonKernelTrivial ops intOrdAbOps ∧
      (∀ k₁ k₂ : Int, k₁ ≠ k₂ →
        ¬ IsBoundedCoboundary ops intOrdAbOps
            (fun g h => (k₁ - k₂) * coboundary ops intOrdAbOps (fun w => brooksCount w.val) g h)) := by
  refine ⟨f2Ops, f2Ops_isF2Ops, f2Ops_isGroup, f2Ops_not_abelian, brooks_isQuasimorphism, ?_, ?_, ?_⟩
  · intro hclose
    have hnot := brooks_multiple_not_boundedCoboundary 1 (by decide)
    apply hnot
    rcases hclose with ⟨h, hh, hb⟩
    refine ⟨fun w => brooksCount w.val - h w, hb, fun g₁ g₂ => ?_⟩
    have := @coboundary_osub F2 Int f2Ops intOrdAbOps intOrdAbOps_isOrdAbGrp
      (fun w => brooksCount w.val) h g₁ g₂
    rw [coboundary_of_isHom intOrdAbOps_isOrdAbGrp hh g₁ g₂, oag_osub_zero intOrdAbOps_isOrdAbGrp] at this
    change 1 * _ = _
    rw [Int.one_mul]
    exact this.symm
  · intro hker
    have hnot := brooks_multiple_not_boundedCoboundary 1 (by decide)
    apply hnot
    have hin : InComparisonKernel f2Ops intOrdAbOps
        (coboundary f2Ops intOrdAbOps (fun w => brooksCount w.val)) :=
      ⟨coboundary_isTwoCocycle f2Ops_isGroup intOrdAbOps_isOrdAbGrp _,
       brooks_isQuasimorphism,
       ⟨fun w => brooksCount w.val, fun _ _ => rfl⟩⟩
    obtain ⟨b, hb, hcb⟩ := hker _ hin
    refine ⟨b, hb, fun g₁ g₂ => ?_⟩
    change 1 * _ = _
    rw [Int.one_mul]
    exact hcb g₁ g₂
  · intro k₁ k₂ hk
    exact brooks_multiple_not_boundedCoboundary (k₁ - k₂) (by omega)

end Part5

end OMA.P_mo_338000

theorem OMA.solution : type_of% @OMA.S_mo_338000.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_338000.part4, OMA.P_mo_338000.part5⟩
  · intro G V Gops Vops hG hV
    exact OMA.P_mo_338000.part1 Gops Vops hG hV
  · intro G V Gops Vops hG hV
    exact OMA.P_mo_338000.part2 Gops Vops hG hV
  · intro G V Gops Vops hG hV
    exact OMA.P_mo_338000.part3 Gops Vops hG hV
