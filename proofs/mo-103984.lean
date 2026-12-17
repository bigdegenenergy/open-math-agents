import OMAStatements.S_mo_103984
import Mathlib

open OMA.S_mo_103984

namespace OMA.P_mo_103984

variable {G A : Type} [Group G] [CommGroup A] {n : Nat}

theorem prodFin_eq (m : Nat) (f : Fin m → A) : prodFin m f = ∏ i, f i := by
  induction m with
  | zero => simp [prodFin]
  | succ m ih => rw [prodFin, ih, Fin.prod_univ_castSucc]

theorem mu_one (D : TransferData G A n) : D.μ 1 = 1 := by
  have h := D.μ_mul D.one_mem D.one_mem
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem mu_inv (D : TransferData G A n) {a : G} (ha : D.K a) : D.μ a⁻¹ = (D.μ a)⁻¹ := by
  have h := D.μ_mul ha (D.inv_mem ha)
  rw [mul_inv_cancel, mu_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem mu_mul3 (D : TransferData G A n) {a b c : G} (ha : D.K a) (hb : D.K b) (hc : D.K c) :
    D.μ (a * b * c) = D.μ a * D.μ b * D.μ c := by
  rw [D.μ_mul (D.mul_mem ha hb) hc, D.μ_mul ha hb]

theorem act_eq (D : TransferData G A n) {g : G} {i j : Fin n}
    (h : D.K (D.T i * g * (D.T j)⁻¹)) : D.act g i = j := by
  apply D.coset_unique
  have h1 := D.mul_mem (D.inv_mem (D.act_spec g i)) h
  convert h1 using 1
  group

theorem act_one (D : TransferData G A n) (i : Fin n) : D.act 1 i = i := by
  apply act_eq
  convert D.one_mem using 1
  group

theorem act_mul (D : TransferData G A n) (g h : G) (i : Fin n) :
    D.act (g * h) i = D.act h (D.act g i) := by
  apply act_eq
  convert D.mul_mem (D.act_spec g i) (D.act_spec h (D.act g i)) using 1
  group

theorem cocycle_mul (D : TransferData G A n) (i : Fin n) (g h : G) :
    cocycle D i (g * h) = cocycle D i g * cocycle D (D.act g i) h := by
  unfold cocycle
  rw [act_mul]
  group

theorem act_inv_act (D : TransferData G A n) (g : G) (i : Fin n) :
    D.act g⁻¹ (D.act g i) = i := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem act_act_inv (D : TransferData G A n) (g : G) (i : Fin n) :
    D.act g (D.act g⁻¹ i) = i := by
  rw [← act_mul, inv_mul_cancel, act_one]

theorem ind_mono (D : TransferData G A n) (g : G) : IsMonomialMat (inducedMonomial D g) := by
  refine ⟨fun i j h => ?_, fun j => ⟨D.act g⁻¹ j, act_act_inv D g j⟩⟩
  change D.act g i = D.act g j at h
  have := congrArg (D.act g⁻¹) h
  rwa [act_inv_act, act_inv_act] at this

theorem ind_one (D : TransferData G A n) : inducedMonomial D 1 = monomialOne := by
  unfold inducedMonomial monomialOne
  congr 1
  · funext i; exact act_one D i
  · funext i; unfold cocycle; rw [act_one, mul_one, mul_inv_cancel, mu_one]

theorem ind_mul (D : TransferData G A n) (g h : G) :
    inducedMonomial D (g * h) = monomialMul (inducedMonomial D g) (inducedMonomial D h) := by
  unfold inducedMonomial monomialMul
  congr 1
  · funext i; exact act_mul D g h i
  · funext i
    rw [cocycle_mul]
    exact D.μ_mul (D.act_spec g i) (D.act_spec h (D.act g i))

theorem det_mul (M N : MonomialMat A n) (hM : IsMonomialMat M) :
    monomialDet (monomialMul M N) = monomialDet M * monomialDet N := by
  unfold monomialDet monomialMul
  simp only [prodFin_eq, Finset.prod_mul_distrib]
  congr 1
  have hb : Function.Bijective M.perm := ⟨fun i j h => hM.1 i j h, hM.2⟩
  exact Fintype.prod_bijective M.perm hb _ _ (fun _ => rfl)

theorem det_one : monomialDet (monomialOne : MonomialMat A n) = 1 := by
  unfold monomialDet monomialOne
  rw [prodFin_eq]
  simp

theorem transfer_mul (D : TransferData G A n) (g h : G) :
    transfer D (g * h) = transfer D g * transfer D h := by
  show monomialDet (inducedMonomial D (g * h)) =
    monomialDet (inducedMonomial D g) * monomialDet (inducedMonomial D h)
  rw [ind_mul, det_mul _ _ (ind_mono D g)]

theorem transfer_one (D : TransferData G A n) : transfer D 1 = 1 := by
  show monomialDet (inducedMonomial D 1) = 1
  rw [ind_one, det_one]

theorem transfer_inv (D : TransferData G A n) (g : G) :
    transfer D g⁻¹ = (transfer D g)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by rw [← transfer_mul, mul_inv_cancel, transfer_one])

theorem transfer_comm (D : TransferData G A n) (g h : G) :
    transfer D (g * h * g⁻¹ * h⁻¹) = 1 := by
  rw [transfer_mul, transfer_mul, transfer_mul, transfer_inv, transfer_inv,
    mul_right_comm (transfer D g), mul_inv_cancel, one_mul, mul_inv_cancel]

theorem ind_eq_one_iff (D : TransferData G A n) (g : G) :
    inducedMonomial D g = monomialOne ↔ CoreGL D g := by
  constructor
  · intro h
    have hp : ∀ i, D.act g i = i := fun i => congrFun (congrArg MonomialMat.perm h) i
    have hd : ∀ i, D.μ (cocycle D i g) = 1 := fun i => congrFun (congrArg MonomialMat.diag h) i
    intro x
    obtain ⟨i, hi⟩ := D.coset_cover x
    have hc : D.K (D.T i * g * (D.T i)⁻¹) := by
      have := D.act_spec g i
      rwa [hp i] at this
    have hd' : D.μ (D.T i * g * (D.T i)⁻¹) = 1 := by
      have := hd i
      unfold cocycle at this
      rwa [hp i] at this
    have e : x * g * x⁻¹ = (x * (D.T i)⁻¹) * (D.T i * g * (D.T i)⁻¹) * (x * (D.T i)⁻¹)⁻¹ := by
      group
    rw [e, mu_mul3 D hi hc (D.inv_mem hi), mu_inv D hi, hd', mul_one, mul_inv_cancel]
    exact ⟨D.mul_mem (D.mul_mem hi hc) (D.inv_mem hi), rfl⟩
  · intro hc
    have hp : ∀ i, D.act g i = i := fun i => act_eq D (hc (D.T i)).1
    unfold inducedMonomial monomialOne
    congr 1
    · funext i; exact hp i
    · funext i; unfold cocycle; rw [hp i]; exact (hc (D.T i)).2

theorem core_transfer (D : TransferData G A n) (g : G) (hc : CoreGL D g) : transfer D g = 1 := by
  show monomialDet (inducedMonomial D g) = 1
  rw [(ind_eq_one_iff D g).2 hc, det_one]

theorem equiv_iff (D1 D2 : TransferData G A n) :
    (∃ M : MonomialMat A n, IsMonomialMat M ∧
        ∀ g, monomialMul M (inducedMonomial D1 g) = monomialMul (inducedMonomial D2 g) M) ↔
      (∃ x : G, (∀ k, D2.K k ↔ D1.K (x * k * x⁻¹)) ∧
        (∀ k, D2.K k → D2.μ k = D1.μ (x * k * x⁻¹))) := by
  constructor
  · rintro ⟨M, hM, h⟩
    have hp : ∀ g i, D1.act g (M.perm i) = M.perm (D2.act g i) :=
      fun g i => congrFun (congrArg MonomialMat.perm (h g)) i
    have hd : ∀ g i, M.diag i * D1.μ (cocycle D1 (M.perm i) g) =
        D2.μ (cocycle D2 i g) * M.diag (D2.act g i) :=
      fun g i => congrFun (congrArg MonomialMat.diag (h g)) i
    obtain ⟨i0, -⟩ := D2.coset_cover 1
    have fwd : ∀ k, D2.K k → D2.act ((D2.T i0)⁻¹ * k * D2.T i0) i0 = i0 ∧
        D1.act ((D2.T i0)⁻¹ * k * D2.T i0) (M.perm i0) = M.perm i0 := by
      intro k hk
      have h1 : D2.act ((D2.T i0)⁻¹ * k * D2.T i0) i0 = i0 := by
        apply act_eq
        convert hk using 1
        group
      exact ⟨h1, by rw [hp, h1]⟩
    refine ⟨D1.T (M.perm i0) * (D2.T i0)⁻¹, fun k => ⟨fun hk => ?_, fun hk => ?_⟩, fun k hk => ?_⟩
    · obtain ⟨-, h2⟩ := fwd k hk
      have := D1.act_spec ((D2.T i0)⁻¹ * k * D2.T i0) (M.perm i0)
      rw [h2] at this
      convert this using 1
      group
    · have e1 : D1.act ((D2.T i0)⁻¹ * k * D2.T i0) (M.perm i0) = M.perm i0 := by
        apply act_eq
        convert hk using 1
        group
      have e2 : D2.act ((D2.T i0)⁻¹ * k * D2.T i0) i0 = i0 :=
        hM.1 _ _ (by rw [← hp, e1])
      have := D2.act_spec ((D2.T i0)⁻¹ * k * D2.T i0) i0
      rw [e2] at this
      convert this using 1
      group
    · obtain ⟨h1, h2⟩ := fwd k hk
      have := hd ((D2.T i0)⁻¹ * k * D2.T i0) i0
      unfold cocycle at this
      rw [h1, h2] at this
      have ea : D1.T (M.perm i0) * ((D2.T i0)⁻¹ * k * D2.T i0) * (D1.T (M.perm i0))⁻¹ =
          D1.T (M.perm i0) * (D2.T i0)⁻¹ * k * (D1.T (M.perm i0) * (D2.T i0)⁻¹)⁻¹ := by group
      have eb : D2.T i0 * ((D2.T i0)⁻¹ * k * D2.T i0) * (D2.T i0)⁻¹ = k := by group
      rw [ea, eb, mul_comm (M.diag i0)] at this
      exact (mul_right_cancel this).symm
  · rintro ⟨x, hK, hμ⟩
    have hc : ∀ i, ∃ j, D1.K (x * D2.T i * (D1.T j)⁻¹) := fun i => D1.coset_cover _
    choose σ hσ using hc
    have hperm : ∀ g i, D1.act g (σ i) = σ (D2.act g i) := by
      intro g i
      apply act_eq
      have h2 : D1.K (x * cocycle D2 i g * x⁻¹) := (hK _).1 (D2.act_spec g i)
      have := D1.mul_mem (D1.mul_mem (D1.inv_mem (hσ i)) h2) (hσ (D2.act g i))
      convert this using 1
      unfold cocycle
      group
    refine ⟨⟨σ, fun i => D1.μ (x * D2.T i * (D1.T (σ i))⁻¹)⟩, ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      change σ i = σ j at hij
      apply D2.coset_unique
      rw [hK]
      have := D1.mul_mem (hσ i) (D1.inv_mem (hσ j))
      rw [hij] at this
      convert this using 1
      group
    · intro j
      obtain ⟨i, hi⟩ := D2.coset_cover (x⁻¹ * D1.T j)
      refine ⟨i, ?_⟩
      apply D1.coset_unique
      have h1 := (hK _).1 hi
      have := D1.mul_mem (D1.inv_mem (hσ i)) (D1.inv_mem h1)
      convert this using 1
      group
    · intro g
      unfold monomialMul inducedMonomial
      congr 1
      · funext i; exact hperm g i
      · funext i
        simp only [cocycle]
        have hk2 := D2.act_spec g i
        rw [hμ _ hk2]
        have e : x * (D2.T i * g * (D2.T (D2.act g i))⁻¹) * x⁻¹ =
            (x * D2.T i * (D1.T (σ i))⁻¹) * (D1.T (σ i) * g * (D1.T (D1.act g (σ i)))⁻¹) *
              (x * D2.T (D2.act g i) * (D1.T (σ (D2.act g i)))⁻¹)⁻¹ := by
          rw [hperm]; group
        rw [e, mu_mul3 D1 (hσ i) (D1.act_spec g (σ i)) (D1.inv_mem (hσ _)), mu_inv D1 (hσ _),
          inv_mul_cancel_right]

/-! Z/4Z example -/

def k4 : Z4 → Bool
  | .z0 => true
  | .z2 => true
  | _ => false

def T4 : Fin 2 → Z4
  | ⟨0, _⟩ => .z0
  | _ => .z1

def sw : Fin 2 → Fin 2
  | ⟨0, _⟩ => 1
  | _ => 0

def mu4 : Z4 → Z2
  | .z2 => .t
  | _ => .e

theorem cu4 : ∀ i j : Fin 2, k4 (T4 i * (T4 j)⁻¹) = true → i = j := by decide

def D4 : TransferData Z4 Z2 2 where
  K g := k4 g = true
  one_mem := rfl
  mul_mem := fun {a b} ha hb => by
    cases a <;> cases b <;> first | rfl | (simp [k4] at ha; done) | (simp [k4] at hb; done)
  inv_mem := fun {a} ha => by cases a <;> first | rfl | (simp [k4] at ha; done)
  μ := mu4
  μ_mul := fun {a b} ha hb => by
    cases a <;> cases b <;> first | rfl | (simp [k4] at ha; done) | (simp [k4] at hb; done)
  T := T4
  act g i := if k4 g then i else sw i
  act_spec := fun g i => by cases g <;> fin_cases i <;> rfl
  coset_unique := cu4
  coset_cover := fun g => by
    cases g
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]

theorem notCore4 : ¬ CoreGL D4 .z2 := by
  intro h
  have := (h .z0).2
  cases this

/-! Klein four example -/

def ka : V4 → Bool
  | .e => true
  | .a => true
  | _ => false

def kb : V4 → Bool
  | .e => true
  | .b => true
  | _ => false

def TA : Fin 2 → V4
  | ⟨0, _⟩ => .e
  | _ => .b

def TB : Fin 2 → V4
  | ⟨0, _⟩ => .e
  | _ => .a

theorem cuA : ∀ i j : Fin 2, ka (TA i * (TA j)⁻¹) = true → i = j := by decide
theorem cuB : ∀ i j : Fin 2, kb (TB i * (TB j)⁻¹) = true → i = j := by decide

def DA : TransferData V4 Z2 2 where
  K g := ka g = true
  one_mem := rfl
  mul_mem := fun {a b} ha hb => by
    cases a <;> cases b <;> first | rfl | (simp [ka] at ha; done) | (simp [ka] at hb; done)
  inv_mem := fun {a} ha => by cases a <;> first | rfl | (simp [ka] at ha; done)
  μ _ := Z2.e
  μ_mul := fun _ _ => rfl
  T := TA
  act g i := if ka g then i else sw i
  act_spec := fun g i => by cases g <;> fin_cases i <;> rfl
  coset_unique := cuA
  coset_cover := fun g => by
    cases g
    exacts [⟨0, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨1, rfl⟩]

def DB : TransferData V4 Z2 2 where
  K g := kb g = true
  one_mem := rfl
  mul_mem := fun {a b} ha hb => by
    cases a <;> cases b <;> first | rfl | (simp [kb] at ha; done) | (simp [kb] at hb; done)
  inv_mem := fun {a} ha => by cases a <;> first | rfl | (simp [kb] at ha; done)
  μ _ := Z2.e
  μ_mul := fun _ _ => rfl
  T := TB
  act g i := if kb g then i else sw i
  act_spec := fun g i => by cases g <;> fin_cases i <;> rfl
  coset_unique := cuB
  coset_cover := fun g => by
    cases g
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]

def swapM : Mat2 := fun i j => if i = j then f2z2Zero else f2z2One

theorem matA : monomialToMat2 (inducedMonomial DA .a) = mat2One := by
  funext i j; fin_cases i <;> fin_cases j <;> first | rfl | decide

theorem matB : monomialToMat2 (inducedMonomial DB .a) = swapM := by
  funext i j; fin_cases i <;> fin_cases j <;> first | rfl | decide

theorem m1 : ∀ x : Bool × Bool, f2z2Mul x f2z2One = x := by decide
theorem m0 : ∀ x : Bool × Bool, f2z2Mul x f2z2Zero = f2z2Zero := by decide
theorem m1' : ∀ x : Bool × Bool, f2z2Mul f2z2One x = x := by decide
theorem m0' : ∀ x : Bool × Bool, f2z2Mul f2z2Zero x = f2z2Zero := by decide
theorem a0 : ∀ x : Bool × Bool, f2z2Add x f2z2Zero = x := by decide
theorem a0' : ∀ x : Bool × Bool, f2z2Add f2z2Zero x = x := by decide

theorem mul_one_entry (P : Mat2) (i : Fin 2) : mat2Mul P mat2One i = P i := by
  funext j
  fin_cases j <;> simp [mat2Mul, mat2One, m1, m0, a0, a0']

theorem swap_entry (P : Mat2) : mat2Mul swapM P 0 = P 1 := by
  funext j
  simp [mat2Mul, swapM, m1', m0', a0, a0']

theorem notIso : ¬ ∃ P Q : Mat2, mat2Mul P Q = mat2One ∧ mat2Mul Q P = mat2One ∧
    ∀ g, mat2Mul P (monomialToMat2 (inducedMonomial DA g)) =
      mat2Mul (monomialToMat2 (inducedMonomial DB g)) P := by
  rintro ⟨P, Q, hPQ, -, hg⟩
  have h := hg .a
  rw [matA, matB] at h
  have hrow : P 0 = P 1 := by
    have := congrFun h 0
    rwa [mul_one_entry, swap_entry] at this
  have e : mat2Mul P Q 0 0 = mat2Mul P Q 1 0 := by
    unfold mat2Mul
    rw [hrow]
  rw [hPQ] at e
  exact absurd e (by decide)

end OMA.P_mo_103984

open OMA.P_mo_103984 in
theorem OMA.solution : type_of% @OMA.S_mo_103984.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro G A _ _ n D
    refine ⟨ind_mono D, ind_one D, ind_mul D, fun M N hM => det_mul M N hM, fun g => rfl,
      transfer_mul D, transfer_comm D, ?_⟩
    intro D' hK hμ
    have hM := (equiv_iff D D').mpr ⟨1, fun k => by simp [hK], fun k hk => by
      rw [one_mul, inv_one, mul_one]; exact (hμ k ((hK k).2 hk)).symm⟩
    refine ⟨hM, fun g => ?_⟩
    obtain ⟨M, hMm, hMg⟩ := hM
    have := congrArg monomialDet (hMg g)
    rw [det_mul _ _ hMm, det_mul _ _ (ind_mono D' g), mul_comm (monomialDet M)] at this
    exact mul_right_cancel this
  · intro G A _ _ n D g
    exact ⟨ind_eq_one_iff D g, core_transfer D g⟩
  · exact ⟨D4, .z2, rfl, notCore4⟩
  · exact ⟨DA, DB, fun g => rfl, notIso⟩
  · intro G A _ _ n D1 D2
    exact equiv_iff D1 D2
