import OMAStatements.S_mo_307270
import Mathlib

open OMA.S_mo_307270

namespace OMA.P_mo_307270

def group (M : ZMod) : AddCommGroup M.carrier where
  zero := M.zero
  add := M.add
  neg := M.neg
  add_assoc := M.add_assoc
  add_comm := M.add_comm
  zero_add := M.zero_add
  add_zero x := (M.add_comm x M.zero).trans (M.zero_add x)
  neg_add_cancel x := (M.add_comm _ _).trans (M.add_neg x)
  nsmul := @nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩
  zsmul := @zsmulRec _ ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec _ ⟨M.zero⟩ ⟨M.add⟩)

lemma commutator (M : ZMod) (N : Nambu3Alg M) (x y a b z : M.carrier) :
    M.sub (fundOp N x y (fundOp N a b z)) (fundOp N a b (fundOp N x y z)) =
      M.add (fundOp N (N.br x y a) b z) (fundOp N a (N.br x y b) z) := by
  letI := group M
  have h := sub_eq_zero.mp (show _ - _ = (0 : M.carrier) from N.fi x y a b z)
  unfold fundOp
  change N.br x y (N.br a b z) - N.br a b (N.br x y z) =
    N.br (N.br x y a) b z + N.br a (N.br x y b) z
  rw [h]
  change N.br (N.br x y a) b z + (N.br a (N.br x y b) z + N.br a b (N.br x y z)) -
    N.br a b (N.br x y z) = N.br (N.br x y a) b z + N.br a (N.br x y b) z
  abel

lemma perturb (M : ZMod) (N : Nambu3Alg M) (V : ZMod) (d : ZLinMap V M)
    (η : M.carrier → M.carrier → M.carrier → V.carrier)
    (central : ∀ x y u, N.br x y (d.toFun u) = M.zero)
    (ha : ∀ x₁ x₂ y z, η (M.add x₁ x₂) y z = V.add (η x₁ y z) (η x₂ y z))
    (hs : ∀ c x y z, η (M.smul c x) y z = V.smul c (η x y z))
    (h12 : ∀ x y z, η y x z = V.neg (η x y z))
    (h23 : ∀ x y z, η x z y = V.neg (η x y z)) :
    ∃ H : HomotopyNambu3Alg M V, H.d = d ∧
      ∀ x y z, H.l3 x y z = M.add (N.br x y z) (d.toFun (η x y z)) := by
  letI := group M
  letI := group V
  let f : V.carrier →+ M.carrier :=
    { toFun := d.toFun, map_add' := d.map_add
      map_zero' := by
        have h := d.map_add V.zero V.zero
        rw [V.zero_add] at h
        exact (add_left_cancel ((add_zero (d.toFun V.zero)).trans h)).symm }
  have dn (u : V.carrier) : d.toFun (V.neg u) = M.neg (d.toFun u) := f.map_neg u
  have da (u v : V.carrier) : d.toFun (V.add u v) = M.add (d.toFun u) (d.toFun v) := d.map_add u v
  have flip (u v : M.carrier) : M.add (M.neg u) (M.neg v) = M.neg (M.add u v) := by
    change -u + -v = -(u + v)
    abel
  let B x y z := M.add (N.br x y z) (d.toFun (η x y z))
  have e₁ (x y z : M.carrier) (u : V.carrier) :
      N.br (M.add x (d.toFun u)) y z = N.br x y z := by
    rw [N.br_add_1, N.br_skew_12 y (d.toFun u) z,
      N.br_skew_23 y z (d.toFun u), central]
    change N.br x y z + -(-(0 : M.carrier)) = N.br x y z
    simp
  have e₂ (x y z : M.carrier) (u : V.carrier) :
      N.br x (M.add y (d.toFun u)) z = N.br x y z := by
    rw [N.br_skew_12 _ x, e₁, ← N.br_skew_12]
  have e₃ (x y z : M.carrier) (u : V.carrier) :
      N.br x y (M.add z (d.toFun u)) = N.br x y z := by
    rw [N.br_skew_23 x _ y, e₂, ← N.br_skew_23]
  refine ⟨{
    d := d
    l3 := B
    l5 := fun x y a b c => V.sub (η x y (B a b c))
      (V.add (η (B x y a) b c) (V.add (η a (B x y b) c) (η a b (B x y c))))
    l3_add_1 := ?_
    l3_smul_1 := ?_
    l3_skew_12 := ?_
    l3_skew_23 := ?_
    hfi := ?_ }, rfl, fun _ _ _ => rfl⟩
  · intro x₁ x₂ y z
    dsimp only [B]
    rw [N.br_add_1, ha, da]
    change (N.br x₁ y z + N.br x₂ y z) + (d.toFun (η x₁ y z) + d.toFun (η x₂ y z)) =
      (N.br x₁ y z + d.toFun (η x₁ y z)) + (N.br x₂ y z + d.toFun (η x₂ y z))
    abel
  · intro c x y z
    simp only [B, hs, N.br_smul_1, d.map_smul, M.smul_add]
  · intro x y z
    dsimp only [B]
    rw [h12 x y z, N.br_skew_12 x y z, dn, flip]
  · intro x y z
    dsimp only [B]
    rw [h23 x y z, N.br_skew_23 x y z, dn, flip]
  · intro x y a b c
    have h := sub_eq_zero.mp (show _ - _ = (0 : M.carrier) from N.fi x y a b c)
    let p := η x y (B a b c)
    let q := η (B x y a) b c
    let r := η a (B x y b) c
    let s := η a b (B x y c)
    change M.sub (M.add (N.br x y (B a b c)) (d.toFun p))
      (M.add (M.add (N.br (B x y a) b c) (d.toFun q))
        (M.add (M.add (N.br a (B x y b) c) (d.toFun r))
          (M.add (N.br a b (B x y c)) (d.toFun s)))) = f (p - (q + (r + s)))
    have E₁ : N.br (B x y a) b c = N.br (N.br x y a) b c := e₁ _ _ _ _
    have E₂ : N.br a (B x y b) c = N.br a (N.br x y b) c := e₂ _ _ _ _
    have E₃ : N.br a b (B x y c) = N.br a b (N.br x y c) := e₃ _ _ _ _
    have E₄ : N.br x y (B a b c) = N.br x y (N.br a b c) := e₃ _ _ _ _
    rw [E₁, E₂, E₃, E₄, h, map_sub, map_add, map_add]
    let A := N.br (N.br x y a) b c
    let C := N.br a (N.br x y b) c
    let D := N.br a b (N.br x y c)
    change (A + (C + D) + d.toFun p) -
      ((A + d.toFun q) + ((C + d.toFun r) + (D + d.toFun s))) =
      d.toFun p - (d.toFun q + (d.toFun r + d.toFun s))
    abel

def vec (n : Nat) : ZMod where
  carrier := IntVec n
  zero := fun _ => 0
  add x y := fun i => x i + y i
  neg x := fun i => -x i
  smul c x := fun i => c * x i
  add_assoc _ _ _ := by funext i; ring
  add_comm _ _ := by funext i; ring
  zero_add _ := by funext i; ring
  add_neg _ := by funext i; ring
  smul_add _ _ _ := by funext i; ring
  add_smul _ _ _ := by funext i; ring
  mul_smul _ _ _ := by funext i; ring
  one_smul _ := by funext i; ring

def ints : ZMod where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· * ·)
  add_assoc _ _ _ := by ring
  add_comm _ _ := by ring
  zero_add _ := by ring
  add_neg _ := by ring
  smul_add _ _ _ := by ring
  add_smul _ _ _ := by ring
  mul_smul _ _ _ := by ring
  one_smul _ := by ring

set_option maxHeartbeats 2000000 in
def strict : Nambu3Alg (vec 4) where
  br := nambuA4
  br_add_1 _ _ _ _ := by funext i; fin_cases i <;> simp [nambuA4, det3, drop4, vec] <;> ring
  br_smul_1 _ _ _ _ := by funext i; fin_cases i <;> simp [nambuA4, det3, drop4, vec] <;> ring
  br_skew_12 _ _ _ := by funext i; fin_cases i <;> simp [nambuA4, det3, drop4, vec] <;> ring
  br_skew_23 _ _ _ := by funext i; fin_cases i <;> simp [nambuA4, det3, drop4, vec] <;> ring
  fi _ _ _ _ _ := by
    funext i
    fin_cases i <;> simp [fiDefect, ZMod.sub, nambuA4, det3, drop4, vec] <;> ring

def seed (x y z : IntVec 4) : IntVec 4 := fun i =>
  if i = 0 then det3 (drop4 3 x) (drop4 3 y) (drop4 3 z)
  else if i = 2 then det3 (drop4 2 x) (drop4 2 y) (drop4 2 z) else 0

def twice (v : IntVec 4) : IntVec 4 := fun i => 2 * v i

set_option maxHeartbeats 2000000 in
def weak : HomotopyNambu3Alg (vec 4) (vec 4) where
  d := ⟨twice, by intros; funext i; simp [twice, vec]; ring,
    by intros; funext i; simp [twice, vec]; ring⟩
  l3 x y z := twice (seed x y z)
  l5 x y a b c := twice (fiDefect (vec 4) seed x y a b c)
  l3_add_1 _ _ _ _ := by funext i; fin_cases i <;> simp [twice, seed, det3, drop4, vec] <;> ring
  l3_smul_1 _ _ _ _ := by funext i; fin_cases i <;> simp [twice, seed, det3, drop4, vec] <;> ring
  l3_skew_12 _ _ _ := by funext i; fin_cases i <;> simp [twice, seed, det3, drop4, vec] <;> ring
  l3_skew_23 _ _ _ := by funext i; fin_cases i <;> simp [twice, seed, det3, drop4, vec] <;> ring
  hfi _ _ _ _ _ := by
    funext i
    fin_cases i <;> simp [fiDefect, ZMod.sub, twice, seed, det3, drop4, vec] <;> ring

def lie : StrongHomotopyLie2Alg (vec 3) ints where
  d := ⟨fun _ _ => 0, by intros; rfl, by intros; funext i; simp [vec]⟩
  l2 := cross3
  l3 := det3
  l2_add_1 _ _ _ := by funext i; fin_cases i <;> simp [cross3, vec] <;> ring
  l2_smul_1 _ _ _ := by funext i; fin_cases i <;> simp [cross3, vec] <;> ring
  l2_skew _ _ := by funext i; fin_cases i <;> simp [cross3, vec] <;> ring
  l3_add_1 _ _ _ _ := by simp [det3, vec, ints]; ring
  l3_smul_1 _ _ _ _ := by simp [det3, vec, ints]; ring
  l3_skew_12 _ _ _ := by simp [det3, ints]; ring
  l3_skew_23 _ _ _ := by simp [det3, ints]; ring
  hjac _ _ _ := by funext i; fin_cases i <;> simp [cross3, vec] <;> ring
  l_infty_4 _ _ _ _ := by simp [cross3, det3, ints]; ring

end OMA.P_mo_307270

open OMA.P_mo_307270

theorem OMA.solution : type_of% @OMA.S_mo_307270.main := by
  refine ⟨commutator, ?_, perturb, ?_, ?_⟩
  · refine ⟨vec 4, strict, id, fun _ _ h => h, fun v => ⟨v, rfl⟩, fun _ _ _ => rfl, ?_⟩
    intro h
    have hh := congrFun h (3 : Fin 4)
    exact (show (-1 : Int) ≠ 0 by decide) hh
  · refine ⟨vec 4, vec 4, weak, ?_, ?_, ?_⟩
    · intro u v h
      funext i
      have hh := congrFun h i
      change 2 * u i = 2 * v i at hh
      omega
    · refine ⟨stdBasis 0, fun u h => ?_⟩
      have hh := congrFun h (0 : Fin 4)
      change 2 * u 0 = 1 at hh
      omega
    · refine ⟨stdBasis 1, stdBasis 2, stdBasis 0, stdBasis 1, stdBasis 3, fun h => ?_⟩
      have hh := congrFun h (2 : Fin 4)
      exact (show (-4 : Int) ≠ 0 by decide) hh
  · exact ⟨vec 3, ints, lie, id, id, fun _ _ h => h, fun v => ⟨v, rfl⟩,
      fun _ _ => rfl, fun _ _ _ => rfl, rfl⟩
