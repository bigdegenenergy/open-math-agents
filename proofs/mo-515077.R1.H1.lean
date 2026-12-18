import OMAReductions.R_mo_515077_R1

/- Credit: @bigdegenenergy. -/

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

namespace Verify515077

private abbrev Quad (n : ℕ) := ZMod n × ZMod n × ZMod n × ZMod n

private def code {n : ℕ} (g : SL(2, ZMod n)) : Quad n :=
  (g 0 0, g 0 1, g 1 0, g 1 1)

private theorem code_inj {n : ℕ} : Function.Injective (@code n) := by
  intro g h he
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j
  · exact congrArg Prod.fst he
  · exact congrArg (fun x => x.2.1) he
  · exact congrArg (fun x => x.2.2.1) he
  · exact congrArg (fun x => x.2.2.2) he

private abbrev s (n : ℕ) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.S
private abbrev t (n : ℕ) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod n)) ModularGroup.T

private def actions {n : ℕ} (x : Quad n) : List (Quad n) :=
  let (a,b,c,d) := x
  [(-c,-d,a,b), (c,d,-a,-b), (a+c,b+d,c,d), (a-c,b-d,c,d)]

private theorem actions_code {n : ℕ} (g : SL(2, ZMod n)) :
    actions (code g) = [code (s n * g), code ((s n)⁻¹ * g), code (t n * g), code ((t n)⁻¹ * g)] := by
  have hs : ((s n : SL(2, ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) = !![0,-1;1,0] := by
    rw [map_apply_coe, ModularGroup.coe_S]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  have ht : ((t n : SL(2, ZMod n)) : Matrix (Fin 2) (Fin 2) (ZMod n)) = !![1,1;0,1] := by
    rw [map_apply_coe, ModularGroup.coe_T]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp [actions, code, coe_mul, coe_inv, hs, ht, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

private def next {n : ℕ} (l : List (Quad n)) : List (Quad n) :=
  (l ++ l.flatMap actions).dedup

private def balls (n : ℕ) : ℕ → List (Quad n)
  | 0 => [(1,0,0,1)]
  | d+1 => next (balls n d)

private def groupStep (n : ℕ) (U : Finset (SL(2, ZMod n))) : Finset (SL(2, ZMod n)) :=
  U ∪ ({s n, (s n)⁻¹, t n, (t n)⁻¹} : Finset (SL(2, ZMod n))).biUnion (fun a => U.image (a * ·))

private def groupBall (n d : ℕ) : Finset (SL(2, ZMod n)) :=
  (groupStep n)^[d] {1}

private theorem groupBall_succ (n d : ℕ) : groupBall n (d+1) = groupStep n (groupBall n d) :=
  Function.iterate_succ_apply' _ _ _

private theorem image_step {n : ℕ} (U : Finset (SL(2, ZMod n))) (l : List (Quad n))
    (h : U.image code = l.toFinset) : (groupStep n U).image code = (next l).toFinset := by
  ext y
  have hl (x : Quad n) : x ∈ l ↔ ∃ g ∈ U, code g = x := by
    rw [← List.mem_toFinset, ← h, Finset.mem_image]
  simp only [groupStep, Finset.mem_image, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_insert, Finset.mem_singleton, next, List.mem_toFinset, List.mem_dedup,
    List.mem_append, List.mem_flatMap]
  simp only [hl, exists_exists_and_eq_and, actions_code, List.mem_cons, List.not_mem_nil, or_false]
  aesop

private theorem image_ball (n d : ℕ) : (groupBall n d).image code = (balls n d).toFinset := by
  induction d with
  | zero =>
    simp [groupBall, balls, code, coe_one, Matrix.one_apply]
  | succ d ih =>
    rw [groupBall_succ, balls]
    exact image_step _ _ ih

private theorem ball_card (n d : ℕ) : (groupBall n d).card = (balls n d).length := by
  rw [← Finset.card_image_of_injective _ code_inj, image_ball]
  apply List.toFinset_card_of_nodup
  cases d with
  | zero => simp [balls]
  | succ d => exact List.nodup_dedup _

private theorem ball_subset (n d : ℕ) : groupBall n d ⊆ groupBall n (d+1) := by
  rw [groupBall_succ]
  exact Finset.subset_union_left

private def sizes (n : ℕ) : List ℕ := (List.range 11).map fun d => (balls n d).length

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 50000 in
private theorem computed (n : ℕ) (hn : 2 ≤ n) (hu : n ≤ 6) : sizes n =
    ([[1,3,5,6,6,6,6,6,6,6,6], [1,5,14,24,24,24,24,24,24,24,24],
      [1,5,15,29,40,46,48,48,48,48,48], [1,5,16,34,56,76,96,112,118,120,120],
      [1,5,16,35,61,92,122,140,144,144,144]] : List (List ℕ))[n-2]?.getD [] := by
  interval_cases n <;> decide +kernel

private theorem sizes_get (n d : ℕ) (hd : d < 11) :
    (sizes n)[d]?.getD 0 = (balls n d).length := by
  simp [sizes, hd]

end Verify515077

open Verify515077

set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_mo_515077_R1.H1 := by
  intro n hn hu
  change groupBall n 10 = groupBall n 9 ∧ ∀ d : Fin 9,
    ((groupBall n (d.val + 1)) \ (groupBall n d.val)).card = _
  have hc := computed n hn hu
  constructor
  · symm
    apply Finset.eq_of_subset_of_card_le (ball_subset n 9)
    rw [ball_card, ball_card, ← sizes_get n 10 (by decide), ← sizes_get n 9 (by decide), hc]
    interval_cases n <;> decide
  · intro d
    rw [Finset.card_sdiff_of_subset (ball_subset n d.val), ball_card, ball_card,
      ← sizes_get n (d.val+1) (by omega), ← sizes_get n d.val (by omega), hc]
    interval_cases n <;> fin_cases d <;> decide
