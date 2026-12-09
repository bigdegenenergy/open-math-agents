import OMAStatements.S_mo_459083

open OMA.S_mo_459083

private theorem pow_period (n : ℕ) :
    (2 : ZMod 3)^n = 2^(n%2) := by
  calc
    (2 : ZMod 3)^n = 2^(n%2 + 2*(n/2)) :=
      congrArg (fun k : ℕ => (2 : ZMod 3)^k) (Nat.mod_add_div n 2).symm
    _ = 2^(n%2) := by
      rw [pow_add, pow_mul]
      have h : (2 : ZMod 3)^2 = 1 := by decide
      rw [h, one_pow, mul_one]

private def g (n : ℕ) (i : Fin 3) : ZMod 3 :=
  (([n+1, 2*n, 2^n].getD i 0 : ℕ) : ZMod 3)

private theorem g_period (n : ℕ) : g n = g (n%6) := by
  have hm : (n : ZMod 3) = ((n%6 : ℕ) : ZMod 3) := by
    rw [ZMod.natCast_eq_natCast_iff']
    omega
  have hp : n%2 = (n%6)%2 := by omega
  funext i
  fin_cases i
  · change ((n+1 : ℕ) : ZMod 3) = (((n%6)+1 : ℕ) : ZMod 3)
    push_cast
    rw [hm]
  · change ((2*n : ℕ) : ZMod 3) = ((2*(n%6) : ℕ) : ZMod 3)
    push_cast
    rw [hm]
  · change ((2^n : ℕ) : ZMod 3) = ((2^(n%6) : ℕ) : ZMod 3)
    push_cast
    rw [pow_period n, pow_period (n%6), hp]

theorem OMA.solution : type_of% @OMA.S_mo_459083.main := by
  intro n hn
  by_cases h3 : n = 3
  · subst n
    change (Function.Bijective (fun i : Fin 5 => ((([4,6,8,12,20] : List ℕ).getD i 0 : ℕ) : ZMod 5))) ↔ _
    decide
  by_cases h4 : n = 4
  · subst n
    change (Function.Bijective (fun i : Fin 6 => ((([5,8,16,24,120,600] : List ℕ).getD i 0 : ℕ) : ZMod 6))) ↔ _
    decide
  simp only [facets, if_neg h3, if_neg h4]
  have hk : numPolytopes n = 3 := by simp [numPolytopes, h3, h4]
  rw [hk]
  change Function.Bijective (g n) ↔ n%6 = 3 ∨ n%6 = 5
  rw [g_period]
  have hlt : n%6 < 6 := Nat.mod_lt _ (by decide)
  generalize n%6 = r at *
  interval_cases r <;> decide
