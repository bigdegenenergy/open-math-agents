import OMAStatements.S_mo_23916

open OMA.S_mo_23916

namespace OMA.P_mo_23916

lemma step {m a e r n b v : ℕ} (h : a ^ e ≡ r [MOD m])
    (hn : e * 2 + b = n) (hv : r * r * a ^ b ≡ v [MOD m]) :
    a ^ n ≡ v [MOD m] := by
  rw [← hn, pow_add, pow_mul, pow_two]
  exact ((h.mul h).mul (Nat.ModEq.refl _)).trans hv

lemma reduceExponent {m a period e r v : ℕ}
    (hp : a ^ period ≡ 1 [MOD m]) (he : e % period = r)
    (hr : a ^ r ≡ v [MOD m]) : a ^ e ≡ v [MOD m] := by
  calc
    a ^ e = a ^ (e % period + period * (e / period)) :=
      congrArg (fun n : ℕ => a ^ n) (Nat.mod_add_div e period).symm
    _ = a ^ r * (a ^ period) ^ (e / period) := by rw [pow_add, pow_mul, he]
    _ ≡ v * 1 ^ (e / period) [MOD m] := hr.mul (hp.pow _)
    _ = v := by simp

lemma exponentResidue : 202000 ^ 102007 ≡ 86500 [MOD 622300] := by
  have h1 : 202000 ^ 1 ≡ 202000 [MOD 622300] := by norm_num [Nat.ModEq]
  have h3 : 202000 ^ 3 ≡ 571600 [MOD 622300] :=
    step (b := 1) h1 (by norm_num) (by norm_num [Nat.ModEq])
  have h6 : 202000 ^ 6 ≡ 391000 [MOD 622300] :=
    step (b := 0) h3 (by norm_num) (by norm_num [Nat.ModEq])
  have h12 : 202000 ^ 12 ≡ 559000 [MOD 622300] :=
    step (b := 0) h6 (by norm_num) (by norm_num [Nat.ModEq])
  have h24 : 202000 ^ 24 ≡ 522600 [MOD 622300] :=
    step (b := 0) h12 (by norm_num) (by norm_num [Nat.ModEq])
  have h49 : 202000 ^ 49 ≡ 541500 [MOD 622300] :=
    step (b := 1) h24 (by norm_num) (by norm_num [Nat.ModEq])
  have h99 : 202000 ^ 99 ≡ 265700 [MOD 622300] :=
    step (b := 1) h49 (by norm_num) (by norm_num [Nat.ModEq])
  have h199 : 202000 ^ 199 ≡ 86500 [MOD 622300] :=
    step (b := 1) h99 (by norm_num) (by norm_num [Nat.ModEq])
  have h398 : 202000 ^ 398 ≡ 337100 [MOD 622300] :=
    step (b := 0) h199 (by norm_num) (by norm_num [Nat.ModEq])
  have h796 : 202000 ^ 796 ≡ 73900 [MOD 622300] :=
    step (b := 0) h398 (by norm_num) (by norm_num [Nat.ModEq])
  have h1593 : 202000 ^ 1593 ≡ 437900 [MOD 622300] :=
    step (b := 1) h796 (by norm_num) (by norm_num [Nat.ModEq])
  have h3187 : 202000 ^ 3187 ≡ 514200 [MOD 622300] :=
    step (b := 1) h1593 (by norm_num) (by norm_num [Nat.ModEq])
  have h6375 : 202000 ^ 6375 ≡ 559000 [MOD 622300] :=
    step (b := 1) h3187 (by norm_num) (by norm_num [Nat.ModEq])
  have h12750 : 202000 ^ 12750 ≡ 522600 [MOD 622300] :=
    step (b := 0) h6375 (by norm_num) (by norm_num [Nat.ModEq])
  have h25501 : 202000 ^ 25501 ≡ 541500 [MOD 622300] :=
    step (b := 1) h12750 (by norm_num) (by norm_num [Nat.ModEq])
  have h51003 : 202000 ^ 51003 ≡ 265700 [MOD 622300] :=
    step (b := 1) h25501 (by norm_num) (by norm_num [Nat.ModEq])
  have h102007 : 202000 ^ 102007 ≡ 86500 [MOD 622300] :=
    step (b := 1) h51003 (by norm_num) (by norm_num [Nat.ModEq])
  exact h102007

lemma basePeriod : 113317 ^ 622300 ≡ 1 [MOD 622301] := by
  have h1 : 113317 ^ 1 ≡ 113317 [MOD 622301] := by norm_num [Nat.ModEq]
  have h2 : 113317 ^ 2 ≡ 183655 [MOD 622301] :=
    step (b := 0) h1 (by norm_num) (by norm_num [Nat.ModEq])
  have h4 : 113317 ^ 4 ≡ 444825 [MOD 622301] :=
    step (b := 0) h2 (by norm_num) (by norm_num [Nat.ModEq])
  have h9 : 113317 ^ 9 ≡ 417427 [MOD 622301] :=
    step (b := 1) h4 (by norm_num) (by norm_num [Nat.ModEq])
  have h18 : 113317 ^ 18 ≡ 398028 [MOD 622301] :=
    step (b := 0) h9 (by norm_num) (by norm_num [Nat.ModEq])
  have h37 : 113317 ^ 37 ≡ 214447 [MOD 622301] :=
    step (b := 1) h18 (by norm_num) (by norm_num [Nat.ModEq])
  have h75 : 113317 ^ 75 ≡ 20915 [MOD 622301] :=
    step (b := 1) h37 (by norm_num) (by norm_num [Nat.ModEq])
  have h151 : 113317 ^ 151 ≡ 265427 [MOD 622301] :=
    step (b := 1) h75 (by norm_num) (by norm_num [Nat.ModEq])
  have h303 : 113317 ^ 303 ≡ 85355 [MOD 622301] :=
    step (b := 1) h151 (by norm_num) (by norm_num [Nat.ModEq])
  have h607 : 113317 ^ 607 ≡ 136812 [MOD 622301] :=
    step (b := 1) h303 (by norm_num) (by norm_num [Nat.ModEq])
  have h1215 : 113317 ^ 1215 ≡ 184223 [MOD 622301] :=
    step (b := 1) h607 (by norm_num) (by norm_num [Nat.ModEq])
  have h2430 : 113317 ^ 2430 ≡ 306393 [MOD 622301] :=
    step (b := 0) h1215 (by norm_num) (by norm_num [Nat.ModEq])
  have h4861 : 113317 ^ 4861 ≡ 587087 [MOD 622301] :=
    step (b := 1) h2430 (by norm_num) (by norm_num [Nat.ModEq])
  have h9723 : 113317 ^ 9723 ≡ 470030 [MOD 622301] :=
    step (b := 1) h4861 (by norm_num) (by norm_num [Nat.ModEq])
  have h19446 : 113317 ^ 19446 ≡ 144482 [MOD 622301] :=
    step (b := 0) h9723 (by norm_num) (by norm_num [Nat.ModEq])
  have h38893 : 113317 ^ 38893 ≡ 96794 [MOD 622301] :=
    step (b := 1) h19446 (by norm_num) (by norm_num [Nat.ModEq])
  have h77787 : 113317 ^ 77787 ≡ 534034 [MOD 622301] :=
    step (b := 1) h38893 (by norm_num) (by norm_num [Nat.ModEq])
  have h155575 : 113317 ^ 155575 ≡ 231019 [MOD 622301] :=
    step (b := 1) h77787 (by norm_num) (by norm_num [Nat.ModEq])
  have h311150 : 113317 ^ 311150 ≡ 622300 [MOD 622301] :=
    step (b := 0) h155575 (by norm_num) (by norm_num [Nat.ModEq])
  have h622300 : 113317 ^ 622300 ≡ 1 [MOD 622301] :=
    step (b := 0) h311150 (by norm_num) (by norm_num [Nat.ModEq])
  exact h622300

lemma reducedResidue : 113317 ^ 86500 ≡ 151627 [MOD 622301] := by
  have h1 : 113317 ^ 1 ≡ 113317 [MOD 622301] := by norm_num [Nat.ModEq]
  have h2 : 113317 ^ 2 ≡ 183655 [MOD 622301] :=
    step (b := 0) h1 (by norm_num) (by norm_num [Nat.ModEq])
  have h5 : 113317 ^ 5 ≡ 475826 [MOD 622301] :=
    step (b := 1) h2 (by norm_num) (by norm_num [Nat.ModEq])
  have h10 : 113317 ^ 10 ≡ 476349 [MOD 622301] :=
    step (b := 0) h5 (by norm_num) (by norm_num [Nat.ModEq])
  have h21 : 113317 ^ 21 ≡ 471901 [MOD 622301] :=
    step (b := 1) h10 (by norm_num) (by norm_num [Nat.ModEq])
  have h42 : 113317 ^ 42 ≡ 140951 [MOD 622301] :=
    step (b := 0) h21 (by norm_num) (by norm_num [Nat.ModEq])
  have h84 : 113317 ^ 84 ≡ 224976 [MOD 622301] :=
    step (b := 0) h42 (by norm_num) (by norm_num [Nat.ModEq])
  have h168 : 113317 ^ 168 ≡ 593343 [MOD 622301] :=
    step (b := 0) h84 (by norm_num) (by norm_num [Nat.ModEq])
  have h337 : 113317 ^ 337 ≡ 138069 [MOD 622301] :=
    step (b := 1) h168 (by norm_num) (by norm_num [Nat.ModEq])
  have h675 : 113317 ^ 675 ≡ 37161 [MOD 622301] :=
    step (b := 1) h337 (by norm_num) (by norm_num [Nat.ModEq])
  have h1351 : 113317 ^ 1351 ≡ 258901 [MOD 622301] :=
    step (b := 1) h675 (by norm_num) (by norm_num [Nat.ModEq])
  have h2703 : 113317 ^ 2703 ≡ 245239 [MOD 622301] :=
    step (b := 1) h1351 (by norm_num) (by norm_num [Nat.ModEq])
  have h5406 : 113317 ^ 5406 ≡ 509277 [MOD 622301] :=
    step (b := 0) h2703 (by norm_num) (by norm_num [Nat.ModEq])
  have h10812 : 113317 ^ 10812 ≡ 451949 [MOD 622301] :=
    step (b := 0) h5406 (by norm_num) (by norm_num [Nat.ModEq])
  have h21625 : 113317 ^ 21625 ≡ 244174 [MOD 622301] :=
    step (b := 1) h10812 (by norm_num) (by norm_num [Nat.ModEq])
  have h43250 : 113317 ^ 43250 ≡ 150369 [MOD 622301] :=
    step (b := 0) h21625 (by norm_num) (by norm_num [Nat.ModEq])
  have h86500 : 113317 ^ 86500 ≡ 151627 [MOD 622301] :=
    step (b := 0) h43250 (by norm_num) (by norm_num [Nat.ModEq])
  exact h86500

end OMA.P_mo_23916

open OMA.P_mo_23916

theorem OMA.solution : type_of% @OMA.S_mo_23916.main := by
  have he : 202000 ^ 102007 % 622300 = 86500 :=
    exponentResidue
  have h := reduceExponent basePeriod he reducedResidue
  exact h
