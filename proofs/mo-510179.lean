import OMAStatements.S_mo_510179

open OMA.S_mo_510179

namespace OMA.P_mo_510179

-- Section 1: Basic syntactic lemmas on LLForm and LKForm

lemma dual_dual (A : LLForm) : A.dual.dual = A := by
  induction A <;> simp [LLForm.dual, *]

lemma llLift_dual (c d : Nat) (A : LLForm) : (llLift c d A).dual = llLift c d A.dual := by
  induction A generalizing c <;> simp [llLift, LLForm.dual, *]
  · split <;> rfl
  · split <;> rfl

lemma llSubst_dual (k : Nat) (P : Bool → LLForm) (A : LLForm) :
    (llSubst k P A).dual = llSubst k P A.dual := by
  induction A generalizing k P with
  | var n b =>
    simp only [llSubst, LLForm.dual]
    by_cases h1 : n < k
    · simp [h1, LLForm.dual]
    · by_cases h2 : n = k
      · simp [h1, h2]
      · simp [h1, h2, LLForm.dual]
  | nvar n b =>
    simp only [llSubst, LLForm.dual]
    by_cases h1 : n < k
    · simp [h1, LLForm.dual]
    · by_cases h2 : n = k
      · simp [h1, h2, dual_dual]
      · simp [h1, h2, LLForm.dual]
  | one => rfl
  | bot => rfl
  | top => rfl
  | zero => rfl
  | tens A B ihA ihB => simp [llSubst, LLForm.dual, ihA, ihB]
  | par A B ihA ihB => simp [llSubst, LLForm.dual, ihA, ihB]
  | withF A B ihA ihB => simp [llSubst, LLForm.dual, ihA, ihB]
  | plus A B ihA ihB => simp [llSubst, LLForm.dual, ihA, ihB]
  | bang A ihA => simp [llSubst, LLForm.dual, ihA]
  | whynot A ihA => simp [llSubst, LLForm.dual, ihA]
  | all A ihA => simp [llSubst, LLForm.dual, ihA]
  | ex A ihA => simp [llSubst, LLForm.dual, ihA]

lemma llSubst_var_llLift_succ (k : Nat) (A : LLForm) :
    llSubst k (fun b => .var k b) (llLift (k + 1) 1 A) = A := by
  induction A generalizing k with
  | var n b =>
    simp only [llLift]
    by_cases h1 : n < k + 1
    · rw [if_pos h1]
      simp only [llSubst]
      by_cases h2 : n < k
      · simp [h2]
      · have h3 : n = k := by omega
        subst h3; simp
    · rw [if_neg h1]
      simp only [llSubst]
      have h2 : ¬ (n + 1 < k) := by omega
      have h3 : n + 1 ≠ k := by omega
      simp [h2, h3]
  | nvar n b =>
    simp only [llLift]
    by_cases h1 : n < k + 1
    · rw [if_pos h1]
      simp only [llSubst]
      by_cases h2 : n < k
      · simp [h2]
      · have h3 : n = k := by omega
        subst h3; simp [LLForm.dual]
    · rw [if_neg h1]
      simp only [llSubst]
      have h2 : ¬ (n + 1 < k) := by omega
      have h3 : n + 1 ≠ k := by omega
      simp [h2, h3]
  | one => rfl
  | bot => rfl
  | top => rfl
  | zero => rfl
  | tens A B ihA ihB => simp [llLift, llSubst, ihA, ihB]
  | par A B ihA ihB => simp [llLift, llSubst, ihA, ihB]
  | withF A B ihA ihB => simp [llLift, llSubst, ihA, ihB]
  | plus A B ihA ihB => simp [llLift, llSubst, ihA, ihB]
  | bang A ihA => simp [llLift, llSubst, ihA]
  | whynot A ihA => simp [llLift, llSubst, ihA]
  | all A ihA =>
    simp only [llLift, llSubst]
    congr 1
    have hfn : (fun b => if k < 0 then LLForm.var k b else LLForm.var (k + 1) b) =
        (fun b => LLForm.var (k + 1) b) := by
      funext b; simp
    rw [hfn]
    exact ihA (k + 1)
  | ex A ihA =>
    simp only [llLift, llSubst]
    congr 1
    have hfn : (fun b => if k < 0 then LLForm.var k b else LLForm.var (k + 1) b) =
        (fun b => LLForm.var (k + 1) b) := by
      funext b; simp
    rw [hfn]
    exact ihA (k + 1)

lemma llLift_lkToLL (c d : Nat) (A : LKForm) :
    llLift c d (lkToLL A) = lkToLL (lkLift c d A) := by
  induction A generalizing c with
  | var n b =>
    simp only [lkToLL, lkLift, llLift]
    split <;> rfl
  | bot => rfl
  | imp A B ihA ihB =>
    simp only [lkToLL, lkLift, llLift]
    rw [← llLift_dual, ihA, ihB]
  | all A ihA =>
    simp only [lkToLL, lkLift, llLift]
    rw [ihA]

-- Section 2: Soundness of LL² in Q4

lemma q4Dual_dual (x : Q4) : q4Dual (q4Dual x) = x := by
  cases x; simp [q4Dual]

lemma q4Dual_and (x y : Q4) : q4Dual (q4And x y) = q4Or (q4Dual x) (q4Dual y) := by
  cases x; cases y; simp [q4Dual, q4And, q4Or]

lemma q4Dual_or (x y : Q4) : q4Dual (q4Or x y) = q4And (q4Dual x) (q4Dual y) := by
  cases x; cases y; simp [q4Dual, q4And, q4Or]

lemma q4Dual_bang (x : Q4) : q4Dual (q4Bang x) = q4Whynot (q4Dual x) := by
  cases x; simp [q4Dual, q4Bang, q4Whynot]

lemma q4Dual_whynot (x : Q4) : q4Dual (q4Whynot x) = q4Bang (q4Dual x) := by
  cases x; simp [q4Dual, q4Bang, q4Whynot]

lemma q4Dual_foldr_and (f : (Bool → Q4) → Q4) (L : List (Bool → Q4)) :
    q4Dual (L.foldr (fun x acc => q4And (f x) acc) (true, true)) =
      L.foldr (fun x acc => q4Or (q4Dual (f x)) acc) (false, false) := by
  induction L with
  | nil => simp [q4Dual]
  | cons x xs ih => simp [List.foldr, q4Dual_and, ih]

lemma q4Dual_foldr_or (f : (Bool → Q4) → Q4) (L : List (Bool → Q4)) :
    q4Dual (L.foldr (fun x acc => q4Or (f x) acc) (false, false)) =
      L.foldr (fun x acc => q4And (q4Dual (f x)) acc) (true, true) := by
  induction L with
  | nil => simp [q4Dual]
  | cons x xs ih => simp [List.foldr, q4Dual_or, ih]

lemma evalLL_dual (ρ : Nat → Bool → Q4) (A : LLForm) :
    evalLL ρ A.dual = q4Dual (evalLL ρ A) := by
  induction A generalizing ρ with
  | var n b => rfl
  | nvar n b => simp [LLForm.dual, evalLL, q4Dual_dual]
  | one => simp [LLForm.dual, evalLL, q4Dual]
  | bot => simp [LLForm.dual, evalLL, q4Dual]
  | top => simp [LLForm.dual, evalLL, q4Dual]
  | zero => simp [LLForm.dual, evalLL, q4Dual]
  | tens A B ihA ihB => simp [LLForm.dual, evalLL, q4Dual_and, ihA, ihB]
  | par A B ihA ihB => simp [LLForm.dual, evalLL, q4Dual_or, ihA, ihB]
  | withF A B ihA ihB => simp [LLForm.dual, evalLL, q4Dual_and, ihA, ihB]
  | plus A B ihA ihB => simp [LLForm.dual, evalLL, q4Dual_or, ihA, ihB]
  | bang A ihA => simp [LLForm.dual, evalLL, q4Dual_bang, ihA]
  | whynot A ihA => simp [LLForm.dual, evalLL, q4Dual_whynot, ihA]
  | all A ihA =>
    simp only [LLForm.dual, evalLL]
    rw [q4Dual_foldr_and]
    congr 1
    funext x acc
    rw [ihA]
  | ex A ihA =>
    simp only [LLForm.dual, evalLL]
    rw [q4Dual_foldr_or]
    congr 1
    funext x acc
    rw [ihA]

lemma evalLL_llLift_gen (c d : Nat) (ρ₁ ρ₂ : Nat → Bool → Q4) (A : LLForm)
    (h : ∀ n b, (n < c → ρ₁ n b = ρ₂ n b) ∧ (c ≤ n → ρ₁ n b = ρ₂ (n + d) b)) :
    evalLL ρ₂ (llLift c d A) = evalLL ρ₁ A := by
  induction A generalizing c ρ₁ ρ₂ with
  | var n b =>
    simp only [llLift, evalLL]
    split
    · next hlt => exact (h n b).1 hlt |>.symm
    · next hge => exact (h n b).2 (by omega) |>.symm
  | nvar n b =>
    simp only [llLift, evalLL]
    split
    · next hlt => simp only [evalLL]; rw [(h n b).1 hlt]
    · next hge => simp only [evalLL]; rw [(h n b).2 (by omega)]
  | one => rfl
  | bot => rfl
  | top => rfl
  | zero => rfl
  | tens A B ihA ihB => simp [llLift, evalLL, ihA _ _ _ h, ihB _ _ _ h]
  | par A B ihA ihB => simp [llLift, evalLL, ihA _ _ _ h, ihB _ _ _ h]
  | withF A B ihA ihB => simp [llLift, evalLL, ihA _ _ _ h, ihB _ _ _ h]
  | plus A B ihA ihB => simp [llLift, evalLL, ihA _ _ _ h, ihB _ _ _ h]
  | bang A ihA => simp [llLift, evalLL, ihA _ _ _ h]
  | whynot A ihA => simp [llLift, evalLL, ihA _ _ _ h]
  | all A ihA =>
    simp only [llLift, evalLL]
    congr 1
    funext x acc
    have hx : ∀ n b, (n < c + 1 → envCons x ρ₁ n b = envCons x ρ₂ n b) ∧
        (c + 1 ≤ n → envCons x ρ₁ n b = envCons x ρ₂ (n + d) b) := by
      intro n b
      cases n with
      | zero => simp [envCons]
      | succ m =>
        constructor
        · intro hlt
          exact (h m b).1 (by omega)
        · intro hge
          have hadd : m + 1 + d = (m + d) + 1 := by omega
          rw [hadd]
          exact (h m b).2 (by omega)
    rw [ihA (c + 1) (envCons x ρ₁) (envCons x ρ₂) hx]
  | ex A ihA =>
    simp only [llLift, evalLL]
    congr 1
    funext x acc
    have hx : ∀ n b, (n < c + 1 → envCons x ρ₁ n b = envCons x ρ₂ n b) ∧
        (c + 1 ≤ n → envCons x ρ₁ n b = envCons x ρ₂ (n + d) b) := by
      intro n b
      cases n with
      | zero => simp [envCons]
      | succ m =>
        constructor
        · intro hlt
          exact (h m b).1 (by omega)
        · intro hge
          have hadd : m + 1 + d = (m + d) + 1 := by omega
          rw [hadd]
          exact (h m b).2 (by omega)
    rw [ihA (c + 1) (envCons x ρ₁) (envCons x ρ₂) hx]

lemma evalLL_llLift_zero (x : Bool → Q4) (ρ : Nat → Bool → Q4) (A : LLForm) :
    evalLL (envCons x ρ) (llLift 0 1 A) = evalLL ρ A :=
  evalLL_llLift_gen 0 1 ρ (envCons x ρ) A (fun _ _ => ⟨by omega, fun _ => rfl⟩)

lemma evalSeq_llLift_zero (x : Bool → Q4) (ρ : Nat → Bool → Q4) (Γ : List LLForm) :
    evalSeq (envCons x ρ) (Γ.map (llLift 0 1)) = evalSeq ρ Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih => simp [evalSeq, evalLL_llLift_zero, ih]

def envInsert (k : Nat) (x : Bool → Q4) (ρ : Nat → Bool → Q4) : Nat → Bool → Q4 :=
  fun n b => if n < k then ρ n b else if n = k then x b else ρ (n - 1) b

lemma envInsert_zero (x : Bool → Q4) (ρ : Nat → Bool → Q4) :
    envInsert 0 x ρ = envCons x ρ := by
  funext n b
  cases n <;> simp [envInsert, envCons]

lemma envInsert_envCons (k : Nat) (x y : Bool → Q4) (ρ : Nat → Bool → Q4) :
    envInsert (k + 1) x (envCons y ρ) = envCons y (envInsert k x ρ) := by
  funext n b
  cases n with
  | zero => simp [envInsert, envCons]
  | succ m =>
    simp only [envInsert, envCons]
    by_cases h1 : m < k
    · have h1' : m + 1 < k + 1 := by omega
      simp [h1, h1']
    · have h1' : ¬ (m + 1 < k + 1) := by omega
      by_cases h2 : m = k
      · subst h2; simp
      · have h2' : m + 1 ≠ k + 1 := by omega
        have hm : m ≥ 1 := by omega
        simp [h1, h1', h2, h2', Nat.add_sub_cancel]
        cases m with
        | zero => omega
        | succ m' => simp [envCons]

lemma evalLL_llSubst (k : Nat) (P : Bool → LLForm) (ρ : Nat → Bool → Q4) (A : LLForm) :
    evalLL ρ (llSubst k P A) = evalLL (envInsert k (fun b => evalLL ρ (P b)) ρ) A := by
  induction A generalizing k P ρ with
  | var n b =>
    simp only [llSubst, evalLL, envInsert]
    split <;> [rfl; (split <;> rfl)]
  | nvar n b =>
    simp only [llSubst, evalLL, envInsert]
    split
    · rfl
    · split
      · simp [evalLL_dual]
      · rfl
  | one => rfl
  | bot => rfl
  | top => rfl
  | zero => rfl
  | tens A B ihA ihB => simp [llSubst, evalLL, ihA, ihB]
  | par A B ihA ihB => simp [llSubst, evalLL, ihA, ihB]
  | withF A B ihA ihB => simp [llSubst, evalLL, ihA, ihB]
  | plus A B ihA ihB => simp [llSubst, evalLL, ihA, ihB]
  | bang A ihA => simp [llSubst, evalLL, ihA]
  | whynot A ihA => simp [llSubst, evalLL, ihA]
  | all A ihA =>
    simp only [llSubst, evalLL]
    congr 1
    funext x acc
    rw [ihA (k + 1) (fun b => llLift 0 1 (P b)) (envCons x ρ)]
    have hfn : (fun b => evalLL (envCons x ρ) (llLift 0 1 (P b))) = (fun b => evalLL ρ (P b)) := by
      funext b; exact evalLL_llLift_zero x ρ (P b)
    rw [hfn, envInsert_envCons]
  | ex A ihA =>
    simp only [llSubst, evalLL]
    congr 1
    funext x acc
    rw [ihA (k + 1) (fun b => llLift 0 1 (P b)) (envCons x ρ)]
    have hfn : (fun b => evalLL (envCons x ρ) (llLift 0 1 (P b))) = (fun b => evalLL ρ (P b)) := by
      funext b; exact evalLL_llLift_zero x ρ (P b)
    rw [hfn, envInsert_envCons]

lemma mem_allQ4 (x : Q4) : x ∈ allQ4 := by
  cases x with | mk a b => cases a <;> cases b <;> simp [allQ4]

lemma exists_mem_allPred4 (f : Bool → Q4) : ∃ g ∈ allPred4, ∀ b, g b = f b := by
  refine ⟨fun b => if b then f true else f false, ?_, ?_⟩
  · simp only [allPred4, List.mem_flatMap, List.mem_map]
    exact ⟨f false, mem_allQ4 _, f true, mem_allQ4 _, rfl⟩
  · intro b; cases b <;> rfl

lemma foldr_q4And_fst (f : (Bool → Q4) → Q4) (L : List (Bool → Q4)) :
    (L.foldr (fun x acc => q4And (f x) acc) (true, true)).1 = true ↔
      ∀ x ∈ L, (f x).1 = true := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr]
    rw [q4And]
    simp [ih]

lemma foldr_q4And_snd (f : (Bool → Q4) → Q4) (L : List (Bool → Q4)) :
    (L.foldr (fun x acc => q4And (f x) acc) (true, true)).2 = true ↔
      ∀ x ∈ L, (f x).2 = true := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr]
    rw [q4And]
    simp [ih]

lemma foldr_q4Or_fst (f : (Bool → Q4) → Q4) (L : List (Bool → Q4)) :
    (L.foldr (fun x acc => q4Or (f x) acc) (false, false)).1 = true ↔
      ∃ x ∈ L, (f x).1 = true := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr]
    rw [q4Or]
    simp [ih]

lemma foldr_q4Or_snd (f : (Bool → Q4) → Q4) (L : List (Bool → Q4)) :
    (L.foldr (fun x acc => q4Or (f x) acc) (false, false)).2 = true ↔
      ∃ x ∈ L, (f x).2 = true := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldr]
    rw [q4Or]
    simp [ih]

lemma evalSeq_append (ρ : Nat → Bool → Q4) (Γ Δ : List LLForm) :
    evalSeq ρ (Γ ++ Δ) = q4Or (evalSeq ρ Γ) (evalSeq ρ Δ) := by
  induction Γ with
  | nil =>
    have hq : ∀ x : Q4, q4Or (false, false) x = x := fun ⟨a, b⟩ => rfl
    simp [evalSeq, hq]
  | cons A Γ ih =>
    simp only [List.cons_append, evalSeq, ih]
    generalize evalLL ρ A = x1
    generalize evalSeq ρ Γ = x2
    generalize evalSeq ρ Δ = x3
    cases x1; cases x2; cases x3
    simp [q4Or, Bool.or_assoc]

lemma allWhynot_diag {Γ : List LLForm} (h : AllWhynot Γ) (ρ : Nat → Bool → Q4) :
    (evalSeq ρ Γ).1 = (evalSeq ρ Γ).2 := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    cases A with
    | whynot A =>
      simp only [AllWhynot] at h
      simp only [evalSeq, q4Or, evalLL, q4Whynot]
      rw [ih h]
    | _ => simp [AllWhynot] at h

lemma q4_pair_eq_true {x : Q4} (h1 : x.1 = true) (h2 : x.2 = true) : x = (true, true) := by
  cases x; simp_all

lemma evalSeq_sound (Γ : List LLForm) (h : LLProof Γ) (ρ : Nat → Bool → Q4) :
    evalSeq ρ Γ = (true, true) := by
  induction h generalizing ρ with
  | ax A =>
    simp only [evalSeq, evalLL_dual]
    cases evalLL ρ A; simp [q4Or, q4Dual, Bool.or_not_self]
  | @exch Γ₁ Γ₂ A B _ ih =>
    have h1 := ih ρ
    simp only [evalSeq_append, evalSeq] at h1 ⊢
    generalize evalSeq ρ Γ₁ = x1 at h1 ⊢
    generalize evalLL ρ A = x2 at h1 ⊢
    generalize evalLL ρ B = x3 at h1 ⊢
    generalize evalSeq ρ Γ₂ = x4 at h1 ⊢
    cases x1; cases x2; cases x3; cases x4
    simp_all [q4Or]
    exact ⟨by grind, by grind⟩
  | one => rfl
  | bot _ ih =>
    have h1 := ih ρ
    simp [evalSeq, evalLL, q4Or, h1]
  | top _ =>
    simp [evalSeq, evalLL, q4Or]
  | tens _ _ ih1 ih2 =>
    have h1 := ih1 ρ
    have h2 := ih2 ρ
    simp only [evalSeq, evalLL, evalSeq_append] at h1 h2 ⊢
    cases hA : evalLL ρ _ with | mk a1 a2 =>
    cases hB : evalLL ρ _ with | mk b1 b2 =>
    cases hG : evalSeq ρ _ with | mk g1 g2 =>
    cases hD : evalSeq ρ _ with | mk d1 d2 =>
    rw [hA, hG] at h1
    rw [hB, hD] at h2
    simp_all [q4And, q4Or]
    constructor <;> grind
  | @par Γ A B _ ih =>
    have h1 := ih ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    generalize evalLL ρ A = x1 at h1 ⊢
    generalize evalLL ρ B = x2 at h1 ⊢
    generalize evalSeq ρ Γ = x3 at h1 ⊢
    cases x1; cases x2; cases x3
    simp_all [q4Or, Bool.or_assoc]
  | withR _ _ ih1 ih2 =>
    have h1 := ih1 ρ
    have h2 := ih2 ρ
    simp only [evalSeq, evalLL] at h1 h2 ⊢
    cases hA : evalLL ρ _ with | mk a1 a2 =>
    cases hB : evalLL ρ _ with | mk b1 b2 =>
    cases hG : evalSeq ρ _ with | mk g1 g2 =>
    rw [hA, hG] at h1
    rw [hB, hG] at h2
    simp_all [q4And, q4Or]
    constructor <;> grind
  | plusL _ ih =>
    have h1 := ih ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    cases hA : evalLL ρ _ with | mk a1 a2 =>
    cases hB : evalLL ρ _ with | mk b1 b2 =>
    cases hG : evalSeq ρ _ with | mk g1 g2 =>
    rw [hA, hG] at h1
    simp_all [q4Or]
    constructor <;> grind
  | plusR _ ih =>
    have h1 := ih ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    cases hA : evalLL ρ _ with | mk a1 a2 =>
    cases hB : evalLL ρ _ with | mk b1 b2 =>
    cases hG : evalSeq ρ _ with | mk g1 g2 =>
    rw [hB, hG] at h1
    simp_all [q4Or]
    constructor <;> grind
  | bang hwn _ ih =>
    have h1 := ih ρ
    have hdiag := allWhynot_diag hwn ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    cases hA : evalLL ρ _ with | mk a1 a2 =>
    cases hG : evalSeq ρ _ with | mk g1 g2 =>
    rw [hA, hG] at h1
    simp only [q4Or] at h1
    simp only [hG] at hdiag
    have hg1 : g1 = g2 := hdiag
    subst hg1
    cases g1 <;> cases a1 <;> cases a2 <;> simp_all [q4Bang, q4Or]
  | wk A _ ih =>
    have h1 := ih ρ
    simp [evalSeq, evalLL, q4Or, h1]
  | contr _ ih =>
    have h1 := ih ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    cases hA : evalLL ρ _ with | mk a1 a2 =>
    cases hG : evalSeq ρ _ with | mk g1 g2 =>
    rw [hA, hG] at h1
    simp_all [q4Or, q4Whynot]
  | derel _ ih =>
    have h1 := ih ρ
    simp only [evalSeq, evalLL] at h1 ⊢
    cases hA : evalLL ρ _ with | mk a1 a2 =>
    cases hG : evalSeq ρ _ with | mk g1 g2 =>
    rw [hA, hG] at h1
    cases a1 <;> cases a2 <;> cases g1 <;> cases g2 <;> simp_all [q4Or, q4Whynot]
  | @all Γ A _ ih =>
    simp only [evalSeq, evalLL, q4Or]
    apply q4_pair_eq_true
    · by_cases hg : (evalSeq ρ Γ).1 = true
      · simp [hg]
      · have hall : ∀ x ∈ allPred4, (evalLL (envCons x ρ) A).1 = true := by
          intro x _
          have hx := ih (envCons x ρ)
          simp only [evalSeq, evalSeq_llLift_zero, q4Or] at hx
          have hxf := congrArg Prod.fst hx
          simp only at hxf
          cases h1 : (evalLL (envCons x ρ) A).1
          · simp [h1, hg] at hxf
          · rfl
        rw [(foldr_q4And_fst _ _).2 hall]
        simp
    · by_cases hg : (evalSeq ρ Γ).2 = true
      · simp [hg]
      · have hall : ∀ x ∈ allPred4, (evalLL (envCons x ρ) A).2 = true := by
          intro x _
          have hx := ih (envCons x ρ)
          simp only [evalSeq, evalSeq_llLift_zero, q4Or] at hx
          have hxs := congrArg Prod.snd hx
          simp only at hxs
          cases h2 : (evalLL (envCons x ρ) A).2
          · simp [h2, hg] at hxs
          · rfl
        rw [(foldr_q4And_snd _ _).2 hall]
        simp
  | @ex Γ A P _ ih =>
    have h1 := ih ρ
    rw [evalSeq, evalLL_llSubst, envInsert_zero] at h1
    obtain ⟨g, hgmem, hgeq⟩ := exists_mem_allPred4 (fun b => evalLL ρ (P b))
    have hfun : g = (fun b => evalLL ρ (P b)) := funext hgeq
    rw [← hfun] at h1
    simp only [evalSeq, evalLL] at h1 ⊢
    rw [q4Or] at h1 ⊢
    apply q4_pair_eq_true
    · have h1f := congrArg Prod.fst h1
      simp only at h1f
      cases Bool.or_eq_true _ _ |>.mp h1f with
      | inl ha =>
        have hex : ∃ x ∈ allPred4, (evalLL (envCons x ρ) A).1 = true := ⟨g, hgmem, ha⟩
        rw [(foldr_q4Or_fst _ _).2 hex]
        simp
      | inr hg => simp [hg]
    · have h1s := congrArg Prod.snd h1
      simp only at h1s
      cases Bool.or_eq_true _ _ |>.mp h1s with
      | inl ha =>
        have hex : ∃ x ∈ allPred4, (evalLL (envCons x ρ) A).2 = true := ⟨g, hgmem, ha⟩
        rw [(foldr_q4Or_snd _ _).2 hex]
        simp
      | inr hg => simp [hg]
  | cut A _ _ ih1 ih2 =>
    have h1 := ih1 ρ
    have h2 := ih2 ρ
    simp only [evalSeq, evalLL_dual] at h1 h2
    rw [evalSeq_append]
    cases hA : evalLL ρ A with | mk a1 a2 =>
    cases hG : evalSeq ρ _ with | mk g1 g2 =>
    cases hD : evalSeq ρ _ with | mk d1 d2 =>
    rw [hA, hG] at h1
    rw [hA, hD] at h2
    cases a1 <;> cases a2 <;> cases g1 <;> cases g2 <;> cases d1 <;> cases d2 <;>
      simp_all [q4Or, q4Dual]

-- Section 3: Structural helpers for LLProof

lemma ll_exch_head {A B : LLForm} {Γ : List LLForm} :
    LLProof (A :: B :: Γ) → LLProof (B :: A :: Γ) :=
  LLProof.exch (Γ₁ := [])

lemma ll_exch2 {A B C : LLForm} {Γ : List LLForm} :
    LLProof (A :: B :: C :: Γ) → LLProof (A :: C :: B :: Γ) :=
  LLProof.exch (Γ₁ := [A])

lemma ll_perm_ctx (P : List LLForm) {Γ Δ : List LLForm} (h : List.Perm Γ Δ) :
    LLProof (P ++ Γ) → LLProof (P ++ Δ) := by
  induction h generalizing P with
  | nil => exact id
  | @cons x l₁ l₂ _ ih =>
    intro hp
    have h1 : LLProof ((P ++ [x]) ++ l₁) := by simpa [List.append_assoc] using hp
    have h2 := ih (P ++ [x]) h1
    simpa [List.append_assoc] using h2
  | swap x y l => exact LLProof.exch (Γ₁ := P)
  | trans _ _ ih1 ih2 => exact fun hp => ih2 P (ih1 P hp)

lemma ll_perm {Γ Δ : List LLForm} (h : List.Perm Γ Δ) :
    LLProof Γ → LLProof Δ :=
  ll_perm_ctx [] h

lemma ll_wk_list {Δ Γ : List LLForm} (h : AllWhynot Δ) :
    LLProof Γ → LLProof (Δ ++ Γ) := by
  induction Δ with
  | nil => exact id
  | cons A Δ ih =>
    intro hp
    cases A with
    | whynot A => exact LLProof.wk A (ih h hp)
    | _ => simp [AllWhynot] at h

lemma ll_contr_list {Δ Γ : List LLForm} (h : AllWhynot Δ) :
    LLProof (Δ ++ (Δ ++ Γ)) → LLProof (Δ ++ Γ) := by
  induction Δ generalizing Γ with
  | nil => exact id
  | cons A Δ ih =>
    intro hp
    cases A with
    | whynot A =>
      simp only [AllWhynot] at h
      have hp1 : LLProof (LLForm.whynot A :: LLForm.whynot A :: (Δ ++ (Δ ++ Γ))) := by
        refine ll_perm ?_ hp
        exact List.Perm.cons (LLForm.whynot A) List.perm_middle
      have hp2 := LLProof.contr hp1
      have hmid : List.Perm (LLForm.whynot A :: ((Δ ++ Δ) ++ Γ)) ((Δ ++ Δ) ++ (LLForm.whynot A :: Γ)) :=
        List.perm_middle.symm
      have hp3 : LLProof (Δ ++ (Δ ++ (LLForm.whynot A :: Γ))) := by
        simpa [List.append_assoc] using ll_perm hmid (by simpa [List.append_assoc] using hp2)
      have hp4 := ih h (Γ := .whynot A :: Γ) hp3
      exact ll_perm List.perm_middle hp4
    | _ => simp [AllWhynot] at h

-- Section 4: Part 2 (Coalgebra, Substitution Equivalence, DNE)

lemma ll_lk_coalgebra (A : LKForm) : LLProof [.bang (lkToLL A).dual, lkToLL A] := by
  induction A with
  | var n b =>
    have h1 : LLProof [.var n b, .nvar n b] := LLProof.ax (.var n b)
    have h2 : LLProof [.whynot (.var n b), .nvar n b] := LLProof.derel h1
    have h3 : LLProof [.nvar n b, .whynot (.var n b)] := ll_exch_head h2
    have h4 : LLProof [.bang (.nvar n b), .whynot (.var n b)] :=
      LLProof.bang trivial h3
    exact LLProof.bang trivial h4
  | bot =>
    have h1 : LLProof [.bang .one] := LLProof.bang trivial LLProof.one
    exact ll_exch_head (LLProof.bot h1)
  | imp A B _ ihB =>
    let X := lkToLL A
    let Y := lkToLL B
    have h1 : LLProof [.bang X.dual.dual, .whynot X.dual] := by
      have a1 := LLProof.ax X.dual
      have a2 := LLProof.derel a1
      have a3 := ll_exch_head a2
      exact LLProof.bang trivial a3
    have h2 : LLProof [Y.dual, .whynot Y] := by
      have a1 := LLProof.ax Y
      have a2 := LLProof.derel a1
      exact ll_exch_head a2
    have h3 : LLProof [.tens (.bang X.dual.dual) Y.dual, .whynot X.dual, .whynot Y] :=
      LLProof.tens h1 h2
    have h4 : LLProof [.bang (.tens (.bang X.dual.dual) Y.dual), .whynot X.dual, .whynot Y] :=
      LLProof.bang trivial h3
    have h5 : LLProof [.whynot Y, .bang (.tens (.bang X.dual.dual) Y.dual), .whynot X.dual] :=
      ll_exch_head (ll_exch2 h4)
    have h6 : LLProof [.bang (.tens (.bang X.dual.dual) Y.dual), .whynot X.dual, Y] :=
      LLProof.cut (.whynot Y) h5 ihB
    have h7 : LLProof [.whynot X.dual, Y, .bang (.tens (.bang X.dual.dual) Y.dual)] :=
      ll_exch2 (ll_exch_head h6)
    have h8 : LLProof [.par (.whynot X.dual) Y, .bang (.tens (.bang X.dual.dual) Y.dual)] :=
      LLProof.par h7
    exact ll_exch_head h8
  | all A ihA =>
    let B := lkToLL A
    have h1 : LLProof [B.dual, .whynot B] := by
      have a1 := LLProof.ax B
      have a2 := LLProof.derel a1
      exact ll_exch_head a2
    have h2 : LLProof [llSubst 0 (fun b => .var 0 b) (llLift 1 1 B.dual), .whynot B] := by
      rwa [llSubst_var_llLift_succ 0 B.dual]
    have h3 : LLProof [.ex (llLift 1 1 B.dual), .whynot B] :=
      LLProof.ex (fun b => .var 0 b) h2
    have h4 : LLProof [.bang (.ex (llLift 1 1 B.dual)), .whynot B] :=
      LLProof.bang trivial h3
    have h5 : LLProof [.whynot B, .bang (.ex (llLift 1 1 B.dual))] := ll_exch_head h4
    have h6 : LLProof ([.bang (.ex (llLift 1 1 B.dual))] ++ [B]) :=
      LLProof.cut (.whynot B) h5 ihA
    have h7 : LLProof [B, .bang (.ex (llLift 1 1 B.dual))] := ll_exch_head h6
    have h8 : LLProof (B :: [.bang (.ex B.dual)].map (llLift 0 1)) := by
      simpa [llLift] using h7
    have h9 : LLProof [.all B, .bang (.ex B.dual)] := LLProof.all h8
    exact ll_exch_head h9

def LLEquiv (X Y : LLForm) : Prop := LLProof [X.dual, Y] ∧ LLProof [Y.dual, X]

lemma llEquiv_refl (X : LLForm) : LLEquiv X X :=
  ⟨ll_exch_head (LLProof.ax X), ll_exch_head (LLProof.ax X)⟩

lemma llEquiv_whynot_dual {X Y : LLForm} (h : LLEquiv X Y) :
    LLEquiv (.whynot X.dual) (.whynot Y.dual) := by
  constructor
  · have h1 : LLProof [X, .whynot Y.dual] := ll_exch_head (LLProof.derel h.2)
    have h2 : LLProof [.bang X, .whynot Y.dual] := LLProof.bang trivial h1
    simpa [LLForm.dual, dual_dual] using h2
  · have h1 : LLProof [Y, .whynot X.dual] := ll_exch_head (LLProof.derel h.1)
    have h2 : LLProof [.bang Y, .whynot X.dual] := LLProof.bang trivial h1
    simpa [LLForm.dual, dual_dual] using h2

lemma llEquiv_par {X₁ X₂ Y₁ Y₂ : LLForm} (hX : LLEquiv X₁ X₂) (hY : LLEquiv Y₁ Y₂) :
    LLEquiv (.par X₁ Y₁) (.par X₂ Y₂) := by
  constructor
  · have h1 : LLProof [.tens X₁.dual Y₁.dual, X₂, Y₂] := LLProof.tens hX.1 hY.1
    have h2 : LLProof [X₂, Y₂, .tens X₁.dual Y₁.dual] := ll_exch2 (ll_exch_head h1)
    exact ll_exch_head (LLProof.par h2)
  · have h1 : LLProof [.tens X₂.dual Y₂.dual, X₁, Y₁] := LLProof.tens hX.2 hY.2
    have h2 : LLProof [X₁, Y₁, .tens X₂.dual Y₂.dual] := ll_exch2 (ll_exch_head h1)
    exact ll_exch_head (LLProof.par h2)

lemma llEquiv_all {X Y : LLForm} (h : LLEquiv X Y) : LLEquiv (.all X) (.all Y) := by
  constructor
  · have h1 : LLProof [llSubst 0 (fun b => .var 0 b) (llLift 1 1 X.dual), Y] := by
      rw [llSubst_var_llLift_succ]; exact h.1
    have h2 : LLProof [Y, .ex (llLift 1 1 X.dual)] :=
      ll_exch_head (LLProof.ex (fun b => .var 0 b) h1)
    have h3 : LLProof (Y :: [.ex X.dual].map (llLift 0 1)) := by
      simpa [llLift] using h2
    exact ll_exch_head (LLProof.all h3)
  · have h1 : LLProof [llSubst 0 (fun b => .var 0 b) (llLift 1 1 Y.dual), X] := by
      rw [llSubst_var_llLift_succ]; exact h.2
    have h2 : LLProof [X, .ex (llLift 1 1 Y.dual)] :=
      ll_exch_head (LLProof.ex (fun b => .var 0 b) h1)
    have h3 : LLProof (X :: [.ex Y.dual].map (llLift 0 1)) := by
      simpa [llLift] using h2
    exact ll_exch_head (LLProof.all h3)

lemma ll_lk_subst_equiv (k : Nat) (P : Bool → LKForm) (A : LKForm) :
    LLEquiv (llSubst k (fun b => lkToLL (P b)) (lkToLL A)) (lkToLL (lkSubst k P A)) := by
  induction A generalizing k P with
  | var n b =>
    simp only [lkToLL, lkSubst, llSubst]
    by_cases h1 : n < k
    · simp [h1]; exact llEquiv_refl _
    · by_cases h2 : n = k
      · subst h2
        simp [h1]
        exact ⟨ll_lk_coalgebra (P b), ll_exch_head (LLProof.derel (LLProof.ax (lkToLL (P b))))⟩
      · simp [h1, h2]; exact llEquiv_refl _
  | bot => exact llEquiv_refl .bot
  | imp A B ihA ihB =>
    simp only [lkToLL, lkSubst, llSubst]
    rw [← llSubst_dual]
    exact llEquiv_par (llEquiv_whynot_dual (ihA k P)) (ihB k P)
  | all A ihA =>
    simp only [lkToLL, lkSubst, llSubst]
    have ih := ihA (k + 1) (fun b => lkLift 0 1 (P b))
    have hfn : (fun b => lkToLL (lkLift 0 1 (P b))) = (fun b => llLift 0 1 (lkToLL (P b))) := by
      funext b; exact (llLift_lkToLL 0 1 (P b)).symm
    rw [hfn] at ih
    exact llEquiv_all ih

lemma ll_lk_dne_aux (A : LKForm) :
    LLProof [.bang (.par (.whynot (lkToLL A).dual) .bot), lkToLL A] := by
  have h1 : LLProof [.whynot (lkToLL A), (lkToLL A).dual] :=
    LLProof.derel (LLProof.ax (lkToLL A))
  have h2 : LLProof [.whynot (lkToLL A).dual, .whynot (lkToLL A)] :=
    LLProof.derel (ll_exch_head h1)
  have h3 : LLProof [.bot, .whynot (lkToLL A).dual, .whynot (lkToLL A)] :=
    LLProof.bot h2
  have h4 : LLProof [.whynot (lkToLL A).dual, .bot, .whynot (lkToLL A)] :=
    ll_exch_head h3
  have h5 : LLProof [.par (.whynot (lkToLL A).dual) .bot, .whynot (lkToLL A)] :=
    LLProof.par h4
  have h6 : LLProof [.bang (.par (.whynot (lkToLL A).dual) .bot), .whynot (lkToLL A)] :=
    LLProof.bang trivial h5
  have h7 : LLProof [.whynot (lkToLL A), .bang (.par (.whynot (lkToLL A).dual) .bot)] :=
    ll_exch_head h6
  exact LLProof.cut (.whynot (lkToLL A)) h7 (ll_lk_coalgebra A)

lemma ll_lk_dne (A : LKForm) : LLProof [lkToLL (lkDNE A)] := by
  have h1 : LLProof [.tens (.bang (.par (.whynot (lkToLL A).dual) .bot)) .one, lkToLL A] := by
    simpa using LLProof.tens (ll_lk_dne_aux A) LLProof.one
  have h2 : LLProof [.whynot (.tens (.bang (.par (.whynot (lkToLL A).dual) .bot)) .one), lkToLL A] :=
    LLProof.derel h1
  have h3 : LLProof [.par (.whynot (.tens (.bang (.par (.whynot (lkToLL A).dual) .bot)) .one)) (lkToLL A)] :=
    LLProof.par h2
  simpa [lkDNE, lkNot, lkToLL, LLForm.dual, dual_dual] using h3

-- Section 5: Part 3 (Soundness of LK² → LL²)

def lkCtx (Γ : List LKForm) : List LLForm :=
  Γ.map (fun B => .whynot (lkToLL B).dual)

lemma allWhynot_lkCtx (Γ : List LKForm) : AllWhynot (lkCtx Γ) := by
  induction Γ with
  | nil => simp [lkCtx, AllWhynot]
  | cons _ _ ih =>
    simp only [lkCtx, List.map_cons, AllWhynot]
    exact ih

lemma exists_perm_of_mem {α : Type} {x : α} {Γ : List α} (h : x ∈ Γ) :
    ∃ Δ, List.Perm Γ (x :: Δ) := by
  induction Γ with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨ys, List.Perm.refl _⟩
    · obtain ⟨Δ, hp⟩ := ih hmem
      exact ⟨y :: Δ, (List.Perm.cons y hp).trans (List.Perm.swap _ _ _)⟩

lemma lkCtx_map_lift (Γ : List LKForm) :
    lkCtx (Γ.map (lkLift 0 1)) = (lkCtx Γ).map (llLift 0 1) := by
  induction Γ with
  | nil => rfl
  | cons B Γ ih =>
    simp only [lkCtx, List.map_cons, llLift, ih]
    congr 1
    rw [← llLift_lkToLL, llLift_dual]

lemma lk_soundness (Γ : List LKForm) (A : LKForm) (h : LKProof Γ A) :
    LLProof (lkToLL A :: lkCtx Γ) := by
  induction h with
  | @ax Γ A hmem =>
    obtain ⟨Δ, hperm⟩ := exists_perm_of_mem hmem
    have hctx : List.Perm (lkCtx Γ) (.whynot (lkToLL A).dual :: lkCtx Δ) := by
      simpa [lkCtx] using hperm.map (fun B => LLForm.whynot (lkToLL B).dual)
    have h1 : LLProof [lkToLL A, .whynot (lkToLL A).dual] :=
      ll_exch_head (LLProof.derel (ll_exch_head (LLProof.ax (lkToLL A))))
    have h2 : LLProof (lkCtx Δ ++ [lkToLL A, .whynot (lkToLL A).dual]) :=
      ll_wk_list (allWhynot_lkCtx Δ) h1
    refine ll_perm ?_ h2
    refine List.Perm.trans ?_ (List.Perm.cons (lkToLL A) hctx.symm)
    exact List.perm_append_comm.trans (List.Perm.cons (lkToLL A) List.perm_middle.symm)
  | @impI Γ A B _ ih =>
    have h1 : LLProof (.whynot (lkToLL A).dual :: lkToLL B :: lkCtx Γ) := ll_exch_head ih
    exact LLProof.par h1
  | @impE Γ A B _ _ ih1 ih2 =>
    have h2 : LLProof (.bang (lkToLL A) :: lkCtx Γ) :=
      LLProof.bang (allWhynot_lkCtx Γ) ih2
    have hax : LLProof [(lkToLL B).dual, lkToLL B] := ll_exch_head (LLProof.ax (lkToLL B))
    have ht : LLProof (.tens (.bang (lkToLL A)) (lkToLL B).dual :: (lkCtx Γ ++ [lkToLL B])) :=
      LLProof.tens h2 hax
    have ht' : LLProof ((LLForm.par (.whynot (lkToLL A).dual) (lkToLL B)).dual :: (lkCtx Γ ++ [lkToLL B])) := by
      simpa [LLForm.dual, dual_dual] using ht
    have hcut : LLProof (lkCtx Γ ++ (lkCtx Γ ++ [lkToLL B])) :=
      LLProof.cut (.par (.whynot (lkToLL A).dual) (lkToLL B)) ih1 ht'
    have hcontr : LLProof (lkCtx Γ ++ [lkToLL B]) :=
      ll_contr_list (allWhynot_lkCtx Γ) hcut
    exact ll_perm List.perm_append_comm hcontr
  | @dne Γ A _ ih =>
    have h1 : LLProof (LLForm.whynot (lkToLL (lkNot A)).dual :: lkCtx Γ) := by
      simpa [lkCtx] using LLProof.cut .bot ih LLProof.one
    have hd : (LLForm.whynot (lkToLL (lkNot A)).dual).dual =
        LLForm.bang (.par (.whynot (lkToLL A).dual) .bot) := by
      simp [lkNot, lkToLL, LLForm.dual, dual_dual]
    have haux : LLProof ((LLForm.whynot (lkToLL (lkNot A)).dual).dual :: [lkToLL A]) := by
      rw [hd]; exact ll_lk_dne_aux A
    have hcut2 : LLProof (lkCtx Γ ++ [lkToLL A]) :=
      LLProof.cut (.whynot (lkToLL (lkNot A)).dual) h1 haux
    exact ll_perm List.perm_append_comm hcut2
  | @allI Γ A _ ih =>
    rw [lkCtx_map_lift] at ih
    exact LLProof.all ih
  | @allE Γ A P _ ih =>
    let Q := fun b => lkToLL (P b)
    let S := llSubst 0 Q (lkToLL A)
    have hax : LLProof [S.dual, S] := ll_exch_head (LLProof.ax S)
    have hax' : LLProof [llSubst 0 Q (lkToLL A).dual, S] := by
      rwa [← llSubst_dual]
    have hex : LLProof (.ex (lkToLL A).dual :: [S]) := LLProof.ex Q hax'
    have hcut1 : LLProof (lkCtx Γ ++ [S]) := LLProof.cut (.all (lkToLL A)) ih hex
    have h1 : LLProof (S :: lkCtx Γ) := ll_perm List.perm_append_comm hcut1
    have h2 : LLProof [S.dual, lkToLL (lkSubst 0 P A)] := (ll_lk_subst_equiv 0 P A).1
    have hcut2 : LLProof (lkCtx Γ ++ [lkToLL (lkSubst 0 P A)]) := LLProof.cut S h1 h2
    exact ll_perm List.perm_append_comm hcut2

-- Section 6: Part 4 (Exact Resolution of ∃X (0 ∈ X ∨ 1 ∈ X))

lemma lk_witness_proof : LKProof [] (lkOr (witnessP false) (witnessP true)) := by
  simp only [lkOr, witnessP, lkNot]
  exact LKProof.impI (LKProof.ax (List.mem_cons_self))

lemma lk_exExample_proof : LKProof [] exExample := by
  simp only [exExample, lkEx, lkNot]
  apply LKProof.impI
  have hall : LKProof [.all (lkNot (lkOr (.var 0 false) (.var 0 true)))]
      (lkSubst 0 witnessP (lkNot (lkOr (.var 0 false) (.var 0 true)))) :=
    LKProof.allE witnessP (LKProof.ax List.mem_cons_self)
  have hsub : lkSubst 0 witnessP (lkNot (lkOr (.var 0 false) (.var 0 true))) =
      lkNot (lkOr (witnessP false) (witnessP true)) := by
    simp [lkNot, lkOr, lkSubst, witnessP]
  rw [hsub] at hall
  have hwit : LKProof [.all (lkNot (lkOr (.var 0 false) (.var 0 true)))]
      (lkOr (witnessP false) (witnessP true)) := by
    simp only [lkOr, witnessP, lkNot]
    exact LKProof.impI (LKProof.ax List.mem_cons_self)
  exact LKProof.impE hall hwit

lemma ll_part4_4 :
    LLProof [.bang (.par (.whynot (.var 0 false)) (.whynot (.bang (.nvar 0 false))))] := by
  have h1 : LLProof [.var 0 false, .nvar 0 false] := LLProof.ax (.var 0 false)
  have h2 : LLProof [.whynot (.var 0 false), .nvar 0 false] := LLProof.derel h1
  have h3 : LLProof [.nvar 0 false, .whynot (.var 0 false)] := ll_exch_head h2
  have h4 : LLProof [.bang (.nvar 0 false), .whynot (.var 0 false)] :=
    LLProof.bang (by simp [AllWhynot]) h3
  have h5 : LLProof [.whynot (.var 0 false), .bang (.nvar 0 false)] := ll_exch_head h4
  have h6 : LLProof [.whynot (.bang (.nvar 0 false)), .whynot (.var 0 false)] :=
    LLProof.derel (ll_exch_head h5)
  have h7 : LLProof [.whynot (.var 0 false), .whynot (.bang (.nvar 0 false))] := ll_exch_head h6
  have h8 : LLProof [.par (.whynot (.var 0 false)) (.whynot (.bang (.nvar 0 false)))] :=
    LLProof.par h7
  exact LLProof.bang (by simp [AllWhynot]) h8

lemma ll_part4_5 :
    LLProof [.whynot (.ex (.bang (.par (.whynot (.var 0 false)) (.whynot (.var 0 true)))))] := by
  apply LLProof.derel
  let P : Bool → LLForm := fun b => if b then .bang (.nvar 0 false) else .var 0 false
  apply LLProof.ex P
  simpa [llSubst, P] using ll_part4_4

end OMA.P_mo_510179

theorem OMA.solution : type_of% @OMA.S_mo_510179.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun Γ h ρ => OMA.P_mo_510179.evalSeq_sound Γ h ρ
  · intro h
    have hv := OMA.P_mo_510179.evalSeq_sound _ h (fun _ _ => (true, false))
    simp [evalSeq, evalLL, q4Or, q4Bang, q4Dual] at hv
  · intro h
    have hv := OMA.P_mo_510179.evalSeq_sound _ h (fun _ _ => (true, false))
    simp [evalSeq, evalLL, q4Or, q4Whynot, q4Bang, q4Dual] at hv
  · intro h
    have hv := OMA.P_mo_510179.evalSeq_sound _ h (fun _ _ => (true, false))
    simp [evalSeq, evalLL, q4Or, q4Whynot, q4Bang, q4Dual] at hv
  · exact OMA.P_mo_510179.ll_lk_coalgebra
  · exact fun k P A => OMA.P_mo_510179.ll_lk_subst_equiv k P A
  · exact OMA.P_mo_510179.ll_lk_dne
  · exact OMA.P_mo_510179.lk_soundness
  · exact OMA.P_mo_510179.lk_witness_proof
  · exact OMA.P_mo_510179.lk_exExample_proof
  · exact OMA.P_mo_510179.lk_soundness [] exExample OMA.P_mo_510179.lk_exExample_proof
  · exact OMA.P_mo_510179.ll_part4_4
  · exact OMA.P_mo_510179.ll_part4_5
