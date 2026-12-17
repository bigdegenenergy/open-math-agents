import OMAStatements.S_mo_370412
import Mathlib.Computability.Ackermann

open OMA.S_mo_370412

namespace OMA.P_mo_370412

theorem ack_eq (m n : Nat) : OMA.S_mo_370412.ack m n = _root_.ack m n := by
  induction m generalizing n with
  | zero => simp [OMA.S_mo_370412.ack, _root_.ack_zero]
  | succ m ih =>
    induction n with
    | zero => simp [OMA.S_mo_370412.ack, _root_.ack_succ_zero, ih]
    | succ n ihn => simp [OMA.S_mo_370412.ack, _root_.ack_succ_succ, ih, ihn]

theorem le_sum : ∀ (k : Nat) (v : Fin k → Nat) (i : Fin k), v i ≤ sumTuple v
  | 0, _, i => i.elim0
  | k + 1, v, ⟨0, h⟩ => by
    show v ⟨0, h⟩ ≤ v ⟨0, Nat.zero_lt_succ _⟩ + sumTuple (tailTuple v)
    omega
  | k + 1, v, ⟨j + 1, h⟩ => by
    have := le_sum k (tailTuple v) ⟨j, Nat.lt_of_succ_lt_succ h⟩
    show v ⟨j + 1, h⟩ ≤ v ⟨0, Nat.zero_lt_succ _⟩ + sumTuple (tailTuple v)
    have e : tailTuple v ⟨j, Nat.lt_of_succ_lt_succ h⟩ = v ⟨j + 1, h⟩ := rfl
    omega

theorem sum_cons {k : Nat} (x : Nat) (w : Fin k → Nat) :
    sumTuple (consTuple x w) = x + sumTuple w := by
  show consTuple x w ⟨0, Nat.zero_lt_succ _⟩ + sumTuple (tailTuple (consTuple x w)) = _
  have : tailTuple (consTuple x w) = w := by
    funext i; rfl
  rw [this]; rfl

theorem two_mul_lt (c s : Nat) : 2 * _root_.ack c s < _root_.ack (max 2 c + 2) s := by
  have h1 : 2 * _root_.ack c s < _root_.ack 2 (_root_.ack c s) := by
    rw [_root_.ack_two]; omega
  exact lt_trans h1 (_root_.ack_ack_lt_ack_max_add_two 2 c s)

theorem absorb {x m s : Nat} (h : x < _root_.ack m s) :
    x + s + 1 < _root_.ack (max 2 m + 3) s := by
  have h0 := _root_.lt_ack_right m s
  have h1 := two_mul_lt m s
  have h2 : _root_.ack (max 2 m + 2) s < _root_.ack (max 2 m + 3) s :=
    _root_.ack_strictMono_left s (by omega)
  omega

theorem sum_bound {k : Nat} : ∀ (m : Nat) (fs : Fin m → (Fin k → Nat) → Nat),
    (∀ j, ∃ c, ∀ v, fs j v < _root_.ack c (sumTuple v)) →
    ∃ c, ∀ v, sumTuple (fun j => fs j v) < _root_.ack c (sumTuple v)
  | 0, _, _ => ⟨0, fun v => _root_.ack_pos _ _⟩
  | m + 1, fs, h => by
    obtain ⟨c0, h0⟩ := h ⟨0, Nat.zero_lt_succ _⟩
    obtain ⟨c1, h1⟩ := sum_bound m (fun j => fs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      (fun j => h _)
    refine ⟨max 2 (max c0 c1) + 2, fun v => ?_⟩
    show fs ⟨0, Nat.zero_lt_succ _⟩ v
        + sumTuple (fun j : Fin m => fs ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ v) < _
    have a0 := h0 v
    have a1 := h1 v
    have b0 : _root_.ack c0 (sumTuple v) ≤ _root_.ack (max c0 c1) (sumTuple v) :=
      _root_.ack_mono_left _ (le_max_left _ _)
    have b1 : _root_.ack c1 (sumTuple v) ≤ _root_.ack (max c0 c1) (sumTuple v) :=
      _root_.ack_mono_left _ (le_max_right _ _)
    have := two_mul_lt (max c0 c1) (sumTuple v)
    omega

theorem prec_bound {k : Nat} {f : (Fin k → Nat) → Nat} {g : (Fin (k + 2) → Nat) → Nat}
    (hf : ∃ a, ∀ v, f v < _root_.ack a (sumTuple v))
    (hg : ∃ b, ∀ w, g w < _root_.ack b (sumTuple w)) :
    ∃ c, ∀ v : Fin (k + 1) → Nat,
      primRecAux f g (tailTuple v) (v ⟨0, Nat.zero_lt_succ k⟩) < _root_.ack c (sumTuple v) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  let a' := max 2 a + 3
  let b' := max 2 b + 3
  let r := max a' b'
  have key : ∀ (u : Fin k → Nat) (y : Nat),
      primRecAux f g u y + y + sumTuple u < _root_.ack (r + 1) (y + sumTuple u) := by
    intro u y
    induction y with
    | zero =>
      show f u + 0 + sumTuple u < _
      have h1 : f u + sumTuple u + 1 < _root_.ack a' (sumTuple u) := absorb (ha u)
      have h2 : _root_.ack a' (sumTuple u) ≤ _root_.ack r (sumTuple u) :=
        _root_.ack_mono_left _ (le_max_left _ _)
      have h3 : _root_.ack r (sumTuple u) < _root_.ack (r + 1) (sumTuple u) :=
        _root_.ack_strictMono_left _ (by omega)
      rw [Nat.zero_add]
      omega
    | succ y ih =>
      show g (consTuple y (consTuple (primRecAux f g u y) u)) + (y + 1) + sumTuple u < _
      have hs : sumTuple (consTuple y (consTuple (primRecAux f g u y) u))
          = y + (primRecAux f g u y + sumTuple u) := by
        rw [sum_cons, sum_cons]
      have h1 : g (consTuple y (consTuple (primRecAux f g u y) u))
          + (y + (primRecAux f g u y + sumTuple u)) + 1
          < _root_.ack b' (y + (primRecAux f g u y + sumTuple u)) := by
        have := absorb (hb (consTuple y (consTuple (primRecAux f g u y) u)))
        rw [hs] at this
        exact this
      have h2 : _root_.ack b' (y + (primRecAux f g u y + sumTuple u))
          ≤ _root_.ack r (y + (primRecAux f g u y + sumTuple u)) :=
        _root_.ack_mono_left _ (le_max_right _ _)
      have h3 : _root_.ack r (y + (primRecAux f g u y + sumTuple u))
          < _root_.ack r (_root_.ack (r + 1) (y + sumTuple u)) :=
        _root_.ack_strictMono_right _ (by omega)
      have h4 : y + 1 + sumTuple u = (y + sumTuple u) + 1 := by omega
      rw [h4, _root_.ack_succ_succ]
      omega
  refine ⟨r + 1, fun v => ?_⟩
  have := key (tailTuple v) (v ⟨0, Nat.zero_lt_succ k⟩)
  show _ < _root_.ack (r + 1) (v ⟨0, Nat.zero_lt_succ _⟩ + sumTuple (tailTuple v))
  omega

theorem majorize (k : Nat) (h : (Fin k → Nat) → Nat) (hp : PrimRec k h) :
    ∃ m : Nat, ∀ v : Fin k → Nat, h v < _root_.ack m (sumTuple v) := by
  induction hp with
  | zero => exact ⟨0, fun v => _root_.ack_pos _ _⟩
  | succ =>
    refine ⟨1, fun v => ?_⟩
    have := le_sum 1 v ⟨0, Nat.zero_lt_succ 0⟩
    show v ⟨0, Nat.zero_lt_succ 0⟩ + 1 < _
    rw [_root_.ack_one]; omega
  | proj k i =>
    refine ⟨0, fun v => ?_⟩
    have := le_sum k v i
    show v i < _
    rw [_root_.ack_zero]; omega
  | comp hg hfs ihg ihfs =>
    obtain ⟨a, ha⟩ := ihg
    obtain ⟨c, hc⟩ := sum_bound _ _ ihfs
    refine ⟨max a c + 2, fun v => ?_⟩
    exact lt_of_lt_of_le (ha _) (le_of_lt (lt_of_lt_of_le
      (_root_.ack_strictMono_right a (hc v)) (le_of_lt (_root_.ack_ack_lt_ack_max_add_two a c _))))
  | prec hf hg ihf ihg => exact prec_bound ihf ihg

theorem natRec_add (x n : Nat) : natRec x (fun _ r => r + 1) n = x + n := by
  induction n with
  | zero => rfl
  | succ n ih => show natRec x (fun _ r => r + 1) n + 1 = _; rw [ih]; omega

theorem natRec_mul (x n : Nat) : natRec 0 (fun _ acc => acc + x) n = n * x := by
  induction n with
  | zero => simp [natRec]
  | succ n ih => show natRec 0 (fun _ acc => acc + x) n + x = _; rw [ih, Nat.succ_mul]

theorem natRec_pow (x n : Nat) : natRec (0 + 1) (fun _ acc => acc * x) n = x ^ n := by
  induction n with
  | zero => simp [natRec]
  | succ n ih => show natRec (0 + 1) (fun _ acc => acc * x) n * x = _; rw [ih, Nat.pow_succ]

def addT {ctx : List Ty} (a b : Term ctx .nat) : Term ctx .nat :=
  .recT .nat a (.lam (.lam (.succ (.var .vz)))) b

def mulT {ctx : List Ty} (x : Var ctx .nat) (b : Term ctx .nat) : Term ctx .nat :=
  .recT .nat .zero (.lam (.lam (addT (.var .vz) (.var (.vs (.vs x)))))) b

def powT {ctx : List Ty} (x : Var ctx .nat) (b : Term ctx .nat) : Term ctx .nat :=
  .recT .nat (.succ .zero) (.lam (.lam (mulT (.vs (.vs x)) (.var .vz)))) b

theorem eval_addT {ctx : List Ty} (a b : Term ctx .nat) (env : Env ctx) :
    eval (addT a b) env = eval a env + eval b env := natRec_add _ _

theorem eval_mulT {ctx : List Ty} (x : Var ctx .nat) (b : Term ctx .nat) (env : Env ctx) :
    eval (mulT x b) env = eval b env * lookupEnv x env := by
  show natRec 0 (fun i acc => eval (ctx := .nat :: .nat :: ctx) (addT (.var .vz) (.var (.vs (.vs x))))
    (.cons acc (.cons i env))) (eval b env) = _
  simp only [eval_addT]
  exact natRec_mul _ _

theorem eval_powT {ctx : List Ty} (x : Var ctx .nat) (b : Term ctx .nat) (env : Env ctx) :
    eval (powT x b) env = lookupEnv x env ^ eval b env := by
  show natRec (0 + 1) (fun i acc => eval (ctx := .nat :: .nat :: ctx) (mulT (.vs (.vs x)) (.var .vz))
    (.cons acc (.cons i env))) (eval b env) = _
  simp only [eval_mulT]
  exact natRec_pow _ _

def sAck {ctx : List Ty} : Term ctx (.arr .nat (.arr (.arr .nat .nat) (.arr .nat .nat))) :=
  .lam (.lam (.lam (.recT .nat (.app (.var (.vs .vz)) (.succ .zero))
    (.lam (.lam (.app (.var (.vs (.vs (.vs .vz)))) (.var .vz)))) (.var .vz))))

def ackT {ctx : List Ty} (m : Term ctx .nat) : Term ctx (.arr .nat .nat) :=
  .recT (.arr .nat .nat) (.lam (.succ (.var .vz))) sAck m

theorem natRec_ack (m : Nat) :
    natRec (fun x : Nat => x + 1)
      (fun _ (f : Nat → Nat) n => natRec (f (0 + 1)) (fun _ acc => f acc) n) m
      = OMA.S_mo_370412.ack m := by
  induction m with
  | zero => funext n; simp [natRec, OMA.S_mo_370412.ack]
  | succ m ih =>
    funext n
    show natRec (natRec (fun x : Nat => x + 1)
      (fun _ (f : Nat → Nat) n => natRec (f (0 + 1)) (fun _ acc => f acc) n) m (0 + 1))
      (fun _ acc => natRec (fun x : Nat => x + 1)
      (fun _ (f : Nat → Nat) n => natRec (f (0 + 1)) (fun _ acc => f acc) n) m acc) n = _
    rw [ih]
    induction n with
    | zero => simp [natRec, OMA.S_mo_370412.ack]
    | succ n ihn =>
      show OMA.S_mo_370412.ack m (natRec (OMA.S_mo_370412.ack m (0 + 1))
        (fun _ acc => OMA.S_mo_370412.ack m acc) n) = _
      rw [ihn]; simp [OMA.S_mo_370412.ack]

theorem eval_ackT {ctx : List Ty} (m : Term ctx .nat) (env : Env ctx) (n : Nat) :
    eval (ackT m) env n = OMA.S_mo_370412.ack (eval m env) n := by
  show natRec (fun x : Nat => x + 1)
      (fun _ (f : Nat → Nat) n => natRec (f (0 + 1)) (fun _ acc => f acc) n) (eval m env) n = _
  rw [natRec_ack]

def tAck : Term [] (.arr .nat (.arr .nat .nat)) := .lam (.lam (.app (ackT (.var (.vs .vz))) (.var .vz)))

def tDiag : Term [] (.arr .nat .nat) := .lam (.app (ackT (.var .vz)) (.var .vz))

theorem eval_tDiag (n : Nat) : eval tDiag .nil n = OMA.S_mo_370412.ack n n :=
  eval_ackT (.var .vz) (.cons n .nil) n

theorem frag_tDiag : InFragment 1 tDiag := by
  simp [InFragment, tDiag, ackT, sAck, tyRank]

end OMA.P_mo_370412

open OMA.P_mo_370412 in
theorem OMA.solution : type_of% @OMA.S_mo_370412.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro ctx a n m t h hnm
    induction t with
    | var _ => trivial
    | zero => trivial
    | succ t ih => exact ih h
    | lam b ih => exact ih h
    | app f x ihf ihx => exact ⟨ihf h.1, ihx h.2⟩
    | recT σ z s k ihz ihs ihk => exact ⟨le_trans h.1 hnm, ihz h.2.1, ihs h.2.2.1, ihk h.2.2.2⟩
  · intro ctx a b body arg env; rfl
  · intro ctx σ z s k env; exact ⟨rfl, rfl⟩
  · refine ⟨.lam (.lam (addT (.var (.vs .vz)) (.var .vz))), ?_, fun x y => eval_addT _ _ _⟩
    simp [InFragment, addT, tyRank]
  · refine ⟨.lam (.lam (mulT (.vs .vz) (.var .vz))), ?_, fun x y => ?_⟩
    · simp [InFragment, mulT, addT, tyRank]
    · exact (eval_mulT (.vs .vz) (.var .vz) (.cons y (.cons x .nil))).trans (Nat.mul_comm _ _)
  · refine ⟨.lam (.lam (powT (.vs .vz) (.var .vz))), ?_, fun x y => eval_powT _ _ _⟩
    simp [InFragment, powT, mulT, addT, tyRank]
  · refine ⟨tAck, ?_, fun m n => eval_ackT _ _ _⟩
    simp [InFragment, tAck, ackT, sAck, tyRank]
  · exact ⟨tDiag, frag_tDiag, eval_tDiag⟩
  · intro k h hp
    obtain ⟨m, hm⟩ := majorize k h hp
    exact ⟨m, fun v => by rw [ack_eq]; exact hm v⟩
  · refine ⟨tDiag, frag_tDiag, fun hp => ?_⟩
    obtain ⟨m, hm⟩ := majorize 1 _ hp
    have := hm (fun _ => m)
    rw [eval_tDiag, ack_eq] at this
    have e : sumTuple (fun _ : Fin 1 => m) = m := by
      show m + 0 = m
      rfl
    rw [e] at this
    exact lt_irrefl _ this
