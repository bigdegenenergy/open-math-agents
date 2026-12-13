import OMAStatements.S_mo_473326

open OMA.S_mo_473326

namespace OMA.P_mo_473326

def prepend (a : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => f n

theorem trackable {k : ℕ} (φ : ArithNNF k) (ρ : Fin k → ℕ) :
    (∃ f, Tracks f ρ φ) ↔ evalNNF ρ φ := by
  classical
  induction φ with
  | eq s t =>
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => 0, h⟩⟩
  | neq s t =>
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun _ => 0, h⟩⟩
  | and ψ θ ihψ ihθ =>
      simp only [Tracks, evalNNF]
      constructor
      · rintro ⟨f, hψ, hθ⟩
        exact ⟨(ihψ ρ).mp ⟨_, hψ⟩, (ihθ ρ).mp ⟨_, hθ⟩⟩
      · rintro ⟨hψ, hθ⟩
        obtain ⟨g, hg⟩ := (ihψ ρ).mpr hψ
        obtain ⟨h, hh⟩ := (ihθ ρ).mpr hθ
        refine ⟨fun n => if n % 2 = 0 then g (n / 2) else h (n / 2), ?_, ?_⟩
        · have hmod (x : ℕ) : (2 * x) % 2 = 0 := by omega
          have hdiv (x : ℕ) : (2 * x) / 2 = x := by omega
          simpa only [hmod, hdiv, if_true] using hg
        · have hmod (x : ℕ) : (2 * x + 1) % 2 ≠ 0 := by omega
          have hdiv (x : ℕ) : (2 * x + 1) / 2 = x := by omega
          simpa only [hmod, hdiv, if_false] using hh
  | or ψ θ ihψ ihθ =>
      simp only [Tracks, evalNNF]
      constructor
      · rintro ⟨f, h | h⟩
        · exact Or.inl ((ihψ ρ).mp ⟨_, h.2⟩)
        · exact Or.inr ((ihθ ρ).mp ⟨_, h.2⟩)
      · rintro (h | h)
        · obtain ⟨f, hf⟩ := (ihψ ρ).mpr h
          exact ⟨prepend 0 f, Or.inl ⟨rfl, hf⟩⟩
        · obtain ⟨f, hf⟩ := (ihθ ρ).mpr h
          exact ⟨prepend 1 f, Or.inr ⟨rfl, hf⟩⟩
  | ex ψ ih =>
      simp only [Tracks, evalNNF]
      constructor
      · rintro ⟨f, hf⟩
        exact ⟨f 0, (ih (Fin.cons (f 0) ρ)).mp ⟨_, hf⟩⟩
      · rintro ⟨n, hn⟩
        obtain ⟨f, hf⟩ := (ih (Fin.cons n ρ)).mpr hn
        exact ⟨prepend n f, hf⟩
  | all ψ ih =>
      simp only [Tracks, evalNNF]
      constructor
      · rintro ⟨f, hf⟩ n
        exact (ih (Fin.cons n ρ)).mp ⟨_, hf n⟩
      · intro h
        choose f hf using fun n => (ih (Fin.cons n ρ)).mpr (h n)
        refine ⟨fun p => f (Nat.unpair p).1 (Nat.unpair p).2, fun n => ?_⟩
        simpa only [Nat.unpair_pair] using hf n

end OMA.P_mo_473326

theorem OMA.solution : type_of% @OMA.S_mo_473326.main := by
  intro φ
  exact OMA.P_mo_473326.trackable φ Fin.elim0
