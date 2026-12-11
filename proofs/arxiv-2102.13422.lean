import OMAStatements.S_arxiv_2102_13422

open OMA.S_arxiv_2102_13422

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_13422.main := by
  intro a b lam μ p r cap gradient potential radial primitive reaction power
    ha hb hlam hlam1 hμ hμp hr hr6 hrad0 hrad hreaction henergy hcrit hpohoz
  have hμpos : 0 < μ := by linarith
  have hrpos : 0 < r := by linarith [lt_of_le_of_lt (le_max_right p 4) hr]
  let energy := a / 2 * gradient + potential / 2 + b / 4 * gradient ^ 2 -
    primitive - lam / r * power
  let target := a * ((3 * μ - 2) / (2 * μ)) * gradient +
    b * ((μ - 2) / (2 * μ)) * gradient ^ 2 +
    lam * ((r - μ) / (μ * r)) * power
  change energy ≤ cap at henergy
  change target ≤ 4 * cap
  have hrad' : μ * radial ≤ (μ - 2) * potential := calc
    μ * radial ≤ μ * ((μ - 2) / μ * potential) :=
      mul_le_mul_of_nonneg_left hrad hμpos.le
    _ = (μ - 2) * potential := by field_simp [hμpos.ne']
  have hbalance :
      μ * target + (reaction - μ * primitive) +
        ((μ - 2) * potential - μ * radial) / 2 = 4 * (μ * energy) := by
    dsimp only [target, energy]
    linear_combination (norm := skip) -hcrit - μ * hpohoz
    field_simp [hμpos.ne', hrpos.ne'] <;> ring
  apply (mul_le_mul_iff_right₀ hμpos).mp
  linarith only [hbalance, mul_le_mul_of_nonneg_left henergy hμpos.le, hrad', hreaction]
