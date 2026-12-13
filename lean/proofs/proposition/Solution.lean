import Target
import RamseyGap.Attainment

theorem wishpool_solution : wishpool_target_prop := by
  intro p M hp hM u
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hM' : 0 < M := by omega
  exact ⟨RamseyGap.continuous_gap hp' hM' u, RamseyGap.periodic_gap hp' hM' u,
    RamseyGap.exists_max hp' hM' u⟩
