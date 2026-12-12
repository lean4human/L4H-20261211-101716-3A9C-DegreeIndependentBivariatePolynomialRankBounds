import Target
import BivariateRank

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  dsimp only
  intro h
  obtain ⟨f, g, k, h⟩ := h
  apply BivariateRank.noDegreeIndependentOrdinaryBound f
  intro p
  exact (h p).1
