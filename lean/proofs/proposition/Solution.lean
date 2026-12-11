-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S1.Words.Attractors.CyclicMorphismAttractorMinimum

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk c h0 hlast hcyc
  exact D5.S1.Words.Attractors.result hk c h0 hlast hcyc
