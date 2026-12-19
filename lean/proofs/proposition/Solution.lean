-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S1.Words.Attractors.CyclicMorphismAttractorMinimum

/-- The frozen and TrureTuring morphism iterates satisfy the same recursion. -/
private theorem morphismPower_bridge {Alphabet : Type*} (morphism : Alphabet → List Alphabet)
    (word : List Alphabet) (n : Nat) :
    ParryStringAttractor.morphismPower morphism n word =
      TrureTuring.Raney.morphismPower morphism n word := by
  induction n with
  | zero => rw [ParryStringAttractor.morphismPower, TrureTuring.Raney.morphismPower]
  | succ n ih => rw [ParryStringAttractor.morphismPower, TrureTuring.Raney.morphismPower, ih]

private theorem cyclicLength_bridge {k : Nat} (hk : 0 < k) (c : Fin k → Nat) (n : Nat) :
    ParryStringAttractor.cyclicLength hk c n = D5.S1.Words.Attractors.cyclicLength hk c n := by
  unfold ParryStringAttractor.cyclicLength D5.S1.Words.Attractors.cyclicLength
    ParryStringAttractor.cyclicWord D5.S1.Words.Attractors.cyclicWord
  rw [morphismPower_bridge]
  rfl

private theorem gamma_prefix_bridge {k : Nat} (hk : 0 < k) (c : Fin k → Nat) (m : Nat) :
    ParryStringAttractor.gamma (ParryStringAttractor.cyclicPrefix hk c m) =
      D5.S1.Words.Attractors.gamma (D5.S1.Words.Attractors.cyclicPrefix hk c m) := by
  unfold ParryStringAttractor.cyclicPrefix D5.S1.Words.Attractors.cyclicPrefix
    ParryStringAttractor.cyclicWord D5.S1.Words.Attractors.cyclicWord
  rw [morphismPower_bridge]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk c h0 hlast hcyc m hm
  obtain ⟨h1, h2⟩ := D5.S1.Words.Attractors.result hk c h0 hlast hcyc m hm
  refine ⟨fun i hi hlo hhi => ?_, fun hlo => ?_⟩
  · rw [cyclicLength_bridge] at hlo hhi
    rw [gamma_prefix_bridge]
    exact h1 i hi hlo hhi
  · rw [cyclicLength_bridge] at hlo
    rw [gamma_prefix_bridge]
    exact h2 hlo
