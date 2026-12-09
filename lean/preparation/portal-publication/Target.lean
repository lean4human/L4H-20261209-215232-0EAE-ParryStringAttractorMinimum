import Mathlib

/-- The substitution of Definition 2 on the original alphabet. -/
def ParryStringAttractor.cyclicMorphism {k : Nat} (hk : 0 < k) (c : Fin k → Nat)
    (a : Fin k) : List (Fin k) :=
  if h : a.val + 1 < k then
    List.replicate (c a) ⟨0, hk⟩ ++ [⟨a.val + 1, h⟩]
  else List.replicate (c a) ⟨0, hk⟩

/-- The adjusted coefficient word decreases only its last digit. -/
def ParryStringAttractor.cyclicDigit {k : Nat} (c : Fin k → Nat) (a : Fin k) : Nat :=
  if a.val + 1 = k then c a - 1 else c a

/-- Proposition 34(3) allows equality with a cyclic rotation. -/
def ParryStringAttractor.CyclicMaximal {k : Nat} (c : Fin k → Nat) : Prop :=
  ∀ r : Nat, (List.ofFn (ParryStringAttractor.cyclicDigit c)).rotate r ≤
    List.ofFn (ParryStringAttractor.cyclicDigit c)

/-- Iterate a substitution extended to finite words by concatenation. -/
def ParryStringAttractor.morphismPower {Alphabet : Type*} (morphism : Alphabet → List Alphabet) :
    Nat → List Alphabet → List Alphabet
  | 0, word => word
  | n + 1, word => (ParryStringAttractor.morphismPower morphism n word).flatMap morphism

/-- The n-th iterate of the singleton word 0. -/
def ParryStringAttractor.cyclicWord {k : Nat} (hk : 0 < k) (c : Fin k → Nat)
    (n : Nat) : List (Fin k) :=
  ParryStringAttractor.morphismPower (ParryStringAttractor.cyclicMorphism hk c) n [⟨0, hk⟩]

/-- The length U_n of the n-th iterate. -/
def ParryStringAttractor.cyclicLength {k : Nat} (hk : 0 < k) (c : Fin k → Nat) (n : Nat) : Nat :=
  (ParryStringAttractor.cyclicWord hk c n).length

/-- Under the working hypotheses, the m-th iterate supplies the length-m prefix. -/
def ParryStringAttractor.cyclicPrefix {k : Nat} (hk : 0 < k) (c : Fin k → Nat)
    (m : Nat) : List (Fin k) :=
  (ParryStringAttractor.cyclicWord hk c m).take m

/-- Each nonempty factor has an occurrence in the word that meets S. -/
def ParryStringAttractor.IsAttractor {α : Type*} (w : List α) (S : Finset Nat) : Prop :=
  S ⊆ Finset.range w.length ∧
    ∀ (a l : Nat), 0 < l → a + l ≤ w.length →
      ∃ (b p : Nat), b + l ≤ w.length ∧ p ∈ S ∧ b ≤ p ∧ p < b + l ∧
        (w.drop a).take l = (w.drop b).take l

/-- Minimum cardinality over all string attractors. The full set of positions is an attractor. -/
noncomputable def ParryStringAttractor.gamma {α : Type*} (w : List α) : Nat :=
  sInf {n : Nat | ∃ S : Finset Nat, ParryStringAttractor.IsAttractor w S ∧ S.card = n}

/-- Gheeraert–Romana–Stipulanti, arXiv:2302.13647v2, Conjecture 42. -/
def wishpool_target_prop : Prop :=
  ∀ {k : Nat} (hk : 2 ≤ k) (c : Fin k → Nat),
    1 ≤ c ⟨0, by omega⟩ →
    1 ≤ c ⟨k - 1, by omega⟩ →
    ParryStringAttractor.CyclicMaximal c →
    ∀ m : Nat, 0 < m →
      (∀ i : Nat, i ≤ k - 2 → ParryStringAttractor.cyclicLength (by omega) c i ≤ m →
        m < ParryStringAttractor.cyclicLength (by omega) c (i + 1) →
          ParryStringAttractor.gamma (ParryStringAttractor.cyclicPrefix (by omega) c m) = i + 1) ∧
      (ParryStringAttractor.cyclicLength (by omega) c (k - 1) ≤ m →
        ParryStringAttractor.gamma (ParryStringAttractor.cyclicPrefix (by omega) c m) = k)
