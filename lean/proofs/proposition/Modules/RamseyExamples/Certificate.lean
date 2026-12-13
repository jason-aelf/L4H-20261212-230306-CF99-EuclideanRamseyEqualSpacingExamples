import RamseyExamples.ExactGaps

namespace RamseyExamples

def Check (p u m bound j : ℕ) : Bool :=
  (List.range j).all fun i => (List.range (j-i)).all fun k =>
    decide (gapTicks p u m i j k ≤ (bound : ℤ)*((j-i : ℕ) : ℤ))

theorem maxGap_le_of_checks (p u m bound : ℕ) (hp : 2 ≤ p) (hm : 2 ≤ m)
    (checks : ∀ j : Fin m, Check p u m bound j.val = true) :
    ramseyMaxGap p m u ≤ (bound : ℝ) := by
  apply maxGap_le_from_ticks p u m bound hp hm
  intro i j k hi hj hk
  have hc := checks ⟨j, hj⟩
  simp only [Check, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  exact hc i hi k hk

end RamseyExamples
