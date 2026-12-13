import Target
import RamseyExamples.Certificates
import RamseyExamples.Scaling

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, ?_, ?_⟩
  · apply RamseyExamples.equal_cases 29 7 3 20 7 (by decide) (by decide) (by decide)
      (by decide) (by decide)
    · norm_num
      exact RamseyExamples.redThree
    · exact RamseyExamples.blueTwenty
  · apply RamseyExamples.equal_cases 29 9 4 14 10 (by decide) (by decide) (by decide)
      (by decide) (by decide)
    · norm_num
      exact RamseyExamples.redFour
    · exact RamseyExamples.blueFourteen
  · apply RamseyExamples.equal_cases 5 2 5 8 2 (by decide) (by decide) (by decide)
      (by decide) (by decide)
    · norm_num
      exact RamseyExamples.redFive
    · exact RamseyExamples.blueEight
