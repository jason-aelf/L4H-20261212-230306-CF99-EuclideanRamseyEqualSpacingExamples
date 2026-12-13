import RamseyExamples.Certificate

namespace RamseyExamples

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem redThree0 : Check 29 7 3 22 0 = true := by
  decide +kernel

private theorem redThree1 : Check 29 7 3 22 1 = true := by
  decide +kernel

private theorem redThree2 : Check 29 7 3 22 2 = true := by
  decide +kernel

theorem redThree : ramseyMaxGap 29 3 7 ≤ 22 := by
  apply maxGap_le_of_checks 29 7 3 22 (by decide) (by decide)
  intro j
  fin_cases j
  · exact redThree0
  · exact redThree1
  · exact redThree2

private theorem blueTwenty0 : Check 29 7 20 7 0 = true := by
  decide +kernel

private theorem blueTwenty1 : Check 29 7 20 7 1 = true := by
  decide +kernel

private theorem blueTwenty2 : Check 29 7 20 7 2 = true := by
  decide +kernel

private theorem blueTwenty3 : Check 29 7 20 7 3 = true := by
  decide +kernel

private theorem blueTwenty4 : Check 29 7 20 7 4 = true := by
  decide +kernel

private theorem blueTwenty5 : Check 29 7 20 7 5 = true := by
  decide +kernel

private theorem blueTwenty6 : Check 29 7 20 7 6 = true := by
  decide +kernel

private theorem blueTwenty7 : Check 29 7 20 7 7 = true := by
  decide +kernel

private theorem blueTwenty8 : Check 29 7 20 7 8 = true := by
  decide +kernel

private theorem blueTwenty9 : Check 29 7 20 7 9 = true := by
  decide +kernel

private theorem blueTwenty10 : Check 29 7 20 7 10 = true := by
  decide +kernel

private theorem blueTwenty11 : Check 29 7 20 7 11 = true := by
  decide +kernel

private theorem blueTwenty12 : Check 29 7 20 7 12 = true := by
  decide +kernel

private theorem blueTwenty13 : Check 29 7 20 7 13 = true := by
  decide +kernel

private theorem blueTwenty14 : Check 29 7 20 7 14 = true := by
  decide +kernel

private theorem blueTwenty15 : Check 29 7 20 7 15 = true := by
  decide +kernel

private theorem blueTwenty16 : Check 29 7 20 7 16 = true := by
  decide +kernel

private theorem blueTwenty17 : Check 29 7 20 7 17 = true := by
  decide +kernel

private theorem blueTwenty18 : Check 29 7 20 7 18 = true := by
  decide +kernel

private theorem blueTwenty19 : Check 29 7 20 7 19 = true := by
  decide +kernel

theorem blueTwenty : ramseyMaxGap 29 20 7 ≤ 7 := by
  apply maxGap_le_of_checks 29 7 20 7 (by decide) (by decide)
  intro j
  fin_cases j
  · exact blueTwenty0
  · exact blueTwenty1
  · exact blueTwenty2
  · exact blueTwenty3
  · exact blueTwenty4
  · exact blueTwenty5
  · exact blueTwenty6
  · exact blueTwenty7
  · exact blueTwenty8
  · exact blueTwenty9
  · exact blueTwenty10
  · exact blueTwenty11
  · exact blueTwenty12
  · exact blueTwenty13
  · exact blueTwenty14
  · exact blueTwenty15
  · exact blueTwenty16
  · exact blueTwenty17
  · exact blueTwenty18
  · exact blueTwenty19

private theorem redFour0 : Check 29 10 4 20 0 = true := by
  decide +kernel

private theorem redFour1 : Check 29 10 4 20 1 = true := by
  decide +kernel

private theorem redFour2 : Check 29 10 4 20 2 = true := by
  decide +kernel

private theorem redFour3 : Check 29 10 4 20 3 = true := by
  decide +kernel

theorem redFour : ramseyMaxGap 29 4 10 ≤ 20 := by
  apply maxGap_le_of_checks 29 10 4 20 (by decide) (by decide)
  intro j
  fin_cases j
  · exact redFour0
  · exact redFour1
  · exact redFour2
  · exact redFour3

private theorem blueFourteen0 : Check 29 10 14 9 0 = true := by
  decide +kernel

private theorem blueFourteen1 : Check 29 10 14 9 1 = true := by
  decide +kernel

private theorem blueFourteen2 : Check 29 10 14 9 2 = true := by
  decide +kernel

private theorem blueFourteen3 : Check 29 10 14 9 3 = true := by
  decide +kernel

private theorem blueFourteen4 : Check 29 10 14 9 4 = true := by
  decide +kernel

private theorem blueFourteen5 : Check 29 10 14 9 5 = true := by
  decide +kernel

private theorem blueFourteen6 : Check 29 10 14 9 6 = true := by
  decide +kernel

private theorem blueFourteen7 : Check 29 10 14 9 7 = true := by
  decide +kernel

private theorem blueFourteen8 : Check 29 10 14 9 8 = true := by
  decide +kernel

private theorem blueFourteen9 : Check 29 10 14 9 9 = true := by
  decide +kernel

private theorem blueFourteen10 : Check 29 10 14 9 10 = true := by
  decide +kernel

private theorem blueFourteen11 : Check 29 10 14 9 11 = true := by
  decide +kernel

private theorem blueFourteen12 : Check 29 10 14 9 12 = true := by
  decide +kernel

private theorem blueFourteen13 : Check 29 10 14 9 13 = true := by
  decide +kernel

theorem blueFourteen : ramseyMaxGap 29 14 10 ≤ 9 := by
  apply maxGap_le_of_checks 29 10 14 9 (by decide) (by decide)
  intro j
  fin_cases j
  · exact blueFourteen0
  · exact blueFourteen1
  · exact blueFourteen2
  · exact blueFourteen3
  · exact blueFourteen4
  · exact blueFourteen5
  · exact blueFourteen6
  · exact blueFourteen7
  · exact blueFourteen8
  · exact blueFourteen9
  · exact blueFourteen10
  · exact blueFourteen11
  · exact blueFourteen12
  · exact blueFourteen13

private theorem redFive0 : Check 5 2 5 3 0 = true := by
  decide +kernel

private theorem redFive1 : Check 5 2 5 3 1 = true := by
  decide +kernel

private theorem redFive2 : Check 5 2 5 3 2 = true := by
  decide +kernel

private theorem redFive3 : Check 5 2 5 3 3 = true := by
  decide +kernel

private theorem redFive4 : Check 5 2 5 3 4 = true := by
  decide +kernel

theorem redFive : ramseyMaxGap 5 5 2 ≤ 3 := by
  apply maxGap_le_of_checks 5 2 5 3 (by decide) (by decide)
  intro j
  fin_cases j
  · exact redFive0
  · exact redFive1
  · exact redFive2
  · exact redFive3
  · exact redFive4

private theorem blueEight0 : Check 5 2 8 2 0 = true := by
  decide +kernel

private theorem blueEight1 : Check 5 2 8 2 1 = true := by
  decide +kernel

private theorem blueEight2 : Check 5 2 8 2 2 = true := by
  decide +kernel

private theorem blueEight3 : Check 5 2 8 2 3 = true := by
  decide +kernel

private theorem blueEight4 : Check 5 2 8 2 4 = true := by
  decide +kernel

private theorem blueEight5 : Check 5 2 8 2 5 = true := by
  decide +kernel

private theorem blueEight6 : Check 5 2 8 2 6 = true := by
  decide +kernel

private theorem blueEight7 : Check 5 2 8 2 7 = true := by
  decide +kernel

theorem blueEight : ramseyMaxGap 5 8 2 ≤ 2 := by
  apply maxGap_le_of_checks 5 2 8 2 (by decide) (by decide)
  intro j
  fin_cases j
  · exact blueEight0
  · exact blueEight1
  · exact blueEight2
  · exact blueEight3
  · exact blueEight4
  · exact blueEight5
  · exact blueEight6
  · exact blueEight7

end RamseyExamples
