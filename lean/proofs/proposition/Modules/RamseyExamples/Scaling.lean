import Target
import RamseyColor.Criterion

namespace RamseyExamples

theorem equal_cases (p s r m d : ℕ) (hp : 0 < p) (hs : s < p)
    (hr : 0 < r) (hm : 0 < m) (hd : 0 < d)
    (hred : ramseyMaxGap p r d ≤ (p : ℝ) - s)
    (hblue : ramseyMaxGap p m d ≤ (s : ℝ)) :
    euclideanRamseyAvoidance r m 1 := by
  intro n _
  let scale : ℝ := Real.sqrt d
  let color := ramseySphericalColor (n := n) p s
  have hscale : 0 ≤ scale := Real.sqrt_nonneg _
  have hsq : scale^2 = (d : ℝ) := Real.sq_sqrt (by exact_mod_cast hd.le)
  have rescaled (v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ = 1) :
      ‖scale • v‖^2 = (d : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale, hv, mul_one, hsq]
  have commute (a v : EuclideanSpace ℝ (Fin n)) (j : ℕ) :
      scale • (a + j • v) = scale • a + j • (scale • v) := by
    rw [smul_add, smul_comm scale j v]
  refine ⟨fun a => color (scale • a), ?_, ?_⟩
  · intro a v hv
    obtain ⟨j,hj⟩ := RamseyColor.gap_avoids (n := n) hp hs hr (d : ℝ) false hred
      (scale • a) (scale • v) (rescaled v hv)
    refine ⟨j, ?_⟩
    change color (scale • (a + j.val • v)) = false
    rw [commute]
    simpa [color] using hj
  · intro a v hv
    obtain ⟨j,hj⟩ := RamseyColor.gap_avoids (n := n) hp hs hm (d : ℝ) true hblue
      (scale • a) (scale • v) (rescaled v hv)
    refine ⟨j, ?_⟩
    change color (scale • (a + j.val • v)) = true
    rw [commute]
    simpa [color] using hj

end RamseyExamples
