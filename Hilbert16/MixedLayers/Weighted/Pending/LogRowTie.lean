import Hilbert16.Blueprint.FlagGeometry
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- Three dependent nodes whose coefficient rows add up: the logarithm of the first is the sum of the other two
plus the difference of the backgrounds. Source: `08-mixed.tex:118–127`. -/
theorem logarithm_row_tie {P : FreePath F} (B : BandDetermination P) {i o kr : Fin m}
    (hi : i ∉ Set.range F.freeNode) (ho : o ∉ Set.range F.freeNode) (hk : kr ∉ Set.range F.freeNode)
    (htie : F.coefficient i = F.coefficient o + F.coefficient kr) {z : ℂ} (hz : z ∈ B.domain) :
    B.logarithm i z = B.logarithm o z + B.logarithm kr z +
      (B.background z i - B.background z o - B.background z kr) := by
  have hdepI := B.dependency_identity z hz i hi
  have hdepO := B.dependency_identity z hz o ho
  have hdepKr := B.dependency_identity z hz kr hk
  have hcoeff (j : Fin m) : (F.coefficient i j : ℂ) =
      (F.coefficient o j : ℂ) + (F.coefficient kr j : ℂ) := by
    have h := congrFun htie j
    simpa only [Pi.add_apply, Complex.ofReal_add] using congrArg (fun x : ℝ => (x : ℂ)) h
  have hsum : (∑ j, (F.coefficient i j : ℂ) * Complex.exp (B.logarithm j z)) =
      (∑ j, (F.coefficient o j : ℂ) * Complex.exp (B.logarithm j z)) +
        ∑ j, (F.coefficient kr j : ℂ) * Complex.exp (B.logarithm j z) := by
    calc
      (∑ j, (F.coefficient i j : ℂ) * Complex.exp (B.logarithm j z)) =
          ∑ j, ((F.coefficient o j : ℂ) * Complex.exp (B.logarithm j z) +
            (F.coefficient kr j : ℂ) * Complex.exp (B.logarithm j z)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcoeff j, add_mul]
      _ = _ := Finset.sum_add_distrib
  have hsumO : (∑ j, (F.coefficient o j : ℂ) * Complex.exp (B.logarithm j z)) =
      B.logarithm o z - B.background z o := by
    calc
      (∑ j, (F.coefficient o j : ℂ) * Complex.exp (B.logarithm j z)) =
          ((∑ j, (F.coefficient o j : ℂ) * Complex.exp (B.logarithm j z)) +
            B.background z o) - B.background z o := by ring
      _ = B.logarithm o z - B.background z o := by rw [← hdepO]
  have hsumKr : (∑ j, (F.coefficient kr j : ℂ) * Complex.exp (B.logarithm j z)) =
      B.logarithm kr z - B.background z kr := by
    calc
      (∑ j, (F.coefficient kr j : ℂ) * Complex.exp (B.logarithm j z)) =
          ((∑ j, (F.coefficient kr j : ℂ) * Complex.exp (B.logarithm j z)) +
            B.background z kr) - B.background z kr := by ring
      _ = B.logarithm kr z - B.background z kr := by rw [← hdepKr]
  calc
    B.logarithm i z =
        (∑ j, (F.coefficient i j : ℂ) * Complex.exp (B.logarithm j z)) + B.background z i := hdepI
    _ = (∑ j, (F.coefficient o j : ℂ) * Complex.exp (B.logarithm j z)) +
        (∑ j, (F.coefficient kr j : ℂ) * Complex.exp (B.logarithm j z)) + B.background z i := by rw [hsum]
    _ = B.logarithm o z + B.logarithm kr z +
        (B.background z i - B.background z o - B.background z kr) := by rw [hsumO, hsumKr]; ring

end Hilbert16.MixedLayers
