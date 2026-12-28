import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialPower
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# The fast-constant row of the field vanishes
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `mixedChartField S η 0 v` is `profileTaylorCoefficient (p := 0) 0 _ 0`, the
empty jet (`complexProfileJet []`) divided by an empty product, i.e. the field value at
zero fast profiles: `S.field.value (Fin.append (Fin.append (Fin.append 0 0) (fun _ => v)) η)`
(`List.finRange`/`flatMap` of `replicate 0` is `[]`; check the `Fin.append` bookkeeping by
`funext`/`Fin.addCases`). In the damped model `S.stateCenter = 0` (`S.damped_center h`), so
for `‖v‖ < S.stateRadius` this value is `0` by `S.fast_vanishing` (zero profiles have norm
`0 < S.profileRadius`). Thus the function is eventually `0` near `v = 0`
(`Metric.ball_mem_nhds`), and all its iterated derivatives at `0` vanish
(`Filter.EventuallyEq.iteratedDeriv_eq`, `iteratedDeriv_const`/`iteratedDeriv_zero_fun`). -/
/-- In the damped model the field vanishes at zero fast profiles, so its
fast-constant row has no state Taylor coefficients. -/
theorem mixedChartField_zero_row (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (j : ℕ) :
    iteratedDeriv j (mixedChartField S η 0) 0 = 0 := by
  have hzero (v : ℂ) (hv : ‖v‖ < S.stateRadius) :
      mixedChartField S η 0 v = 0 := by
    have hcenter := S.damped_center h
    have hstate : ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [hcenter] using hv
    have hvan := S.fast_vanishing (0 : ComplexSpace S.left.count)
      (0 : ComplexSpace S.right.count) v η
      (by simpa using S.profileRadius_positive)
      (by simpa using S.profileRadius_positive) hstate hη
      (by simp) (by simp)
    have hword :
        List.flatMap (fun _ : Fin (S.left.count + S.right.count) =>
          ([] : List (Fin (S.left.count + S.right.count))))
          (List.finRange (S.left.count + S.right.count)) = [] := by
      induction List.finRange (S.left.count + S.right.count) with
      | nil => rfl
      | cons i is ih => simp [ih]
    have hAppend0 {n : ℕ} (x : ComplexSpace n) (y : ComplexSpace 0) :
        Fin.append x y = x := by
      have hy : y = Fin.elim0 := Subsingleton.elim _ _
      rw [hy, Fin.append_elim0]
      funext i
      simp
    have hprofilesZero :
        Fin.append (0 : ComplexSpace S.left.count) (0 : ComplexSpace S.right.count) =
          (0 : ComplexSpace (S.left.count + S.right.count)) := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    have hprofilesFun :
        Fin.append (fun _ : Fin S.left.count => (0 : ℂ))
          (fun _ : Fin S.right.count => (0 : ℂ)) =
          (0 : ComplexSpace (S.left.count + S.right.count)) := by
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
    simpa [mixedChartField, profileTaylorCoefficient, complexProfileJet, hword, hAppend0,
      hprofilesZero, hprofilesFun] using hvan
  have hiter : ∀ n : ℕ, ∀ z : ℂ, ‖z‖ < S.stateRadius →
      iteratedDeriv n (mixedChartField S η 0) z = 0 := by
    intro n
    induction n with
    | zero =>
      intro z hz
      simpa using hzero z hz
    | succ n ih =>
      intro z hz
      rw [iteratedDeriv_succ]
      have hEq : (fun w : ℂ => iteratedDeriv n (mixedChartField S η 0) w) =ᶠ[nhds z]
          (fun _ => (0 : ℂ)) := by
        have hball : z ∈ Metric.ball (0 : ℂ) S.stateRadius := by
          simpa [Metric.mem_ball] using hz
        filter_upwards [(Metric.isOpen_ball : IsOpen (Metric.ball (0 : ℂ) S.stateRadius)).mem_nhds
          hball] with w hw
        exact ih w (by simpa [Metric.mem_ball] using hw)
      rw [Filter.EventuallyEq.deriv_eq hEq]
      simp
  exact hiter j 0 (by simpa using S.stateRadius_positive)

end Hilbert16.MixedLayers
