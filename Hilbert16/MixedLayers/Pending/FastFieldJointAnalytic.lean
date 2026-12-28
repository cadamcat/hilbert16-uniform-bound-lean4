import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.OneRateLayers.Pending.JetSliceAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

private theorem mixedAnalyticAtFinAppend {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {m k : ℕ} {f : E → ComplexSpace m} {g : E → ComplexSpace k}
    {x : E} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private theorem mixedFastCoordinatesAppend {l r : ℕ} (x : ComplexSpace (l + r)) :
    Fin.append (fun i : Fin l => x (Fin.castAdd r i))
      (fun i : Fin r => x (Fin.natAdd l i)) = x := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

private theorem mixedFastZeroAppend {l r : ℕ} :
    Fin.append (0 : ComplexSpace l) (0 : ComplexSpace r) =
      (0 : ComplexSpace (l + r)) := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

private theorem mixedAppendZeroRight (n : ℕ) (x : ComplexSpace n) :
    Fin.append x (0 : ComplexSpace 0) = x := by
  have h0 : (0 : ComplexSpace 0) = Fin.elim0 := Subsingleton.elim _ _
  rw [h0, Fin.append_elim0]
  funext i
  simp

private theorem mixedProfileTaylorCoefficientZero {n : ℕ} (μ : Fin n → ℕ)
    (f : ComplexSpace n → ℂ) :
    profileTaylorCoefficient (p := 0) μ f 0 =
      complexProfileJet ((List.finRange n).flatMap fun i => List.replicate (μ i) i) f 0 /
        ∏ i : Fin n, ((μ i).factorial : ℂ) := by
  unfold profileTaylorCoefficient
  have hslice : (fun x : ComplexSpace n => f (Fin.append x (0 : ComplexSpace 0))) = f := by
    funext x
    rw [mixedAppendZeroRight n x]
  rw [hslice]

/-- Source: `08-mixed.tex:1–39,836–850,1084–1092`.

At μ=0 the reduced field is0. Otherwise write the original field as a jointly analytic function of fast coordinates E and remaining coordinates(v,eta), using the linear append map into S.field.domain. Apply the already proved analyticOnNhd_jet_slice with X0=0 and the profile word for μ, then divide by the fixed factorial product. The larger_room clause puts the entire displayed ordinary box in the slice domain; S.damped_center h changes the state center to0. Unfold mixedChartField/profileTaylorCoefficient, remove Fin.append with the empty p=0 block, and split the fast coordinates. Reuse the generic jet theorem instead of re-proving commutation of every jet.
Constants: FULL original ordinary state/parameter box; no μ-dependent radius or separate-analyticity inference. -/
theorem fastField_joint_analytic (S : MixedSpec) (h : S.damped = true)
    (μ : MixedFastIndex S) : AnalyticOnNhd ℂ (inputFieldRow S μ)
      (Metric.ball (0 : ℂ) S.stateRadius ×ˢ
        Metric.ball (complexify S.parameterCenter) S.parameterRadius) := by
  by_cases hμ : μ = 0
  · have hzero : inputFieldRow S μ = fun _ => (0 : ℂ) := by
      funext y
      simp [inputFieldRow, fastField, hμ]
    rw [hzero]
    intro y hy
    exact analyticAt_const
  · let n := S.left.count + S.right.count
    let p := S.ordinaryDimension
    let word : List (Fin n) := (List.finRange n).flatMap fun i => List.replicate (μ i) i
    let denominator := ∏ i : Fin n, ((μ i).factorial : ℂ)
    let arg : ComplexSpace n × (ℂ × ComplexSpace p) → ComplexSpace (n + 1 + p) :=
      fun z => Fin.append (Fin.append z.1 (fun _ : Fin 1 => z.2.1)) z.2.2
    let O : Set (ComplexSpace n × (ℂ × ComplexSpace p)) :=
      {z | arg z ∈ S.field.domain}
    let F : ComplexSpace n × (ℂ × ComplexSpace p) → ℂ :=
      fun z => S.field.value (arg z)
    have hargAt (z : ComplexSpace n × (ℂ × ComplexSpace p)) : AnalyticAt ℂ arg z := by
      have hfast : AnalyticAt ℂ (fun z : ComplexSpace n × (ℂ × ComplexSpace p) => z.1) z :=
        analyticAt_fst
      have hstateScalar : AnalyticAt ℂ
          (fun z : ComplexSpace n × (ℂ × ComplexSpace p) => z.2.1) z :=
        analyticAt_fst.comp analyticAt_snd
      have hstate : AnalyticAt ℂ
          (fun z : ComplexSpace n × (ℂ × ComplexSpace p) =>
            (fun _ : Fin 1 => z.2.1)) z := by
        apply AnalyticAt.pi
        intro i
        exact hstateScalar
      have heta : AnalyticAt ℂ
          (fun z : ComplexSpace n × (ℂ × ComplexSpace p) => z.2.2) z :=
        analyticAt_snd.comp analyticAt_snd
      change AnalyticAt ℂ
        (fun z => Fin.append (Fin.append z.1 (fun _ : Fin 1 => z.2.1)) z.2.2) z
      exact mixedAnalyticAtFinAppend (mixedAnalyticAtFinAppend hfast hstate) heta
    have hargAnalytic : AnalyticOnNhd ℂ arg Set.univ := by
      intro z hz
      exact hargAt z
    have hargContinuous : Continuous arg := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact (hargAt z).continuousAt
    have hO : IsOpen O := S.field.domain_open.preimage hargContinuous
    have hF : AnalyticOnNhd ℂ F O := by
      change AnalyticOnNhd ℂ (S.field.value ∘ arg) O
      exact S.field.analytic.comp
        (hargAnalytic.mono (by intro z hz; exact Set.mem_univ _))
        (by intro z hz; exact hz)
    have hjet := analyticOnNhd_jet_slice hO hF word (0 : ComplexSpace n)
    have hzeroMem (y : ℂ × ComplexSpace p)
        (hy : y ∈ Metric.ball (0 : ℂ) S.stateRadius ×ˢ
          Metric.ball (complexify S.parameterCenter) S.parameterRadius) :
        ((0 : ComplexSpace n), y) ∈ O := by
      rcases hy with ⟨hv, hη⟩
      have hcenter : S.stateCenter = 0 := S.damped_center h
      have hv' : ‖y.1 - (S.stateCenter : ℂ)‖ < S.stateRadius := by
        rw [hcenter]
        simpa [Metric.mem_ball, dist_eq_norm] using hv
      have hη' : ‖y.2 - complexify S.parameterCenter‖ < S.parameterRadius := by
        simpa [Metric.mem_ball, dist_eq_norm] using hη
      have hroom := S.larger_room (0 : ComplexSpace S.left.count)
        (0 : ComplexSpace S.right.count) y.1 y.2
        (by simpa using S.profileRadius_positive)
        (by simpa using S.profileRadius_positive) hv' hη'
      have hfastZero : Fin.append (0 : ComplexSpace S.left.count)
          (0 : ComplexSpace S.right.count) = (0 : ComplexSpace n) := by
        exact mixedFastZeroAppend
      have harg : arg (0, y) =
          Fin.append (Fin.append (Fin.append (0 : ComplexSpace S.left.count)
            (0 : ComplexSpace S.right.count)) (fun _ : Fin 1 => y.1)) y.2 := by
        dsimp [arg]
        rw [hfastZero]
      change arg (0, y) ∈ S.field.domain
      rw [harg]
      exact hroom
    have hjetBox : AnalyticOnNhd ℂ
        (fun y : ℂ × ComplexSpace p =>
          complexProfileJet word (fun X => F (X, y)) (0 : ComplexSpace n))
        (Metric.ball (0 : ℂ) S.stateRadius ×ˢ
          Metric.ball (complexify S.parameterCenter) S.parameterRadius) := by
      apply hjet.mono
      intro y hy
      exact hzeroMem y hy
    have hquotient : AnalyticOnNhd ℂ
        (fun y : ℂ × ComplexSpace p =>
          complexProfileJet word (fun X => F (X, y)) (0 : ComplexSpace n) / denominator)
        (Metric.ball (0 : ℂ) S.stateRadius ×ˢ
          Metric.ball (complexify S.parameterCenter) S.parameterRadius) :=
      hjetBox.div_const
    have hcoeff (y : ℂ × ComplexSpace p) :
        mixedChartField S y.2 μ y.1 =
          complexProfileJet word (fun X => F (X, y)) (0 : ComplexSpace n) / denominator := by
      have hprofile :
          (fun E : ComplexSpace n => S.field.value
            (Fin.append (Fin.append (Fin.append
              (fun i => E (Fin.castAdd S.right.count i))
              (fun i => E (Fin.natAdd S.left.count i)))
              (fun _ : Fin 1 => y.1)) y.2)) = (fun E => F (E, y)) := by
        funext E
        dsimp [F, arg]
        rw [mixedFastCoordinatesAppend E]
      unfold mixedChartField
      rw [mixedProfileTaylorCoefficientZero]
      simpa [word, denominator] using
        congrArg (fun g : ComplexSpace n → ℂ => complexProfileJet word g 0 / denominator)
          hprofile
    have hrow : inputFieldRow S μ =
        (fun y : ℂ × ComplexSpace p =>
          complexProfileJet word (fun X => F (X, y)) (0 : ComplexSpace n) / denominator) := by
      funext y
      simp only [inputFieldRow, fastField, if_neg hμ]
      exact hcoeff y
    have hopen : IsOpen
        (Metric.ball (0 : ℂ) S.stateRadius ×ˢ
          Metric.ball (complexify S.parameterCenter) S.parameterRadius) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    apply hquotient.congr hopen
    intro y hy
    exact (congrFun hrow y).symm

end Hilbert16.MixedLayers
