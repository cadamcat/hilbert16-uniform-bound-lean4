import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.Pending.DependentRowInputLog
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PrimaryVerticalThreshold
import Hilbert16.OneRateLayers.Pending.PrimaryVerticalThreshold.Derivative
import Hilbert16.OneRateLayers.Pending.StepExpAmbientJet
import Hilbert16.OneRateLayers.Pending.TruncationWeightSmooth
/-! # One common event detects first cutoff jets on a dependent row -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

private theorem analyticAt_complexOrdinaryPart (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexOrdinaryPart x := by
  rw [analyticAt_pi_iff]
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

private theorem packetInput_analyticAt (T : PacketTest F n b R) {z : ℂ}
    (hord : z ∈ T.ordinary.domain) (hpath : z ∈ T.path.domain) :
    AnalyticAt ℂ T.input z := by
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.addCases (fun a => ?_) (fun c => ?_) i
  · apply AnalyticAt.congr (analyticAt_pi_iff.mp (T.ordinary.holomorphic z hord) a)
    apply EventuallyEq.of_eq
    ext w
    simp [PacketTest.input, Fin.append_left]
  · apply AnalyticAt.congr
      ((analyticAt_pi_iff.mp (T.path.freeLog_analytic z hpath) c).cexp')
    apply EventuallyEq.of_eq
    ext w
    simp [PacketTest.input, Fin.append_right]

private theorem analyticAt_dependentRow (E : FlagChartExtension C)
    (x : ComplexSpace (n + k)) (hx : complexOrdinaryPart x ∈ E.domain) (r : Fin m) :
    AnalyticAt ℂ (fun y =>
      (∑ l : Fin m, (F.coefficient r l : ℂ) * flagScales E y l) +
        E.background (complexOrdinaryPart y) r) x := by
  have hscales := analyticAt_flagScales_on_chart E x hx
  have hsum : AnalyticAt ℂ
      (fun y => ∑ l : Fin m, (F.coefficient r l : ℂ) * flagScales E y l) x := by
    apply Finset.analyticAt_fun_sum
    intro l _
    exact analyticAt_const.mul ((analyticAt_pi_iff.mp hscales) l)
  have hbg : AnalyticAt ℂ (fun y => E.background (complexOrdinaryPart y) r) x :=
    (E.background_analytic r (complexOrdinaryPart x) hx).comp
      (analyticAt_complexOrdinaryPart x)
  exact hsum.add hbg

/-- A nonzero derivative of a composition forces a nonzero derivative of the
outer map: the chain rule writes the composition as the outer derivative
applied after the inner one. -/
private theorem fderiv_outer_ne_zero {E G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {g : G → H} {f : E → G} {x : E}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x)
    (hcomp : fderiv ℝ (g ∘ f) x ≠ 0) :
    fderiv ℝ g (f x) ≠ 0 := by
  intro hzero
  apply hcomp
  rw [(hg.hasFDerivAt.comp x hf.hasFDerivAt).fderiv, hzero]
  ext v
  simp

/-- One supported threshold makes every positive rescaling of the dependent-row
step cutoff have a nonzero ambient first jet at the actual input of each room
from its backstep cut.
Source: `02-flags.tex:288–364,581–727`; `04-calculus.tex:95–109,141–158`;
`07-regular.tex:511–526`.
Use the primary vertical event once. On an open room, the exact dependent-row
identity identifies the band logarithm with the ambient row composed with the
test input. The input is holomorphic there; the chain rule transfers its
nonzero vertical derivative to a nonzero ambient differential. The dependent
scale is the exponential of that same row, so its norm is the exponential of
the real part. Apply the positive-step ambient lemma at that same input.
The threshold is chosen before all positive multipliers and offsets. -/
theorem exists_dependentRow_cutoff_firstJet_threshold
    (E : FlagChartExtension C) (T : ControlledPacketTests F b R ι)
    (hTaylor : 1 ≤ R.taylorOrder) (hchart : R.ordinary.larger ⊆ E.domain)
    (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (r σ : Fin m) (hdep : r ∉ Set.range F.freeNode) (hrσ : r < σ)
    (hpositive : 0 < F.coefficient r σ)
    (hbefore : ∀ l : Fin m, l < σ → F.coefficient r l = 0) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (j : Fin m), j ≤ σ → ∀ z : ℂ,
        z ∈ ((T.test i).geometry.room sign j).domain →
        (T.test i).workingAnchor - R.backstep ≤ z.re →
        H.Ready (T.test i).path z.re →
        ∀ a offset : ℝ, 0 < a →
          ∃ slot : ComplexDerivativeSlot (n + k),
            complexIndependentJet [slot]
              (fun y : ComplexSpace (n + k) =>
                (analyticStep (a * ‖flagScales E y r‖ - offset) : ℂ))
              ((T.test i).input z) ≠ 0 := by
  obtain ⟨H, hsupport, hvert0⟩ :=
    exists_primary_vertical_threshold T hTaylor r σ hdep hrσ hpositive hbefore
  refine ⟨H, hsupport, ?_⟩
  intro i sign j hjσ z hz hf hready a offset ha
  let Tt := T.test i
  let x : ComplexSpace (n + k) := Tt.input z
  let L : ComplexSpace (n + k) → ℂ := fun y =>
    (∑ l : Fin m, (F.coefficient r l : ℂ) * flagScales E y l) +
      E.background (complexOrdinaryPart y) r
  let ℓ : ℂ → ℂ := (Tt.geometry.determination sign j).logarithm r
  have hnorm : ∀ y, ‖flagScales E y r‖ = Real.exp (L y).re := by
    intro y
    rw [flagScales_dependent_eq_exp E y hdep]
    exact Complex.norm_exp (L y)
  have hxord : complexOrdinaryPart x = Tt.ordinary.value z := by
    funext t
    simp [x, complexOrdinaryPart, PacketTest.input, Fin.append_left]
  have hxdom : complexOrdinaryPart x ∈ E.domain := by
    rw [hxord]
    exact hchart ((Tt.full_ordinary_range sign j z hz hf).2)
  have hL : AnalyticAt ℂ L x := analyticAt_dependentRow E x hxdom r
  have hinput : AnalyticAt ℂ Tt.input z :=
    packetInput_analyticAt Tt ((Tt.full_ordinary_range sign j z hz hf).1)
      (Tt.geometry.path_domain sign j hz)
  have hEq : L ∘ Tt.input =ᶠ[𝓝 z] ℓ := by
    filter_upwards [(bandRoom_domain_open (Tt.geometry.room sign j)).mem_nhds hz] with w hw
    exact dependentRow_input_eq_logarithm E Tt hw ((hrooms i).1 sign j w hw) hdep
  have hfdℓ : fderiv ℝ ℓ z ≠ 0 := by
    intro hzero
    apply hvert0 i sign j hjσ z hz hf hready
    change (fderiv ℝ ℓ z) Complex.I = 0
    rw [hzero]
    simp
  have hfdComp : fderiv ℝ (L ∘ Tt.input) z ≠ 0 := by
    rw [hEq.fderiv_eq]
    exact hfdℓ
  have hfdL : fderiv ℝ L x ≠ 0 :=
    fderiv_outer_ne_zero (hL.differentiableAt.restrictScalars (𝕜 := ℝ))
      (hinput.differentiableAt.restrictScalars (𝕜 := ℝ)) hfdComp
  obtain ⟨slot, hslot⟩ :=
    stepExp_singleton_jet_of_fderiv_ne_zero L x a offset ha hL.differentiableAt hfdL
  refine ⟨slot, ?_⟩
  simpa [hnorm] using hslot

end Hilbert16.OneRateLayers
