import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.GenAtlas
/-!
# Regularity of literal chart slots in the physical endpoint

At a physical point of the piece in the base of a literal chart, the clock
and state slots of the chart are the prepared clock and state nearby, so
their differentials are the components of the bijective chart differential;
some physical direction kills the clock differential but not the state
differential.
Source: 09-subdivision.tex:78-105; 10-terminal.tex:764-844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-
Proof sketch (mirror of `Hilbert16.TerminalAnnuli.genOfAtlas`, field `regular`,
in Hilbert16/TerminalAnnuli/GenAtlas.lean, without the logarithms).
Put `g z := P.coordinate (Fin.append (A.parameter V) (planeCoordinates z))`, analytic at
`z₀` by `P.coordinate_analytic`. Near `z₀` the point stays in the region
(`P.region_fiber_open`) and in the chart base (`(L0.chart j).graph.base_open`, continuity
of `z ↦ Fin.append (L0.param V) (planeCoordinates z)` as in `genOfAtlas`), so by
`L0.identity V hV j` the slots agree with `(g z).1` and `(g z).2` eventually
(`HasFDerivAt.congr_of_eventuallyEq`). Take
`dΘ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g z₀)` and
`dΥ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g z₀)`; surjectivity in
`P.chart_regular` gives `w` with `fderiv ℝ g z₀ w = (0, 1)`.
-/
theorem literal_chart_regular (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (V : PolynomialVectorField) (hV : V.DegreeLE d) (j : Fin L0.count) (z₀ : Plane)
    (hz₀ : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region)
    (hdom : Fin.append (L0.param V) (planeCoordinates z₀) ∈ (L0.chart j).graph.base) :
    ∃ dΘ dΥ : Plane →L[ℝ] ℝ,
      HasFDerivAt (fun z => L0.slot j (L0.clockSlot j)
        (Fin.append (L0.param V) (planeCoordinates z))) dΘ z₀ ∧
      HasFDerivAt (fun z => L0.slot j (L0.stateSlot j)
        (Fin.append (L0.param V) (planeCoordinates z))) dΥ z₀ ∧
      ∃ w : Plane, dΘ w = 0 ∧ dΥ w ≠ 0 := by
  set p := A.parameter V with hp
  set g : Plane → Plane := fun z => P.coordinate (Fin.append p (planeCoordinates z)) with hg
  have hgan : AnalyticAt ℝ g z₀ := P.coordinate_analytic p z₀ hz₀
  have hgd := hgan.differentiableAt.hasFDerivAt
  have hnear : ∀ᶠ z in 𝓝 z₀,
      (Fin.append p (planeCoordinates z) ∈ P.region) ∧
        Fin.append (L0.param V) (planeCoordinates z) ∈ (L0.chart j).graph.base := by
    have hpc : Continuous (fun z : Plane => Fin.append (L0.param V) (planeCoordinates z)) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      refine (genAppend_analytic (f := fun _ : Plane => L0.param V) analyticAt_const ?_).continuousAt
      refine AnalyticAt.pi fun idx => ?_
      fin_cases idx
      · exact analyticAt_fst
      · exact analyticAt_snd
    exact Filter.Eventually.and
      (show ∀ᶠ z in 𝓝 z₀, Fin.append p (planeCoordinates z) ∈ P.region from
        (P.region_fiber_open p).mem_nhds hz₀)
      (show ∀ᶠ z in 𝓝 z₀,
          Fin.append (L0.param V) (planeCoordinates z) ∈ (L0.chart j).graph.base from
        hpc.continuousAt.preimage_mem_nhds ((L0.chart j).graph.base_open.mem_nhds hdom))
  set dΘ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g z₀) with hdΘ
  set dΥ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g z₀) with hdΥ
  have hτ : HasFDerivAt (fun z => (g z).1) dΘ z₀ := by
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp z₀ hgd
  have hυ : HasFDerivAt (fun z => (g z).2) dΥ z₀ := by
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp z₀ hgd
  have hΘ : HasFDerivAt (fun z => L0.slot j (L0.clockSlot j)
      (Fin.append (L0.param V) (planeCoordinates z))) dΘ z₀ := by
    apply hτ.congr_of_eventuallyEq
    filter_upwards [hnear] with z hz
    exact (L0.identity V hV j z hz.1 hz.2).1
  have hΥ : HasFDerivAt (fun z => L0.slot j (L0.stateSlot j)
      (Fin.append (L0.param V) (planeCoordinates z))) dΥ z₀ := by
    apply hυ.congr_of_eventuallyEq
    filter_upwards [hnear] with z hz
    exact (L0.identity V hV j z hz.1 hz.2).2
  refine ⟨dΘ, dΥ, hΘ, hΥ, ?_⟩
  obtain ⟨w, hw0⟩ := (P.chart_regular p z₀ hz₀).2 ((0 : ℝ), (1 : ℝ))
  have hw : (fderiv ℝ g z₀) w = ((0 : ℝ), (1 : ℝ)) := hw0
  refine ⟨w, ?_, ?_⟩
  · simp [hdΘ, hw]
  · simp [hdΥ, hw]

end Hilbert16.BoxKernels
