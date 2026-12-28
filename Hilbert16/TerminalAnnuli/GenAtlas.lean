import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.TransverseRegular
/-!
# Generalized logarithmic chart atlases

A generalized atlas computes a chart clock and state of a physical point from
a field-only parameter block and the point, jointly analytically on open chart
domains covering the piece. Unlike a `LogChartAtlas`, the clock and state are
not tied to the logarithm of the prepared chart: for straightened letters the
state is the logarithm of the state chart shifted by the real part of the
torus straightening. Regularity is stated existentially — the chart
differentials in the physical directions together with a direction killing
the clock but not the state — which is all the endpoint tie argument needs.
Every logarithmic chart atlas is a generalized atlas.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A finite jointly analytic generalized chart atlas of a prepared piece.
Coverage is relativized to an explicit charted set of field-point pairs:
straightened charts are cell-local (the straightening division needs its
ball), so global coverage cannot hold for them; routing at assembly uses
the underlying logarithmic coverage plus cell bounds. -/
structure GenAtlas (P : ScalarIdentityPiece A) where
  sign : ℚ
  sign_cases : sign = 1 ∨ sign = -1
  paramCount : ℕ
  param : PolynomialVectorField → Space paramCount
  count : ℕ
  domain : Fin count → Set (Space (paramCount + 2))
  domain_open : ∀ j, IsOpen (domain j)
  clock : Fin count → Space (paramCount + 2) → ℝ
  state : Fin count → Space (paramCount + 2) → ℝ
  clock_analytic : ∀ j, AnalyticOnNhd ℝ (clock j) (domain j)
  state_analytic : ∀ j, AnalyticOnNhd ℝ (state j) (domain j)
  charted : Set (PolynomialVectorField × Plane)
  covered : ∀ V, V.DegreeLE d → ∀ z : Plane,
    Fin.append (A.parameter V) (planeCoordinates z) ∈ P.region → (V, z) ∈ charted →
      ∃ j, Fin.append (param V) (planeCoordinates z) ∈ domain j
  regular : ∀ V, V.DegreeLE d → ∀ (j : Fin count) (z₀ : Plane),
    Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region →
    Fin.append (param V) (planeCoordinates z₀) ∈ domain j →
    0 < (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z₀))).2 →
    ∃ dΘ dΥ : Plane →L[ℝ] ℝ,
      HasFDerivAt (fun z => clock j (Fin.append (param V) (planeCoordinates z))) dΘ z₀ ∧
      HasFDerivAt (fun z => state j (Fin.append (param V) (planeCoordinates z))) dΥ z₀ ∧
      ∃ w : Plane, dΘ w = 0 ∧ dΥ w ≠ 0

/-- The same atlas with the reversed clock orientation. -/
def GenAtlas.neg (G : GenAtlas P) : GenAtlas P where
  sign := -G.sign
  sign_cases := by rcases G.sign_cases with h | h <;> simp [h]
  paramCount := G.paramCount
  param := G.param
  count := G.count
  domain := G.domain
  domain_open := G.domain_open
  clock := fun j x => -G.clock j x
  state := G.state
  clock_analytic := fun j => (G.clock_analytic j).neg
  state_analytic := G.state_analytic
  charted := G.charted
  covered := G.covered
  regular := by
    intro V hV j z₀ hz₀ hdom hu
    obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ := G.regular V hV j z₀ hz₀ hdom hu
    refine ⟨-dΘ, dΥ, ?_, hΥ, w, ?_, hwne⟩
    · exact hΘ.neg
    · simp [hw0]

theorem genAppend_analytic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    {f : E → Space m} {g : E → Space n} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => Fin.append (f y) (g y)) y := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) idx
  · simp only [Fin.append_left]
    exact analyticAt_pi_iff.mp hf l
  · simp only [Fin.append_right]
    exact analyticAt_pi_iff.mp hg l

/-- Every logarithmic chart atlas is a generalized atlas. The regularity is
chart regularity of the piece: the logarithmic derivatives in the physical
directions, with a direction killing the clock differential. -/
def genOfAtlas (C : LogChartAtlas P) : GenAtlas P where
  sign := C.sign
  sign_cases := C.sign_cases
  paramCount := C.paramCount
  param := C.param
  count := C.count
  domain := C.domain
  domain_open := C.domain_open
  clock := C.clock
  state := C.state
  clock_analytic := C.clock_analytic
  state_analytic := C.state_analytic
  charted := Set.univ
  covered := by
    intro V hV z hz _
    obtain ⟨j, hj⟩ := C.covered V hV z hz
    exact ⟨j, hj⟩
  regular := by
    intro V hV j z₀ hz₀ hdom hu
    set p := A.parameter V with hp
    set g : Plane → Plane := fun z => P.coordinate (Fin.append p (planeCoordinates z)) with hg
    have hgan : AnalyticAt ℝ g z₀ := P.coordinate_analytic p z₀ hz₀
    have hgd := hgan.differentiableAt.hasFDerivAt
    have hτpos : 0 < (g z₀).1 := P.positive_clock _ hz₀
    obtain ⟨hlogτ, hlogu⟩ := log_chart_hasFDerivAt hgd hτpos hu
    have hnear : ∀ᶠ z in 𝓝 z₀, (Fin.append p (planeCoordinates z) ∈ P.region) ∧
        Fin.append (C.param V) (planeCoordinates z) ∈ C.domain j := by
      have hpc : Continuous (fun z : Plane => Fin.append (C.param V) (planeCoordinates z)) := by
        refine continuous_iff_continuousAt.mpr fun z => ?_
        refine (genAppend_analytic (f := fun _ : Plane => C.param V) analyticAt_const ?_).continuousAt
        refine AnalyticAt.pi fun idx => ?_
        fin_cases idx
        · exact analyticAt_fst
        · exact analyticAt_snd
      exact Filter.Eventually.and
        (show ∀ᶠ z in 𝓝 z₀, Fin.append p (planeCoordinates z) ∈ P.region from
          (P.region_fiber_open p).mem_nhds hz₀)
        (show ∀ᶠ z in 𝓝 z₀, Fin.append (C.param V) (planeCoordinates z) ∈ C.domain j from
          hpc.continuousAt.preimage_mem_nhds ((C.domain_open j).mem_nhds hdom))
    set dΘ := (C.sign : ℝ) • (((g z₀).1)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (fderiv ℝ g z₀)) with hdΘ
    set dΥ := ((g z₀).2)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g z₀) with hdΥ
    have hΘ : HasFDerivAt (fun z => C.clock j (Fin.append (C.param V) (planeCoordinates z)))
        dΘ z₀ := by
      apply (hlogτ.const_mul (C.sign : ℝ)).congr_of_eventuallyEq
      filter_upwards [hnear] with z hz
      exact (C.identity V hV j z hz.1 hz.2).1
    have hΥ : HasFDerivAt (fun z => C.state j (Fin.append (C.param V) (planeCoordinates z)))
        dΥ z₀ := by
      apply hlogu.congr_of_eventuallyEq
      filter_upwards [hnear] with z hz
      exact (C.identity V hV j z hz.1 hz.2).2
    refine ⟨dΘ, dΥ, hΘ, hΥ, ?_⟩
    obtain ⟨w, hw0⟩ := (P.chart_regular p z₀ hz₀).2 ((0 : ℝ), (1 : ℝ))
    have hw : (fderiv ℝ g z₀) w = ((0 : ℝ), (1 : ℝ)) := hw0
    have hune : ((g z₀).2) ≠ 0 := hu.ne'
    refine ⟨w, by simp [hdΘ, hw], ?_⟩
    intro h0
    have hval : dΥ w = ((g z₀).2)⁻¹ := by simp [hdΥ, hw]
    rw [hval] at h0
    exact inv_ne_zero hune h0

#print axioms GenAtlas.neg
#print axioms genOfAtlas

/-- The chart differentials of a logarithmic atlas, for reuse by
straightened atlases built over the same charts. -/
theorem logAtlas_regTriple (C : LogChartAtlas P) (V : PolynomialVectorField)
    (hV : V.DegreeLE d) (j : Fin C.count) (z₀ : Plane)
    (hz₀ : Fin.append (A.parameter V) (planeCoordinates z₀) ∈ P.region)
    (hdom : Fin.append (C.param V) (planeCoordinates z₀) ∈ C.domain j)
    (hu : 0 < (P.coordinate (Fin.append (A.parameter V) (planeCoordinates z₀))).2) :
    ∃ dΘ dΥ : Plane →L[ℝ] ℝ,
      HasFDerivAt (fun z => C.clock j (Fin.append (C.param V) (planeCoordinates z)))
        dΘ z₀ ∧
      HasFDerivAt (fun z => C.state j (Fin.append (C.param V) (planeCoordinates z)))
        dΥ z₀ ∧
      ∃ w : Plane, dΘ w = 0 ∧ dΥ w ≠ 0 :=
  (genOfAtlas C).regular V hV j z₀ hz₀ hdom hu

#print axioms logAtlas_regTriple

end Hilbert16.TerminalAnnuli
