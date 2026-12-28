import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointFlow.EndpointFlowGerm
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.EndpointIntegrals.FlowConstancy
import Hilbert16.TerminalAnnuli.EndpointTie
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.SubarcClock
import Hilbert16.TerminalAnnuli.TransverseRegular
/-!
# Actual subarcs represented by logarithmic mixed letters

For an actual subarc whose clock-ordered ends give admitted arguments, the
actual endpoint flow germ, the vanishing of the letter mismatch along every
nearby flow, and the transverse regularity of the mismatch in the proposed
right endpoint give an exact tied endpoint identity.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable {nL nR : ℕ}

theorem append_analytic' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m n : ℕ}
    {f : E → Space m} {g : E → Space n} {y : E}
    (hf : AnalyticAt ℝ f y) (hg : AnalyticAt ℝ g y) :
    AnalyticAt ℝ (fun y => Fin.append (f y) (g y)) y := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun l => ?_) (fun l => ?_) idx
  · simp only [Fin.append_left]
    exact analyticAt_pi_iff.mp hf l
  · simp only [Fin.append_right]
    exact analyticAt_pi_iff.mp hg l

theorem endpointPair_analytic (w : Space 4 × Plane) :
    AnalyticAt ℝ (fun w : Space 4 × Plane => endpointPair (leftEndpoint w.1) w.2) w := by
  refine AnalyticAt.pi fun idx => ?_
  fin_cases idx
  · exact ((ContinuousLinearMap.proj 0 : Space 4 →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst
  · exact ((ContinuousLinearMap.proj 1 : Space 4 →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst
  · exact analyticAt_fst.comp analyticAt_snd
  · exact analyticAt_snd.comp analyticAt_snd

section RightFactor

variable (C : LogChartAtlas P) (i j : Fin C.count) {ε : ℝ} (N : AnnulusForm P ε)
  (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount) (M : MixedRoom D.spec)
  (V : PolynomialVectorField) (eL : Plane)

/-- The right chart clock of a physical point. -/
def rClock (z : Plane) : ℝ := C.clock j (Fin.append (C.param V) (planeCoordinates z))

/-- The right chart state of a physical point. -/
def rState (z : Plane) : ℝ := C.state j (Fin.append (C.param V) (planeCoordinates z))

/-- Left clock of the fixed left point. -/
def lc0 : ℝ := C.clock i (Fin.append (C.param V) (planeCoordinates eL))

/-- Left state of the fixed left point. -/
def ls0 : ℝ := C.state i (Fin.append (C.param V) (planeCoordinates eL))

/-- Left amplitudes of the fixed left point. -/
def leftAmp0 : Space nL := fun l => annulusChi N (A.parameter V) (D.σ (.inl l)) *
  Real.exp ((D.a (D.σ (.inl l)) : ℝ) * lc0 C i V eL + (D.β (D.σ (.inl l)) : ℝ) * ls0 C i V eL)

/-- Right amplitudes as a function of the right clock. -/
def rightAmpAt (ϑ : ℝ) : Space nR := fun l => annulusChi N (A.parameter V) (D.σ (.inr l)) *
  Real.exp ((D.a (D.σ (.inr l)) : ℝ) * ϑ + (D.β (D.σ (.inr l)) : ℝ) * ls0 C i V eL +
    (D.β (D.σ (.inr l)) : ℝ) * (signedAmp C N (A.parameter V) * (ϑ - lc0 C i V eL)))

/-- The argument tuple as a function of the right clock. -/
def argsTupleAt (ϑ : ℝ) : MixedArguments nL nR (N.factor.ordinaryCount + 1) :=
  (ϑ - lc0 C i V eL, (D.κ : ℝ) * signedAmp C N (A.parameter V) * (ϑ - lc0 C i V eL),
    leftAmp0 C i N D V eL, rightAmpAt C i N D V eL ϑ, 0,
    Fin.snoc (α := fun _ => ℝ) (N.factor.ordinary (A.parameter V))
      (signedAmp C N (A.parameter V)))

/-- Mixed arguments as a function of the right clock, for a fixed left point. -/
def argsAt (ϑ : ℝ) : MixedPoint D.spec :=
  (mixedEquiv nL nR (N.factor.ordinaryCount + 1)).symm (argsTupleAt C i N D V eL ϑ)

/-- The flow side of the mismatch as a function of the right clock. -/
def flowSide (ϑ : ℝ) : ℝ :=
  ls0 C i V eL + signedAmp C N (A.parameter V) * (ϑ - lc0 C i V eL) +
    M.kernel.transfer (argsAt C i N D V eL ϑ)

theorem logArgs_right (z : Plane) :
    logArgsOf C i j D (Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N)
      (annulusChi N) V) (endpointPair eL z)) = argsAt C i N D V eL (rClock C j V z) := by
  show (mixedEquiv nL nR (N.factor.ordinaryCount + 1)).symm _ =
    (mixedEquiv nL nR (N.factor.ordinaryCount + 1)).symm _
  congr 1
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · simp [argsTupleAt, lLen, lΘR, lΘL, rightPt_letter, leftPt_letter, rClock, lc0]
  · simp [argsTupleAt, lLen, lΘR, lΘL, rightPt_letter, leftPt_letter, rClock, lc0]
  · funext l
    simp [argsTupleAt, leftAmp0, lE, lΘL, lΥL, leftPt_letter, lc0, ls0]
    try rfl
  · funext l
    simp [argsTupleAt, rightAmpAt, lH, lΘR, lΘL, lΥL, lLen, rightPt_letter, leftPt_letter,
      rClock, lc0, ls0]
    try rfl
  · simp [argsTupleAt]
  · simp [argsTupleAt]
    try rfl

theorem logMismatch_right (z : Plane) :
    logMismatch C i j D M (Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N)
      (annulusChi N) V) (endpointPair eL z)) =
      rState C j V z - flowSide C i N D M V eL (rClock C j V z) := by
  rw [logMismatch, logArgs_right]
  simp only [logOutput, lΥR, lΥL, lLen, lΘR, lΘL, rightPt_letter, leftPt_letter,
    rightEndpoint_endpointPair, leftEndpoint_endpointPair, lA0_letter, flowSide, rState,
    rClock, lc0, ls0]
  ring

theorem argsAt_analytic (ϑ : ℝ) : AnalyticAt ℝ (argsAt C i N D V eL) ϑ := by
  have hH : AnalyticAt ℝ (rightAmpAt C i N D V eL) ϑ := by
    refine AnalyticAt.pi fun l => ?_
    exact analyticAt_const.mul ((((analyticAt_const.mul analyticAt_id).add analyticAt_const).add
      (analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)))).rexp)
  have ht : AnalyticAt ℝ (argsTupleAt C i N D V eL) ϑ :=
    (analyticAt_id.sub analyticAt_const).prod
      ((analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).prod
        (analyticAt_const.prod (hH.prod (analyticAt_const.prod analyticAt_const))))
  exact ((mixedEquiv nL nR (N.factor.ordinaryCount + 1)).symm.toContinuousLinearMap.analyticAt
    _).comp ht

end RightFactor

/-- An actual subarc with admitted clock-ordered ends is represented by the
logarithmic letter. -/
theorem log_terminal_subarc (C : LogChartAtlas P) (i j : Fin C.count) {ε : ℝ}
    (N : AnnulusForm P ε) (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount) (M : MixedRoom D.spec)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = N.factor.field)
    (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (sys : TerminalLetterSystem (logPresentation C i j D M))
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hκ : (D.κ : ℝ) * |signedAmp C N (A.parameter V)| = signedAmp C N (A.parameter V))
    (hκ' : (D.κ : ℝ) * signedAmp C N (A.parameter V) = |signedAmp C N (A.parameter V)|)
    (hbase : Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish)) ∈ logBase i j D M) :
    Nonempty (TerminalSubarc (logLetter C i j D M lib sys N.factor.ordinary (signedAmp C N)
      (annulusChi N)) V curve start finish) := by
  set p := A.parameter V with hp
  set π := logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V with hπ
  set e := endpointPair (curve start) (curve finish) with he
  set U : Set Plane := {z | Fin.append p (planeCoordinates z) ∈ P.region} with hU
  have hUopen : IsOpen U := P.region_fiber_open p
  have href : ∀ t ∈ Icc start finish, curve t ∈ U := fun t ht => h.admissible t ht
  have hfinI : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hfinU : curve finish ∈ U := href finish hfinI
  have hVne : V.toFun (curve finish) ≠ 0 := by
    intro h0
    have hcv := P.clock_velocity p (curve finish) hfinU
    rw [A.recovery V h.degree, h0, map_zero] at hcv
    exact P.clock_nonzero _ hfinU hcv
  obtain ⟨hor, hhor⟩ : ∃ hor : Bool, physicalClock hor (V.toFun (curve finish)) ≠ 0 := by
    by_cases h1 : (V.toFun (curve finish)).1 = 0
    · refine ⟨false, ?_⟩
      intro h2
      exact hVne (Prod.ext h1 (by simpa [physicalClock] using h2))
    · exact ⟨true, by simpa [physicalClock] using h1⟩
  obtain ⟨G, hGclock, hGdur, hGfol, hGstay⟩ := Packages.endpoint_flow_germ_proof V curve
    h.solution start finish h.ordered U hUopen href hor hhor
  have hactual : hitPoint G e = rightEndpoint e := by
    rw [hitPoint_reference hGdur hGfol, he, rightEndpoint_endpointPair]
  -- the two-point mismatch
  set ι : Space 4 × Plane → Space (logParamCount C + 4) :=
    fun w => Fin.append π (endpointPair (leftEndpoint w.1) w.2) with hι
  set Mf : Space 4 × Plane → ℝ := fun w => logMismatch C i j D M (ι w) with hMf
  have hι_an : ∀ w, AnalyticAt ℝ ι w := fun w => by
    show AnalyticAt ℝ (fun w : Space 4 × Plane =>
      Fin.append π (endpointPair (leftEndpoint w.1) w.2)) w
    exact append_analytic' (f := fun _ => π)
      (g := fun w : Space 4 × Plane => endpointPair (leftEndpoint w.1) w.2)
      analyticAt_const (endpointPair_analytic w)
  have hι_e : ι (e, rightEndpoint e) = Fin.append π e := by
    simp only [hι, endpointPair_left_right]
  have hbase' : ι (e, rightEndpoint e) ∈ logBase i j D M := by rw [hι_e]; exact hbase
  have hMf_an : AnalyticAt ℝ Mf (e, rightEndpoint e) :=
    ((logPresentation C i j D M).mismatch_analytic _ hbase').comp (hι_an _)
  -- vanishing along every nearby flow
  have hzero : ∀ᶠ x in 𝓝 e, Mf (x, hitPoint G x) = 0 := by
    have hcont : ContinuousAt (fun x => ι (x, hitPoint G x)) e :=
      (hι_an _).continuousAt.comp
        (continuousAt_id.prodMk (hitPoint_analyticOn G e G.contains).continuousAt)
    have hval : (fun x => ι (x, hitPoint G x)) e ∈ logBase i j D M := by
      simp only; rw [hactual]; exact hbase'
    filter_upwards [G.room_open.mem_nhds G.contains,
      hcont.preimage_mem_nhds ((logBase_open i j D M).mem_nhds hval)] with x hxG hxB
    have hT : 0 < G.time x := G.time_positive x hxG
    have hinit : G.flow x 0 = leftEndpoint x := G.initial x hxG
    have hpath := log_mismatch_zero_on_path C i j N hm hc D M hDa hDβ hDF V h.degree hκ hκ'
      (G.flow x) hT (fun s hs => G.solution x hxG s hs) (fun s hs => hGstay x hxG s hs)
      (by rw [hinit]; exact hxB)
    rw [hinit] at hpath
    exact hpath
  -- transverse regularity
  have hreg : fderiv ℝ Mf (e, rightEndpoint e) (0, perpDirection G.horizontalClock) ≠ 0 := by
    set eR := rightEndpoint e with heR
    have heR' : eR = curve finish := by rw [heR, he, rightEndpoint_endpointPair]
    set eL := leftEndpoint e with heL
    have heL' : eL = curve start := by rw [heL, he, leftEndpoint_endpointPair]
    set φ : Plane → ℝ := fun z => Mf (e, z) with hφdef
    have hφeq : φ = fun z => rState C j V z - flowSide C i N D M V eL (rClock C j V z) := by
      funext z
      exact logMismatch_right C i j N D M V eL z
    -- right chart charts the true logarithmic chart near the right end
    have hrdom : Fin.append (C.param V) (planeCoordinates eR) ∈ C.domain j := by
      have h1 := hbase.1.2
      rwa [rightPt_letter, rightEndpoint_endpointPair, ← heR'] at h1
    have heRU : eR ∈ U := by rw [heR']; exact hfinU
    set g : Plane → Plane := fun z => P.coordinate (Fin.append p (planeCoordinates z)) with hg
    have hgan : AnalyticAt ℝ g eR := P.coordinate_analytic p eR heRU
    have hgd := hgan.differentiableAt.hasFDerivAt
    have hτpos : 0 < (g eR).1 := P.positive_clock _ heRU
    have hupos : 0 < (g eR).2 := N.positive_state _ heRU
    obtain ⟨hlogτ, hlogu⟩ := log_chart_hasFDerivAt hgd hτpos hupos
    have hnear : ∀ᶠ z in 𝓝 eR, z ∈ U ∧
        Fin.append (C.param V) (planeCoordinates z) ∈ C.domain j := by
      have hpc : Continuous (fun z : Plane => Fin.append (C.param V) (planeCoordinates z)) := by
        refine continuous_iff_continuousAt.mpr fun z => ?_
        refine (append_analytic' (f := fun _ : Plane => C.param V) analyticAt_const ?_).continuousAt
        refine AnalyticAt.pi fun idx => ?_
        fin_cases idx
        · exact analyticAt_fst
        · exact analyticAt_snd
      exact Filter.Eventually.and (show ∀ᶠ z in 𝓝 eR, z ∈ U from hUopen.mem_nhds heRU)
        (show ∀ᶠ z in 𝓝 eR, Fin.append (C.param V) (planeCoordinates z) ∈ C.domain j from
          hpc.continuousAt.preimage_mem_nhds ((C.domain_open j).mem_nhds hrdom))
    have hΘ : HasFDerivAt (rClock C j V) ((C.sign : ℝ) • (((g eR).1)⁻¹ •
        (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g eR))) eR := by
      apply (hlogτ.const_mul (C.sign : ℝ)).congr_of_eventuallyEq
      filter_upwards [hnear] with z hz
      exact (C.identity V h.degree j z hz.1 hz.2).1
    have hΥ : HasFDerivAt (rState C j V) (((g eR).2)⁻¹ •
        (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g eR)) eR := by
      apply hlogu.congr_of_eventuallyEq
      filter_upwards [hnear] with z hz
      exact (C.identity V h.degree j z hz.1 hz.2).2
    -- the flow side is differentiable at the right clock
    have hargs_dom : argsAt C i N D V eL (rClock C j V eR) ∈ M.domain := by
      have h3 := logArgs_right C i j N D V eL eR
      have hpair : endpointPair eL eR = e := by rw [heL, heR, endpointPair_left_right]
      rw [hpair] at h3
      rw [← h3]
      exact hbase.2
    have hflow_d : DifferentiableAt ℝ (flowSide C i N D M V eL) (rClock C j V eR) := by
      have htr := (M.transfer_analytic _ hargs_dom).comp (argsAt_analytic C i N D V eL _)
      exact ((analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub
        analyticAt_const))).add htr).differentiableAt
    set Ψ' := deriv (flowSide C i N D M V eL) (rClock C j V eR) with hΨ'
    have hφd : HasFDerivAt φ (((g eR).2)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g eR) -
        (Ψ' * C.sign) • (((g eR).1)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g eR)))
        eR := by
      rw [hφeq, mul_smul]
      exact hΥ.sub (hflow_d.hasDerivAt.comp_hasFDerivAt eR hΘ)
    set ℓ := ((g eR).2)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g eR) -
        (Ψ' * C.sign) • (((g eR).1)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g eR))
      with hℓ
    have hℓne : ℓ ≠ 0 :=
      log_chart_combination_ne_zero (P.chart_regular p eR heRU).2 hupos (Ψ' * C.sign)
    -- the mismatch vanishes along the reference curve near the finish
    have hcurve : Continuous curve :=
      continuous_iff_continuousAt.mpr fun t => (h.solution t).continuousAt
    obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_superset_of_Icc (hUopen.preimage hcurve) href
      h.ordered.le
    have hφc : ∀ᶠ t in 𝓝 finish, φ (curve t) = 0 := by
      have hcont : ContinuousAt (fun t => ι (e, curve t)) finish :=
        (hι_an _).continuousAt.comp (continuousAt_const.prodMk hcurve.continuousAt)
      have hval : (fun t => ι (e, curve t)) finish ∈ logBase i j D M := by
        simp only; rw [← heR']; exact hbase'
      filter_upwards [hcont.preimage_mem_nhds ((logBase_open i j D M).mem_nhds hval),
        Ioo_mem_nhds h.ordered (show finish < finish + δ by linarith)] with t htB htI
      have hst : start < t := htI.1
      have hpath := log_mismatch_zero_on_path C i j N hm hc D M hDa hDβ hDF V h.degree hκ hκ'
        curve hst (fun s _ => h.solution s)
        (fun s hs => hIoo ⟨by linarith [hs.1], by linarith [hs.2, htI.2]⟩)
        (by
          have := htB
          simp only [hι] at this
          rwa [show leftEndpoint e = curve start by rw [he, leftEndpoint_endpointPair]] at this)
      simp only [hφdef, hMf, hι]
      rw [show leftEndpoint e = curve start by rw [he, leftEndpoint_endpointPair]]
      exact hpath
    have hℓV : ℓ (V.toFun (curve finish)) = 0 := by
      have hd1 : HasDerivAt (fun t => φ (curve t)) (ℓ (V.toFun (curve finish))) finish := by
        have := hφd.comp_hasDerivAt finish (h.solution finish)
        rw [← heR'] at this ⊢
        exact this
      have hd0 : HasDerivAt (fun t => φ (curve t)) 0 finish :=
        (hasDerivAt_const finish (0 : ℝ)).congr_of_eventuallyEq hφc
      exact hd1.unique hd0
    have hperp := functional_perp_ne_zero ℓ hℓne hor (V.toFun (curve finish)) hhor hℓV
    -- partial derivative of the two-point mismatch
    have hin : HasFDerivAt (fun z : Plane => (e, z))
        (ContinuousLinearMap.inr ℝ (Space 4) Plane) eR :=
      (hasFDerivAt_const e eR).prodMk (hasFDerivAt_id eR)
    have hcomp := hMf_an.differentiableAt.hasFDerivAt.comp eR hin
    have hfd : fderiv ℝ φ eR = ℓ := hφd.fderiv
    have hfd' : fderiv ℝ φ eR = (fderiv ℝ Mf (e, eR)).comp
        (ContinuousLinearMap.inr ℝ (Space 4) Plane) := hcomp.fderiv
    rw [hGclock]
    have := congrArg (fun L : Plane →L[ℝ] ℝ => L (perpDirection hor)) (hfd.symm.trans hfd')
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at this
    rw [← this]
    exact hperp
  obtain ⟨room, hroom_open, he_room, hroom_G, factor, hfac_an, hfac_ne, hfac_id⟩ :=
    tied_of_flow_vanishing G Mf hMf_an hactual hzero hreg
  have hBopen : IsOpen {x : Space 4 | Fin.append π x ∈ logBase i j D M} := by
    have hc : Continuous (fun x : Space 4 => Fin.append π x) :=
      continuous_iff_continuousAt.mpr fun x =>
        (append_analytic analyticAt_const analyticAt_id).continuousAt
    exact (logBase_open i j D M).preimage hc
  refine ⟨{ flow := G, duration := hGdur, follows := hGfol, tied := ?_ }⟩
  exact {
    room := room ∩ {x | Fin.append π x ∈ logBase i j D M}
    room_open := hroom_open.inter hBopen
    contains := ⟨he_room, hbase⟩
    flow_room := fun x hx => hroom_G hx.1
    argument_room := fun x hx => hx.2
    factor := factor
    factor_analytic := hfac_an.mono inter_subset_left
    factor_nonzero := fun x hx => hfac_ne x hx.1
    identity := by
      intro x hx
      have h1 := hfac_id x hx.1
      simp only [hMf, hι, endpointPair_left_right] at h1
      exact h1 }

#print axioms log_terminal_subarc

end Hilbert16.TerminalAnnuli
