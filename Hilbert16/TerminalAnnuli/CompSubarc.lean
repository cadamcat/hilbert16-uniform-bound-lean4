import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.CompArgs
import Hilbert16.TerminalAnnuli.CompLetter
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.LogArgs
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogPathZero
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.LogSubarc
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.Passages
import Hilbert16.TerminalAnnuli.TransverseRegular
/-!
# Actual subarcs represented by trimmed logarithmic letters

The backward passage has nonzero derivative in its initial state, since the
forward passage inverts it. The trimmed mismatch, as a function of the
proposed right endpoint, is the backward passage of the right chart values
minus a function of the right clock; on a chart direction that keeps the
clock fixed its derivative is therefore nonzero.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable {nL nR r k : ℕ}

/-- The backward passage has nonzero derivative in its initial state. -/
theorem bwd_state_deriv (D : LogSpecData nL nR r k) (M1 : MixedRoom D.spec)
    (M2 : MixedRoom D.reverse.spec) (Δ : ℝ) (hΔ : 0 < Δ) (ord : Space k) (A₀ : ℝ)
    (hκ : (D.κ : ℝ) * |A₀| = A₀) (hκ' : (D.κ : ℝ) * A₀ = |A₀|) (χ : Space r)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (θ v : ℝ)
    (h2 : argsFrom D.reverse ord (-A₀) χ (-θ) v (-θ + Δ) ∈ M2.domain)
    (h1 : argsFrom D ord A₀ χ (θ - Δ) (bwdPass D M2 Δ ord A₀ χ θ v) θ ∈ M1.domain) :
    AnalyticAt ℝ (fun w => bwdPass D M2 Δ ord A₀ χ θ w) v ∧
      deriv (fun w => bwdPass D M2 Δ ord A₀ χ θ w) v ≠ 0 := by
  have hargsB : ∀ w, AnalyticAt ℝ (fun w : ℝ => argsFrom D.reverse ord (-A₀) χ (-θ) w (-θ + Δ)) w :=
    fun w => argsFrom_analytic D.reverse analyticAt_const analyticAt_const analyticAt_const
      analyticAt_const analyticAt_id analyticAt_const
  have hargsF : ∀ w, AnalyticAt ℝ (fun w : ℝ => argsFrom D ord A₀ χ (θ - Δ) w θ) w :=
    fun w => argsFrom_analytic D analyticAt_const analyticAt_const analyticAt_const
      analyticAt_const analyticAt_id analyticAt_const
  have hB : AnalyticAt ℝ (fun w => bwdPass D M2 Δ ord A₀ χ θ w) v :=
    (analyticAt_id.add analyticAt_const).add (AnalyticAt.comp (g := fun x => M2.solution x 1)
      (f := fun w : ℝ => argsFrom D.reverse ord (-A₀) χ (-θ) w (-θ + Δ))
      (M2.transfer_analytic _ h2) (hargsB v))
  refine ⟨hB, ?_⟩
  have hF : AnalyticAt ℝ (fun w => fwdPass D M1 Δ ord A₀ χ (θ - Δ) w)
      (bwdPass D M2 Δ ord A₀ χ θ v) := by
    have h1' : argsFrom D ord A₀ χ (θ - Δ) (bwdPass D M2 Δ ord A₀ χ θ v) (θ - Δ + Δ) ∈
        M1.domain := by rw [show θ - Δ + Δ = θ by ring]; exact h1
    have ha : AnalyticAt ℝ (fun w : ℝ => argsFrom D ord A₀ χ (θ - Δ) w (θ - Δ + Δ))
        (bwdPass D M2 Δ ord A₀ χ θ v) :=
      argsFrom_analytic D analyticAt_const analyticAt_const analyticAt_const analyticAt_const
        analyticAt_id analyticAt_const
    exact (analyticAt_id.add analyticAt_const).add (AnalyticAt.comp
      (g := fun x => M1.solution x 1)
      (f := fun w : ℝ => argsFrom D ord A₀ χ (θ - Δ) w (θ - Δ + Δ))
      (M1.transfer_analytic _ h1') ha)
  -- the composite is the identity near v
  have hcontB : ContinuousAt (fun w => bwdPass D M2 Δ ord A₀ χ θ w) v := hB.continuousAt
  have hev : ∀ᶠ w in 𝓝 v, fwdPass D M1 Δ ord A₀ χ (θ - Δ) (bwdPass D M2 Δ ord A₀ χ θ w) = w := by
    have hU2 := (undampedMixedDomain_open D.reverse.spec M2.amp M2.inRad M2.pSlack
      M2.maxSlope).mem_nhds h2
    have hU1 := (undampedMixedDomain_open D.spec M1.amp M1.inRad M1.pSlack
      M1.maxSlope).mem_nhds h1
    have hc1 : ContinuousAt (fun w => argsFrom D ord A₀ χ (θ - Δ)
        (bwdPass D M2 Δ ord A₀ χ θ w) θ) v :=
      (hargsF _).continuousAt.comp hcontB
    filter_upwards [(hargsB v).continuousAt.preimage_mem_nhds hU2,
      hc1.preimage_mem_nhds hU1] with w hw2 hw1
    exact fwd_bwd D M1 M2 Δ hΔ ord A₀ hκ hκ' χ hnorm θ w hw2 hw1
  have hid : HasDerivAt (fun w => fwdPass D M1 Δ ord A₀ χ (θ - Δ)
      (bwdPass D M2 Δ ord A₀ χ θ w)) 1 v :=
    (hasDerivAt_id v).congr_of_eventuallyEq hev
  have hchain := hF.differentiableAt.hasDerivAt.comp v hB.differentiableAt.hasDerivAt
  have := hchain.unique hid
  intro h0
  rw [h0, mul_zero] at this
  exact zero_ne_one this

#print axioms bwd_state_deriv

/-- An actual subarc with admitted trimmed ends is represented by the trimmed
letter. -/
theorem comp_terminal_subarc (C : LogChartAtlas P) (i j : Fin C.count) {ε : ℝ}
    (N : AnnulusForm P ε) (hm : N.statePower = 1) (hc : N.clockPower = 0)
    (D : LogSpecData nL nR N.profiles.count N.factor.ordinaryCount) (M1 : MixedRoom D.spec)
    (M2 : MixedRoom D.reverse.spec) (Δ : ℝ) (hΔ : 0 < Δ) (M : MixedRoom D.spec)
    (hDa : D.a = fun j => C.sign * N.profiles.clockPower j)
    (hDβ : D.β = N.profiles.statePower) (hDF : D.factor = N.factor.field)
    (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (sys : TerminalLetterSystem (compPresentation C i j D M1 M2 Δ M))
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hκ : (D.κ : ℝ) * |signedAmp C N (A.parameter V)| = signedAmp C N (A.parameter V))
    (hκ' : (D.κ : ℝ) * signedAmp C N (A.parameter V) = |signedAmp C N (A.parameter V)|)
    (hbase : Fin.append (logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V)
      (endpointPair (curve start) (curve finish)) ∈ compBase C i j D M1 M2 Δ M) :
    Nonempty (TerminalSubarc (compLetter C i j D M1 M2 Δ M lib sys N.factor.ordinary
      (signedAmp C N) (annulusChi N)) V curve start finish) := by
  apply terminal_subarc_of_vanishing P _ V curve start finish h hbase
  · intro γ α β hαβ hγ hreg hb
    exact comp_mismatch_zero_on_path C i j N hm hc D M1 M2 Δ hΔ M hDa hDβ hDF V h.degree hκ hκ'
      γ hαβ hγ hreg hb
  -- right-endpoint regularity
  set p := A.parameter V with hp
  set π := logLetterParam C N.factor.ordinary (signedAmp C N) (annulusChi N) V with hπ
  set ord := N.factor.ordinary p with hord
  set A₀ := signedAmp C N p with hA₀
  set χ := annulusChi N p with hχ
  set eL := curve start with heL
  set z₀ := curve finish with hz₀
  set θL0 := C.clock i (Fin.append (C.param V) (planeCoordinates eL)) with hθL0
  set vL0 := C.state i (Fin.append (C.param V) (planeCoordinates eL)) with hvL0
  set v1 := fwdPass D M1 Δ ord A₀ χ θL0 vL0 with hv1
  set Bf : ℝ × ℝ → ℝ := fun q => bwdPass D M2 Δ ord A₀ χ q.1 q.2 with hBf
  set Ψ : ℝ → ℝ := fun ϑ => v1 + A₀ * ((ϑ - Δ) - (θL0 + Δ)) +
    M.kernel.transfer (argsFrom D ord A₀ χ (θL0 + Δ) v1 (ϑ - Δ)) with hΨ
  have hφeq : (fun z => compMismatch C i j D M1 M2 Δ M (Fin.append π (endpointPair eL z))) =
      fun z => Bf (rClock C j V z, rState C j V z) - Ψ (rClock C j V z) := by
    funext z
    set yz := Fin.append π (endpointPair eL z) with hyz
    have hordz : lord yz = ord := by rw [hyz, hπ, lord_letter]
    have hA0z : lA0 yz = A₀ := by rw [hyz, hπ, lA0_letter]
    have hchiz : lchi yz = χ := by rw [hyz, hπ, lchi_letter]
    have hΘLz : lΘL i yz = θL0 := by
      rw [lΘL, hyz, hπ, leftPt_letter, leftEndpoint_endpointPair]
    have hΥLz : lΥL i yz = vL0 := by
      rw [lΥL, hyz, hπ, leftPt_letter, leftEndpoint_endpointPair]
    have hΘRz : lΘR j yz = rClock C j V z := by
      rw [lΘR, hyz, hπ, rightPt_letter, rightEndpoint_endpointPair]; rfl
    have hΥRz : lΥR j yz = rState C j V z := by
      rw [lΥR, hyz, hπ, rightPt_letter, rightEndpoint_endpointPair]; rfl
    simp only [compMismatch, compOutput, cv1, cv2, compArgs, hordz, hA0z, hchiz, hΘLz, hΥLz,
      hΘRz, hΥRz, hBf, hΨ, hv1]
    ring
  show fderiv ℝ (fun z => compMismatch C i j D M1 M2 Δ M (Fin.append π (endpointPair eL z))) z₀ ≠ 0
  rw [hφeq]
  -- data at the reference ends
  set y₀ := Fin.append π (endpointPair eL z₀) with hy₀
  have hord0 : lord y₀ = ord := by rw [hy₀, hπ, lord_letter]
  have hA00 : lA0 y₀ = A₀ := by rw [hy₀, hπ, lA0_letter]
  have hchi0 : lchi y₀ = χ := by rw [hy₀, hπ, lchi_letter]
  have hlpt0 : leftPt y₀ = Fin.append (C.param V) (planeCoordinates eL) := by
    rw [hy₀, hπ, leftPt_letter, leftEndpoint_endpointPair]
  have hrpt0 : rightPt y₀ = Fin.append (C.param V) (planeCoordinates z₀) := by
    rw [hy₀, hπ, rightPt_letter, rightEndpoint_endpointPair]
  obtain ⟨⟨⟨_, hrj⟩, _, hb2⟩, hdom, hchk⟩ := hbase
  set U : Set Plane := {z | Fin.append p (planeCoordinates z) ∈ P.region} with hU
  have hUopen : IsOpen U := P.region_fiber_open p
  have hz₀U : z₀ ∈ U := h.admissible finish (right_mem_Icc.mpr h.ordered.le)
  have hrdom : Fin.append (C.param V) (planeCoordinates z₀) ∈ C.domain j := by
    have h1 := hrj
    rwa [rightPt_letter, rightEndpoint_endpointPair] at h1
  -- the right chart derivatives
  set g : Plane → Plane := fun z => P.coordinate (Fin.append p (planeCoordinates z)) with hg
  have hgan : AnalyticAt ℝ g z₀ := P.coordinate_analytic p z₀ hz₀U
  have hgd := hgan.differentiableAt.hasFDerivAt
  have hτpos : 0 < (g z₀).1 := P.positive_clock _ hz₀U
  have hupos : 0 < (g z₀).2 := N.positive_state _ hz₀U
  obtain ⟨hlogτ, hlogu⟩ := log_chart_hasFDerivAt hgd hτpos hupos
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧
      Fin.append (C.param V) (planeCoordinates z) ∈ C.domain j := by
    have hpc : Continuous (fun z : Plane => Fin.append (C.param V) (planeCoordinates z)) := by
      refine continuous_iff_continuousAt.mpr fun z => ?_
      refine (append_analytic' (f := fun _ : Plane => C.param V) analyticAt_const ?_).continuousAt
      refine AnalyticAt.pi fun idx => ?_
      fin_cases idx
      · exact analyticAt_fst
      · exact analyticAt_snd
    exact Filter.Eventually.and (show ∀ᶠ z in 𝓝 z₀, z ∈ U from hUopen.mem_nhds hz₀U)
      (show ∀ᶠ z in 𝓝 z₀, Fin.append (C.param V) (planeCoordinates z) ∈ C.domain j from
        hpc.continuousAt.preimage_mem_nhds ((C.domain_open j).mem_nhds hrdom))
  set dΘ := (C.sign : ℝ) • (((g z₀).1)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g z₀))
    with hdΘ
  set dΥ := ((g z₀).2)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (fderiv ℝ g z₀) with hdΥ
  have hΘ : HasFDerivAt (rClock C j V) dΘ z₀ := by
    apply (hlogτ.const_mul (C.sign : ℝ)).congr_of_eventuallyEq
    filter_upwards [hnear] with z hz
    exact (C.identity V h.degree j z hz.1 hz.2).1
  have hΥ : HasFDerivAt (rState C j V) dΥ z₀ := by
    apply hlogu.congr_of_eventuallyEq
    filter_upwards [hnear] with z hz
    exact (C.identity V h.degree j z hz.1 hz.2).2
  -- the backward passage at the right end
  set q₀ : ℝ × ℝ := (rClock C j V z₀, rState C j V z₀) with hq₀
  have h2 : argsFrom D.reverse ord (-A₀) χ (-q₀.1) q₀.2 (-q₀.1 + Δ) ∈ M2.domain := by
    have := hb2
    simp only [mem_preimage, bwdArgsAt, lΘR, lΥR] at this
    rw [hord0, hA00, hchi0, hrpt0] at this
    exact this
  have h1 : argsFrom D ord A₀ χ (q₀.1 - Δ) (bwdPass D M2 Δ ord A₀ χ q₀.1 q₀.2) q₀.1 ∈
      M1.domain := by
    have := hchk
    simp only [mem_preimage, checkArgsAt, cv2, lΘR, lΥR] at this
    rw [hord0, hA00, hchi0, hrpt0] at this
    exact this
  have hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space _))
      (fun _ : Fin 1 => (0 : ℝ))) = 1 := by
    rw [hDF]; exact N.normalized p
  obtain ⟨_, hbv⟩ := bwd_state_deriv D M1 M2 Δ hΔ ord A₀ hκ hκ' χ hnorm q₀.1 q₀.2 h2 h1
  have hBf_an : AnalyticAt ℝ Bf q₀ := by
    have ha : AnalyticAt ℝ (fun q : ℝ × ℝ => argsFrom D.reverse ord (-A₀) χ (-q.1) q.2
        (-q.1 + Δ)) q₀ :=
      argsFrom_analytic D.reverse analyticAt_const analyticAt_const analyticAt_const
        analyticAt_fst.neg analyticAt_snd (analyticAt_fst.neg.add analyticAt_const)
    exact (analyticAt_snd.add analyticAt_const).add (AnalyticAt.comp
      (g := fun x => M2.solution x 1)
      (f := fun q : ℝ × ℝ => argsFrom D.reverse ord (-A₀) χ (-q.1) q.2 (-q.1 + Δ))
      (M2.transfer_analytic _ h2) ha)
  have hBfd := hBf_an.differentiableAt.hasFDerivAt
  -- the partial derivative in the state
  have hpartial : fderiv ℝ Bf q₀ ((0 : ℝ), (1 : ℝ)) =
      deriv (fun w => bwdPass D M2 Δ ord A₀ χ q₀.1 w) q₀.2 := by
    have hline : HasDerivAt (fun w : ℝ => ((q₀.1, w) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) q₀.2 :=
      (hasDerivAt_const q₀.2 q₀.1).prodMk (hasDerivAt_id q₀.2)
    have hc := hBfd.comp_hasDerivAt q₀.2 hline
    exact (hc.deriv).symm
  -- the flow side is differentiable at the right clock
  have hΨd : DifferentiableAt ℝ Ψ (rClock C j V z₀) := by
    have hdom' : argsFrom D ord A₀ χ (θL0 + Δ) v1 (rClock C j V z₀ - Δ) ∈ M.domain := by
      have := hdom
      simp only [mem_preimage, compArgs, cv1, lΘL, lΥL, lΘR] at this
      rw [hord0, hA00, hchi0, hrpt0, hlpt0] at this
      exact this
    have ha : AnalyticAt ℝ (fun ϑ : ℝ => argsFrom D ord A₀ χ (θL0 + Δ) v1 (ϑ - Δ))
        (rClock C j V z₀) :=
      argsFrom_analytic D analyticAt_const analyticAt_const analyticAt_const analyticAt_const
        analyticAt_const (analyticAt_id.sub analyticAt_const)
    exact ((analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).sub
      analyticAt_const))).add (AnalyticAt.comp (g := fun x => M.solution x 1)
      (f := fun ϑ : ℝ => argsFrom D ord A₀ χ (θL0 + Δ) v1 (ϑ - Δ))
      (M.transfer_analytic _ hdom') ha)).differentiableAt
  have hφd : HasFDerivAt (fun z => Bf (rClock C j V z, rState C j V z) - Ψ (rClock C j V z))
      ((fderiv ℝ Bf q₀).comp (dΘ.prod dΥ) - deriv Ψ (rClock C j V z₀) • dΘ) z₀ := by
    have h1 : HasFDerivAt (fun z => Bf (rClock C j V z, rState C j V z))
        ((fderiv ℝ Bf q₀).comp (dΘ.prod dΥ)) z₀ :=
      HasFDerivAt.comp (g := Bf) (f := fun z => (rClock C j V z, rState C j V z)) z₀ hBfd
        (hΘ.prodMk hΥ)
    exact h1.sub (hΨd.hasDerivAt.comp_hasFDerivAt z₀ hΘ)
  rw [hφd.fderiv]
  -- evaluate on a chart direction fixing the clock
  obtain ⟨w, hw0⟩ := (P.chart_regular p z₀ hz₀U).2 ((0 : ℝ), (1 : ℝ))
  have hw : (fderiv ℝ g z₀) w = ((0 : ℝ), (1 : ℝ)) := hw0
  intro h0
  have hval := congrArg (fun L : Plane →L[ℝ] ℝ => L w) h0
  have hΘw : dΘ w = 0 := by
    simp [hdΘ, hw]
  have hΥw : dΥ w = ((g z₀).2)⁻¹ := by
    simp [hdΥ, hw]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply, hΘw, hΥw, smul_zero,
    sub_zero, ContinuousLinearMap.zero_apply] at hval
  have hsmul : ((0 : ℝ), ((g z₀).2)⁻¹) = ((g z₀).2)⁻¹ • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsmul, map_smul, hpartial, smul_eq_mul] at hval
  exact mul_ne_zero (inv_ne_zero hupos.ne') hbv hval

#print axioms comp_terminal_subarc

end Hilbert16.TerminalAnnuli
