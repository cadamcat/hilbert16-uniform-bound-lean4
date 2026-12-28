import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Subdivision.Templates.PhysicalClock
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointFlow.EndpointFlowGerm
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.EndpointIntegrals.FlowConstancy
import Hilbert16.TerminalAnnuli.EndpointTie
import Hilbert16.TerminalAnnuli.LogArgsAnalytic
import Hilbert16.TerminalAnnuli.LogSubarc
import Hilbert16.TerminalAnnuli.SubarcClock
import Hilbert16.TerminalAnnuli.TransverseRegular
/-!
# Terminal subarcs from vanishing along paths and right-endpoint regularity

For any terminal letter whose mismatch vanishes at the ends of every actual
path inside the piece with admitted ends, an actual subarc with admitted ends
is represented by the letter as soon as the mismatch, as a function of the
proposed right endpoint, has nonzero derivative there. Vanishing along the
reference curve beyond the finish makes this derivative kill the field, so it
is nonzero on the transverse direction of the endpoint flow germ.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem terminal_subarc_of_vanishing (P : ScalarIdentityPiece A) (L : TerminalLetter)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hbase : Fin.append (L.parameter V) (endpointPair (curve start) (curve finish)) ∈
      L.presentation.arguments.base)
    (hpath : ∀ (γ : ℝ → Plane) (α β : ℝ), α < β →
      (∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s) →
      (∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region) →
      Fin.append (L.parameter V) (endpointPair (γ α) (γ β)) ∈ L.presentation.arguments.base →
      L.presentation.physicalMismatch (Fin.append (L.parameter V) (endpointPair (γ α) (γ β))) = 0)
    (hreg : fderiv ℝ (fun z => L.presentation.physicalMismatch
      (Fin.append (L.parameter V) (endpointPair (curve start) z))) (curve finish) ≠ 0) :
    Nonempty (TerminalSubarc L V curve start finish) := by
  set p := A.parameter V with hp
  set π := L.parameter V with hπ
  set e := endpointPair (curve start) (curve finish) with he
  set B := L.presentation.arguments.base with hB
  have hBopen : IsOpen B := L.presentation.arguments.base_open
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
  set ι : Space 4 × Plane → Space (L.parameterCount + 4) :=
    fun w => Fin.append π (endpointPair (leftEndpoint w.1) w.2) with hι
  set Mf : Space 4 × Plane → ℝ := fun w => L.presentation.physicalMismatch (ι w) with hMf
  have hι_an : ∀ w, AnalyticAt ℝ ι w := fun w => by
    show AnalyticAt ℝ (fun w : Space 4 × Plane =>
      Fin.append π (endpointPair (leftEndpoint w.1) w.2)) w
    exact append_analytic' (f := fun _ => π)
      (g := fun w : Space 4 × Plane => endpointPair (leftEndpoint w.1) w.2)
      analyticAt_const (endpointPair_analytic w)
  have hι_e : ι (e, rightEndpoint e) = Fin.append π e := by
    simp only [hι, endpointPair_left_right]
  have hbase' : ι (e, rightEndpoint e) ∈ B := by rw [hι_e]; exact hbase
  have hMf_an : AnalyticAt ℝ Mf (e, rightEndpoint e) :=
    (L.presentation.mismatch_analytic _ hbase').comp (hι_an _)
  -- vanishing along every nearby flow
  have hzero : ∀ᶠ x in 𝓝 e, Mf (x, hitPoint G x) = 0 := by
    have hcont : ContinuousAt (fun x => ι (x, hitPoint G x)) e :=
      (hι_an _).continuousAt.comp
        (continuousAt_id.prodMk (hitPoint_analyticOn G e G.contains).continuousAt)
    have hval : (fun x => ι (x, hitPoint G x)) e ∈ B := by
      simp only; rw [hactual]; exact hbase'
    filter_upwards [G.room_open.mem_nhds G.contains,
      hcont.preimage_mem_nhds (hBopen.mem_nhds hval)] with x hxG hxB
    have hT : 0 < G.time x := G.time_positive x hxG
    have hinit : G.flow x 0 = leftEndpoint x := G.initial x hxG
    have hpz := hpath (G.flow x) 0 (G.time x) hT (fun s hs => G.solution x hxG s hs)
      (fun s hs => hGstay x hxG s hs) (by rw [hinit]; exact hxB)
    rw [hinit] at hpz
    exact hpz
  -- transverse regularity
  have hreg' : fderiv ℝ Mf (e, rightEndpoint e) (0, perpDirection G.horizontalClock) ≠ 0 := by
    set eR := rightEndpoint e with heR
    have heR' : eR = curve finish := by rw [heR, he, rightEndpoint_endpointPair]
    have heL' : leftEndpoint e = curve start := by rw [he, leftEndpoint_endpointPair]
    set φ : Plane → ℝ := fun z => Mf (e, z) with hφdef
    have hφeq : φ = fun z => L.presentation.physicalMismatch
        (Fin.append π (endpointPair (curve start) z)) := by
      funext z; simp only [hφdef, hMf, hι, heL']
    have hφd : HasFDerivAt φ (fderiv ℝ φ eR) eR := by
      have hin : HasFDerivAt (fun z : Plane => (e, z))
          (ContinuousLinearMap.inr ℝ (Space 4) Plane) eR :=
        (hasFDerivAt_const e eR).prodMk (hasFDerivAt_id eR)
      exact (hMf_an.differentiableAt.hasFDerivAt.comp eR hin).differentiableAt.hasFDerivAt
    have hℓne : fderiv ℝ φ eR ≠ 0 := by
      rw [hφeq, heR']; exact hreg
    -- the mismatch vanishes along the reference curve near the finish
    have hcurve : Continuous curve :=
      continuous_iff_continuousAt.mpr fun t => (h.solution t).continuousAt
    obtain ⟨δ, hδ, hIoo⟩ := exists_Ioo_superset_of_Icc (hUopen.preimage hcurve) href
      h.ordered.le
    have hφc : ∀ᶠ t in 𝓝 finish, φ (curve t) = 0 := by
      have hcont : ContinuousAt (fun t => ι (e, curve t)) finish :=
        (hι_an _).continuousAt.comp (continuousAt_const.prodMk hcurve.continuousAt)
      have hval : (fun t => ι (e, curve t)) finish ∈ B := by
        simp only; rw [← heR']; exact hbase'
      filter_upwards [hcont.preimage_mem_nhds (hBopen.mem_nhds hval),
        Ioo_mem_nhds h.ordered (show finish < finish + δ by linarith)] with t htB htI
      have hst : start < t := htI.1
      have hpz := hpath curve start t hst (fun s _ => h.solution s)
        (fun s hs => hIoo ⟨by linarith [hs.1], by linarith [hs.2, htI.2]⟩)
        (by
          have := htB
          simp only [hι] at this
          rwa [heL'] at this)
      rw [hφeq]
      exact hpz
    have hℓV : fderiv ℝ φ eR (V.toFun (curve finish)) = 0 := by
      have hd1 : HasDerivAt (fun t => φ (curve t)) (fderiv ℝ φ eR (V.toFun (curve finish)))
          finish := by
        have hφd' : HasFDerivAt φ (fderiv ℝ φ eR) (curve finish) := by rw [← heR']; exact hφd
        exact hφd'.comp_hasDerivAt finish (h.solution finish)
      have hd0 : HasDerivAt (fun t => φ (curve t)) 0 finish :=
        (hasDerivAt_const finish (0 : ℝ)).congr_of_eventuallyEq hφc
      exact hd1.unique hd0
    have hperp := functional_perp_ne_zero (fderiv ℝ φ eR) hℓne hor (V.toFun (curve finish)) hhor
      hℓV
    have hin : HasFDerivAt (fun z : Plane => (e, z))
        (ContinuousLinearMap.inr ℝ (Space 4) Plane) eR :=
      (hasFDerivAt_const e eR).prodMk (hasFDerivAt_id eR)
    have hcomp := hMf_an.differentiableAt.hasFDerivAt.comp eR hin
    have hfd' : fderiv ℝ φ eR = (fderiv ℝ Mf (e, eR)).comp
        (ContinuousLinearMap.inr ℝ (Space 4) Plane) := hcomp.fderiv
    rw [hGclock]
    have := congrArg (fun L : Plane →L[ℝ] ℝ => L (perpDirection hor)) hfd'
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at this
    rw [← this]
    exact hperp
  obtain ⟨room, hroom_open, he_room, hroom_G, factor, hfac_an, hfac_ne, hfac_id⟩ :=
    tied_of_flow_vanishing G Mf hMf_an hactual hzero hreg'
  have hBopen' : IsOpen {x : Space 4 | Fin.append π x ∈ B} := by
    have hc : Continuous (fun x : Space 4 => Fin.append π x) :=
      continuous_iff_continuousAt.mpr fun x =>
        (append_analytic analyticAt_const analyticAt_id).continuousAt
    exact hBopen.preimage hc
  refine ⟨{ flow := G, duration := hGdur, follows := hGfol, tied := ?_ }⟩
  exact {
    room := room ∩ {x | Fin.append π x ∈ B}
    room_open := hroom_open.inter hBopen'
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

#print axioms terminal_subarc_of_vanishing

end Hilbert16.TerminalAnnuli
