import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.EndpointArgumentDomains
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ProjectedEndpointRegularity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.RegularGraphExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
/-! # Constructing source-admitted last arguments on the middle state graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

/-- Restrict only the independent ambient around the actual graph.
Finite, fast and residual arguments retain the middle input coordinate;
the full old branch derivative supplies all their independent jets.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem additiveA_last_endpoint_arguments {a d calls : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A) (right : Bool) (piece : AdditiveAEndpointPiece S)
    (G : RegularGraph a d) (P : Fin calls → PrimitiveCall (a + d))
    (H : Fin a → Fin d → TerminalExpression P)
    (hHreg : ∀ z ∈ G.ambient, ∀ i j, (H i j).RegularAt z)
    (hH : ∀ x ∈ G.base, ∀ i j, (H i j).eval (Fin.append x (G.branch x)) = fderiv ℝ G.branch x (Pi.single i 1) j)
    (ι : Fin (a + (3 + 2)) ↪ Fin (a + d))
    (hamb : ∀ z ∈ G.ambient, (fun j => z (ι j)) ∈ (additiveAExtendedEndpointGraph C A hA).ambient)
    (hproj : ∀ x, (fun j => (Fin.append x (G.branch x)) (ι j)) =
      Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x))
    (hcut : G.base ⊆ additiveAMiddleCutDomain C A)
    (v : TerminalExpression P) (hv : ∀ z ∈ G.ambient, v.RegularAt z)
    (value : Space a → ℝ) (hvalue : ∀ x ∈ G.base, v.eval (Fin.append x (G.branch x)) = value x)
    (hdom : ∀ x ∈ G.base, (x, value x) ∈ piece.domain C A right) :
    LastEndpointArgumentData C A right piece G P H ι v value := by
  let f := additiveAProjectedEndpointFinite C P ι A right v
  let g := additiveAProjectedEndpointFast C P ι A right v
  have hfinite (x : Space a) (hx : x ∈ G.base) : (fun j => (f j).eval (Fin.append x (G.branch x))) =
      additiveAEndpointFiniteStateArguments C A right (x, value x) := by
    rw [additiveAProjectedEndpointFinite_eval C P ι A hA right (hcut hx) (hproj x), hvalue x hx]
  have hfast (x : Space a) (hx : x ∈ G.base) : (fun j => (g j).eval (Fin.append x (G.branch x))) =
      additiveAEndpointFastStateArguments C A right (x, value x) := by
    rw [additiveAProjectedEndpointFast_eval C P ι A hA right (hcut hx) (hproj x), hvalue x hx]
  have hclock (x : Space a) (hx : x ∈ G.base) :
      (additiveAProjectedEndpointClock C P ι A right).eval (Fin.append x (G.branch x)) ≠ 0 := by
    rw [additiveAProjectedEndpointClock_eval C P ι A hA right (hcut hx) (hproj x)]
    exact (additiveAEndpointActionLength_positive C A hA right (hcut hx)).ne'
  have hf (x : Space a) (hx : x ∈ G.base) : ∀ j, (f j).RegularAt (Fin.append x (G.branch x)) :=
    additiveAProjectedEndpointFinite_regular C P ι A hA right v (hamb _ (G.tied x hx).1) (hv _ (G.tied x hx).1)
  have hg (x : Space a) (hx : x ∈ G.base) : ∀ j, (g j).RegularAt (Fin.append x (G.branch x)) :=
    additiveAProjectedEndpointFast_regular C P ι A hA right v (hamb _ (G.tied x hx).1) (hv _ (G.tied x hx).1) (hclock x hx)
  let W := match piece with
    | .finite op => terminalArgumentDomain f (Metric.ball op.center op.radius)
    | .large _ _ _ Q D₀ op => terminalArgumentDomain (additiveAProjectedEndpointResidual C P ι A right D₀ op v) Q.room.kernel.domain
  have hW : IsOpen W := by
    cases piece with
    | finite op => exact terminalArgumentDomain_open f Metric.isOpen_ball
    | large center b B Q D₀ op => exact terminalArgumentDomain_open _ Q.room.kernel.domain_open
  have hw (x : Space a) (hx : x ∈ G.base) : Fin.append x (G.branch x) ∈ W := by
    cases piece with
    | finite op =>
        refine ⟨mem_iInter.mpr (hf x hx), ?_⟩
        change (fun j => (f j).eval _) ∈ Metric.ball op.center op.radius
        rw [hfinite x hx]
        exact (hdom x hx).2
    | large center b B Q D₀ op =>
        refine ⟨mem_iInter.mpr ?_, ?_⟩
        · apply additiveAProjectedEndpointResidual_regular C P ι A hA right D₀ op v
            (hamb _ (G.tied x hx).1) (hv _ (G.tied x hx).1) (hclock x hx)
          rw [hfast x hx]
          exact (hdom x hx).1.1.2
        · change (fun j => (additiveAProjectedEndpointResidual C P ι A right D₀ op v j).eval _) ∈ Q.room.kernel.domain
          rw [additiveAProjectedEndpointResidual_eval C P ι A hA right (hcut hx) (hproj x), hvalue x hx]
          exact (hdom x hx).2
  let V := (⋂ j, {z | (f j).RegularAt z}) ∩ (⋂ j, {z | (g j).RegularAt z}) ∩ W
  have hV : IsOpen V := ((isOpen_iInter_of_finite fun j => terminalExpression_regular_open (f j)).inter
    (isOpen_iInter_of_finite fun j => terminalExpression_regular_open (g j))).inter hW
  let L := terminalRegularGraphWithin G V hV (fun x hx => ⟨⟨mem_iInter.mpr (hf x hx), mem_iInter.mpr (hg x hx)⟩, hw x hx⟩)
  have hfL (z : Space (a + d)) (hz : z ∈ L.ambient) : ∀ j, (f j).RegularAt z := mem_iInter.mp hz.2.1.1
  have hgL (z : Space (a + d)) (hz : z ∈ L.ambient) : ∀ j, (g j).RegularAt z := mem_iInter.mp hz.2.1.2
  have hjet {k : ℕ} (args : Fin k → TerminalExpression P) (target : Space a → Space k)
      (hreg : ∀ z ∈ L.ambient, ∀ j, (args j).RegularAt z)
      (hid : ∀ x ∈ G.base, (fun j => (args j).eval (Fin.append x (G.branch x))) = target x)
      (word : List (Fin a)) (j : Fin k) (x : Space a) (hx : x ∈ G.base) :
      (terminalBranchJet H word (args j)).eval (Fin.append x (L.branch x)) = independentJet word (fun y => target y j) x := by
    have hj := terminalBranchJet_eval G.branch H word (args j) G.base G.base_open G.branch_analytic
      (fun y hy => hHreg _ (G.tied y hy).1) hH (fun y hy => hreg _ (L.tied y hy).1 j) x hx
    refine hj.trans (Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq word _ _ x ?_)
    exact Eventually.mono (G.base_open.mem_nhds hx) fun y hy => congrFun (hid y hy) j
  refine ⟨L, rfl, rfl, rfl, (fun _ hz => hz.1), hfL, hgL, (fun x hx => ⟨hfinite x hx, hfast x hx⟩), ?_, ?_,
    hjet f _ hfL hfinite, hjet g _ hgL hfast, ?_⟩
  · intro z hz word j
    exact terminalBranchJet_regular H word (f j) z (hHreg _ hz.1) (hfL z hz j)
  · intro z hz word j
    exact terminalBranchJet_regular H word (g j) z (hHreg _ hz.1) (hgL z hz j)
  · cases piece with
    | finite op => exact fun z hz => hz.2.2.2
    | large center b B Q D₀ op =>
        let r := additiveAProjectedEndpointResidual C P ι A right D₀ op v
        have hr (z : Space (a + d)) (hz : z ∈ L.ambient) : ∀ j, (r j).RegularAt z := mem_iInter.mp hz.2.2.1
        have hid (x : Space a) (hx : x ∈ G.base) : (fun j => (r j).eval (Fin.append x (G.branch x))) =
            additiveAEndpointResidualStateArguments C A right D₀ op (x, value x) := by
          rw [additiveAProjectedEndpointResidual_eval C P ι A hA right (hcut hx) (hproj x), hvalue x hx]
        exact ⟨hr, (fun z hz => hz.2.2.2), hid,
          (fun z hz word j => terminalBranchJet_regular H word (r j) z (hHreg _ hz.1) (hr z hz j)),
          hjet r _ hr hid⟩

end Hilbert16.RawPackets
