import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.RegionDeriv
import Hilbert16.CleanRoom.RawStack
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.OrdinaryPull
import Hilbert16.CleanRoom.SolveScalarNear
import Hilbert16.EliminationNumerics.MonomialAnchors
/-! # Uniqueness of the inserted ordinary germ

The flag chart is open at each selected reference point.
Varying only its ordinary inputs gives coincidence on an open
subset of a ball of analyticity. This identifies the germs at
the limiting point, even when the sequence of ordinary inputs
does not determine an analytic germ by itself.
Source: `02-flags.tex:25–49`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:1038–1051`. -/

noncomputable section

namespace Hilbert16.CleanRoom.FloorPlan

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T U : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {I : Endpoint source}
  {R : FloorPlan I}
  {K : PacketCore U R.extension.signature R.extension.ordinaryCount R.extension.flag.ordinaryLimit}

theorem germ_of_flag (G : OrdinaryFlag F n) {f g : Space n → ℝ}
    (hf : AnalyticAt ℝ f G.ordinaryLimit) (hg : AnalyticAt ℝ g G.ordinaryLimit)
    (same : ∀ᶠ u in 𝓝 G.ordinaryLimit, ∀ z, Fin.append u z ∈ G.chart → f u = g u) :
    f =ᶠ[𝓝 G.ordinaryLimit] g := by
  obtain ⟨r, hr, good⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and (hg.eventually_analyticAt.and same))
  let D := ball G.ordinaryLimit r
  have left : AnalyticOnNhd ℝ f D := fun _ h => (good h).1
  have right : AnalyticOnNhd ℝ g D := fun _ h => (good h).2.1
  obtain ⟨a, ha⟩ := (G.ordinary_converges.eventually (ball_mem_nhds _ hr)).exists
  let z := G.sequence.scale a
  have cont : Continuous (fun u : Space n => Fin.append u z) := by
    refine continuous_pi fun i => ?_
    induction i using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact continuous_apply j
    | right j => simp only [Fin.append_right]; exact continuous_const
  have germ : f =ᶠ[𝓝 (G.ordinary a)] g := by
    filter_upwards [isOpen_ball.mem_nhds ha,
      (cont.tendsto (G.ordinary a)).eventually
        (G.chart_open.mem_nhds (G.selected_inside a))] with u hu inside
    exact (good hu).2.2 z inside
  have equal := left.eqOn_of_preconnected_of_eventuallyEq right
    (convex_ball _ _).isPreconnected ha germ
  filter_upwards [ball_mem_nhds _ hr] with u hu using equal hu

end Hilbert16.CleanRoom.FloorPlan
