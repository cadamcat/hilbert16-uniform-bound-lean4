import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RowScales
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Uniqueness of the inserted ordinary germ

The flag chart is open at each selected reference point.
Varying only its ordinary inputs gives coincidence on an open
subset of a ball of analyticity. This identifies the germs at
the limiting point, even when the sequence of ordinary inputs
does not determine an analytic germ by itself.
Source: `02-flags.tex:25–49`, `04-calculus.tex:1107–1137`,
`05-elimination.tex:1038–1051`. -/

set_option autoImplicit false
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

theorem primitiveRows.of_added (rows : Rows R.extension (fun _ _ => True))
    (added : Refinement.Added R.extension K) :
    R.primitiveRows K (Nat.sub_le _ _) := by
  intro i fresh dep
  obtain ⟨f,an,values,_⟩ := rows i fresh dep
  obtain ⟨g,hg,D,op,base,eq,real,formal⟩ := added i fresh dep
  refine ⟨f,an,values,g,hg,?_,real,formal⟩
  have analytic : AnalyticAt ℝ (f ∘ additions R.extension) R.extension.flag.ordinaryLimit :=
    (show AnalyticAt ℝ f (additions R.extension R.extension.flag.ordinaryLimit) by
      rw [R.additions_zero]; exact an).comp ((additions R.extension).analyticAt _)
  apply germ_of_flag R.extension.flag hg analytic
  filter_upwards [values, op.mem_nhds base] with u hu hd z inside
  have proj : packetOrdinaryInput (n := R.extension.ordinaryCount)
      (k := R.extension.scaleCount) (Fin.append u z) = u :=
    funext fun l => Fin.append_left u z l
  have e := eq _ inside (proj.symm ▸ hd)
  rw [proj] at e
  exact e.symm.trans (hu z inside)

#print axioms germ_of_flag
#print axioms primitiveRows.of_added

end Hilbert16.CleanRoom.FloorPlan
