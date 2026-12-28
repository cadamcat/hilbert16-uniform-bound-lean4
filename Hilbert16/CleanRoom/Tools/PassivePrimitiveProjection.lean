import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PrimitiveProjection
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Tools.InsertionCoordinates
import Hilbert16.CleanRoom.Tools.PassiveGermInvariance
import Hilbert16.CleanRoom.Tools.ProjectedRetestChart
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.PrefixSupport
/-! # The primitive diagram on a passive chart

The projected chart and its covered reference sequence give the
retained primitive diagram with the actual passive zero increments.
Source: `04-calculus.tex:1091–1133`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PrimitiveProjection

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open scoped Topology
open Refinement

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {Tag : Type} {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {input : PrimitiveFlagMap model C} {replay : PrimitiveFlagMap model D}
  {word : List (Fin a)} {E : FlagChartExtension D} {V : Set (Space S.freeCount)}

/-- Once the zero has been constructed on the actual refined packet, its
chart, references, and replayed arguments pay every field of the diagram. -/
theorem possible_of_passive_zero (Q : ChartFramePacket replay word E V)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ i, D.scale x (S.oldNode i) = C.scale (project S free x) i)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free)
    (law : UniformDatumLaw Q.core) (ok : (passiveZero D law).isSome) :
    Possible input replay S.oldNode free S.retainedOrdinary (project S free) law := by
  obtain ⟨e,retained,added⟩ := exists_flagInsertion_on m S.scaleCount S.oldNode
  let L : Space (S.ordinaryCount + S.freeCount) →L[ℝ] Space (n + k) :=
    ContinuousLinearMap.pi (Fin.addCases
      (fun i => ContinuousLinearMap.proj (Fin.castAdd S.freeCount (S.retainedOrdinary i)))
      (fun j => ContinuousLinearMap.proj (Fin.natAdd S.ordinaryCount (free j))))
  have L_eq : ⇑L = (project S free : Space (S.ordinaryCount + S.freeCount) → Space (n + k)) := by
    funext x i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [L,ContinuousLinearMap.pi_apply,Fin.addCases_left,Fin.addCases_right,
        ContinuousLinearMap.proj_apply,project,Fin.append_left,Fin.append_right]
  have analytic : AnalyticOnNhd ℝ (project S free) Q.core.realDomain :=
    L_eq ▸ fun x _ => L.analyticAt x
  have fixed (x : Space (S.ordinaryCount + S.freeCount)) (_ : x ∈ Q.core.realDomain) (j : Fin n) :
      project S free x (Fin.castAdd k j) = x (Fin.castAdd S.freeCount (S.retainedOrdinary j)) :=
    Fin.append_left _ _ _
  have proj : AnalyticAt ℝ (fun x : Space S.ordinaryCount => x ∘ S.retainedOrdinary)
      S.flag.ordinaryLimit := (ordinary S).analyticAt _
  have base : S.flag.ordinaryLimit ∘ S.retainedOrdinary = b :=
    (retest_chart_projection S free eligible).1
  have inhabited : Q.core.realDomain.Nonempty := by
    obtain ⟨q,hq⟩ := Q.reference_covered.exists
    exact ⟨D.reference q,hq⟩
  refine ⟨ok,e,sub,⟨eligible.1,retained,added,Q.chart_domain,analytic,
    fun x hx => maps (Q.chart_domain hx),fun x hx i => (scales x (Q.chart_domain hx) i).symm,
    fun x _ i => Fin.append_right _ _ i,fixed,strict,Q.reference_covered,?_,proj,base,?_,?_⟩⟩
  · simpa only [references,dist_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro x _
    exact congrFun arguments.symm x
  · intro sign g g' hg hg' agrees ν
    exact passive_germ_invariance Q.core S.retainedOrdinary (project S free)
      inhabited fixed proj base e (fun _ => (zero (D := D) law ok).tree.array)
      (fun _ => zero_series law ok) sign g g' hg hg' agrees ν

#print axioms possible_of_passive_zero

end Hilbert16.CleanRoom.PrimitiveProjection
