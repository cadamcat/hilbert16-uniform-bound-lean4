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
import Hilbert16.CleanRoom.Calculus.ListedRecuts
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PrimitiveProjection
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Tools.InsertionCoordinates
import Hilbert16.CleanRoom.Tools.PassiveGermInvariance
import Hilbert16.CleanRoom.Tools.PassiveZero
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.PrefixSupport
/-! # The primitive diagram on a smaller room of a passive chart

The fields of the primitive diagram read only the real domain of the refined occurrence, its datum law and the zero
calculated on it. So they pass from the refined packet to every core whose real domain lies in the chart and holds a
tail of the refined references (`possible_of_passive_zero_on`). A recut of the core of the refined packet to an open
ordinary room around the base point and a free room which holds a tail of the free references is such a core
(`recut_covered`), and the zero is calculated on it from the joint law of a list and the record of the one-member list
of the refined core, recut to the same rooms (`possible_recut`).
Source: `04-calculus.tex:95–109,185–196,1091–1133`, `11-counting.tex:881–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PrimitiveProjection

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.OneRateLayers
open scoped Topology
open Refinement JointGrowth

/-- A recut to an open ordinary room around the base point and a free room which holds a tail of the free references
holds a tail of the references. -/
theorem recut_covered {T : Type} {M N r : ℕ} {F' : FlagSignature M r} {b' : Space N}
    (D : RealFlagCoordinates F' N b') {K : PacketCore T F' N b'} {O : Set (Space N)} {W : Set (Space r)}
    (inside : Inside K O W) (tail : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd N j)) ∈ W) :
    ∀ᶠ q in atTop, D.reference q ∈ (recut K O W inside).realDomain :=
  ((D.ordinary_limit.eventually (inside.1.mem_nhds inside.2.1)).and tail).mono fun _ h => h

variable {a m n k : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
  {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {Tag : Type} {P : RealPacketField Tag F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {input : PrimitiveFlagMap model C} {replay : PrimitiveFlagMap model D}
  {word : List (Fin a)} {E : FlagChartExtension D} {V : Set (Space S.freeCount)}

/-- Once the zero has been constructed on a core whose real domain lies in the chart and holds a tail of the
references, that domain, the references and the replayed arguments pay every field of the diagram. -/
theorem possible_of_passive_zero_on {T : Type}
    {Z : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (domain : Z.realDomain ⊆ D.domain) (covered : ∀ᶠ q in atTop, D.reference q ∈ Z.realDomain)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ i, D.scale x (S.oldNode i) = C.scale (project S free x) i)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free)
    (law : UniformDatumLaw Z) (ok : (passiveZero D law).isSome) :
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
  have analytic : AnalyticOnNhd ℝ (project S free) Z.realDomain :=
    L_eq ▸ fun x _ => L.analyticAt x
  have fixed (x : Space (S.ordinaryCount + S.freeCount)) (_ : x ∈ Z.realDomain) (j : Fin n) :
      project S free x (Fin.castAdd k j) = x (Fin.castAdd S.freeCount (S.retainedOrdinary j)) :=
    Fin.append_left _ _ _
  have proj : AnalyticAt ℝ (fun x : Space S.ordinaryCount => x ∘ S.retainedOrdinary)
      S.flag.ordinaryLimit := (ordinary S).analyticAt _
  have base : S.flag.ordinaryLimit ∘ S.retainedOrdinary = b :=
    (retest_chart_projection S free eligible).1
  have inhabited : Z.realDomain.Nonempty := by
    obtain ⟨q,hq⟩ := covered.exists
    exact ⟨D.reference q,hq⟩
  refine ⟨ok,e,sub,⟨eligible.1,retained,added,domain,analytic,
    fun x hx => maps (domain hx),fun x hx i => (scales x (domain hx) i).symm,
    fun x _ i => Fin.append_right _ _ i,fixed,strict,covered,?_,proj,base,?_,?_⟩⟩
  · simpa only [references,dist_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  · intro x _
    exact congrFun arguments.symm x
  · intro sign g g' hg hg' agrees ν
    exact passive_germ_invariance Z S.retainedOrdinary (project S free)
      inhabited fixed proj base e (fun _ => (zero (D := D) law ok).tree.array)
      (fun _ => zero_series law ok) sign g g' hg hg' agrees ν

/-- The diagram on a recut of the refined packet to an open ordinary room around the base point and a free room which
holds a tail of the free references: the zero is calculated on the recut from the joint law of a list and the record
of the one-member list of the refined core, recut to the same rooms. -/
theorem possible_recut (joint : ListedJoint) (Q : ChartFramePacket replay word E V)
    (record : Recorded Q.core (fun _ : Fin 1 => Q.core))
    {O : Set (Space S.ordinaryCount)} {W : Set (Space S.freeCount)} (inside : Inside Q.core O W)
    (tail : ∀ᶠ q in atTop, (fun j => D.reference q (Fin.natAdd S.ordinaryCount j)) ∈ W)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ i, D.scale x (S.oldNode i) = C.scale (project S free x) i)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free)
    (law : UniformDatumLaw (recut Q.core O W inside)) :
    Possible input replay S.oldNode free S.retainedOrdinary (project S free) law := by
  have nonempty : W.Nonempty := by
    obtain ⟨q, hq⟩ := tail.exists
    exact ⟨_, hq⟩
  have recorded : Recorded (recut Q.core O W inside) (fun _ : Fin 1 => recut Q.core O W inside) :=
    record.recut_all inside (fun _ => inside) nonempty law.choose.regime
  exact possible_of_passive_zero_on (fun _ hx => Q.chart_domain (inside.2.2.2 hx)) (recut_covered D inside tail)
    eligible maps scales sub strict references arguments law
    (passiveZero_isSome joint D law recorded (recut_covered D inside tail))

#print axioms recut_covered
#print axioms possible_of_passive_zero_on
#print axioms possible_recut

end Hilbert16.CleanRoom.PrimitiveProjection
