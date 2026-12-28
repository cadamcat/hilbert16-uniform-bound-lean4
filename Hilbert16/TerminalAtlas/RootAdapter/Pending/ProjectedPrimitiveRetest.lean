import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Tools.InsertionCoordinates
import Hilbert16.CleanRoom.Tools.PassiveGermInvariance
import Hilbert16.CleanRoom.Tools.PassiveTerminalExtraction
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The passive relation of a selected primitive replay

The nullary polynomial gives the zero ordinary increment on the actual
refined primitive room. The relation retains the node, free and
ordinary maps used by the projection.
Source: `04-calculus.tex:1089–1133`, `05-elimination.tex:100–182`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PrimitiveProjection

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open scoped Topology
open Refinement

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core B)}

/-- Any packet on the refined chart gives the passive relation of a projected
primitive. It has the retained nodes, the ordinary projection and zero ordinary
increments. Source: `04-calculus.tex:1089–1133`. -/
theorem exists_passiveRetest_on_core
    {a : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
    {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {input : PrimitiveFlagMap model C} {replay : PrimitiveFlagMap model D}
    {free : Fin k ↪o Fin S.freeCount} {T : Type}
    (Z : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit) (packetData : PacketData Z)
    (chart_domain : Z.realDomain ⊆ D.domain) (reference_covered : ∀ᶠ q in atTop, D.reference q ∈ Z.realDomain)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ i, D.scale x (S.oldNode i) = C.scale (project S free x) i)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free) :
    ∃ R : PrimitiveRetest input replay, R.oldNode = S.oldNode ∧ R.oldFree = free ∧
      R.oldCoordinates = project S free ∧ R.domain = Z.realDomain ∧ R.ordinary = ordinary S ∧
      ∀ j sign ν, ((R.increment j).tree.array sign).coeff ν = 0 := by
  obtain ⟨insertion,kept,inserted⟩ := exists_flagInsertion_on m S.scaleCount S.oldNode
  let Z₀ := Calculation.Constant.core Z 0
  let data : PacketData Z₀ := Hilbert16.PacketCalculus.polyOrdinaryPacketData
    (Calculation.Constant.inputs Z) (Calculation.Constant.maps Z) (.constant 0) packetData (fun i => Fin.elim0 i)
  have zeroGerm :
      ComplexOrdinaryGerm.ofFun (x := S.flag.ordinaryLimit)
        (fun _ : Space S.ordinaryCount => (0 : ℂ)) analyticAt_const = 0 := Subtype.ext rfl
  have zeroArray : Z₀.tree.array.IsZero := by
    intro sign ν
    have formal := (Calculation.Constant.identity Z 0).2.2.2.1 sign
    have series : (Z₀.tree.array sign).toHahnSeries = 0 := by
      simpa [PacketPolynomial.series,zeroGerm] using formal
    exact congrArg (fun h => h.coeff ν) series
  have tail : ∀ᶠ q in atTop, D.reference q ∈ Z₀.realDomain := by
    filter_upwards [reference_covered] with q hq
    change D.reference q ∈ Hilbert16.PacketCalculus.polyRealDomain (Calculation.Constant.inputs Z)
    exact ⟨hq,mem_iInter.mpr fun i => i.elim0⟩
  have fixed (x : Space (S.ordinaryCount + S.freeCount)) (_ : x ∈ Z.realDomain) (j : Fin n) :
      project S free x (Fin.castAdd k j) = x (Fin.castAdd S.freeCount (S.retainedOrdinary j)) :=
    Fin.append_left _ _ _
  have analytic : AnalyticOnNhd ℝ (project S free) Z.realDomain :=
    fun x _ => (coordinatePullback S.retainedOrdinary free).analyticAt x
  have ordinary_analytic : AnalyticAt ℝ (fun x : Space S.ordinaryCount => x ∘ S.retainedOrdinary)
      S.flag.ordinaryLimit := (ordinary S).analyticAt _
  have base : S.flag.ordinaryLimit ∘ S.retainedOrdinary = b :=
    (retest_chart_projection S free eligible).1
  have inhab : Z.realDomain.Nonempty := by
    obtain ⟨q,hq⟩ := reference_covered.exists
    exact ⟨D.reference q,hq⟩
  let relation : PrimitiveRetest input replay :=
    { insertion := insertion
      oldNode := S.oldNode
      oldFree := free
      free_preserved := eligible.1
      exponent_coordinates := kept
      exponent_zero_elsewhere := inserted
      domain := Z.realDomain
      domain_open := Z.realDomain_open
      domain_inside := chart_domain
      oldCoordinates := project S free
      coordinates_analytic := analytic
      old_admissible := fun _ hx => maps (chart_domain hx)
      exact_scales := fun x hx i => (scales x (chart_domain hx) i).symm
      free_recovery := fun x _ i => Fin.append_right _ _ i
      subsequence := sub
      strictMono := strict
      reference_domain := reference_covered
      perturbation := by
        simpa only [references,dist_self] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      ordinary := fun x => x ∘ S.retainedOrdinary
      ordinary_analytic := ordinary_analytic
      ordinary_base := base
      IncrementTag := fun _ => T
      increment := fun _ => Z₀
      increment_data := fun _ => data
      increment_strictly_positive := fun _ sign ν _ => zeroArray sign ν
      increment_covered := fun _ => tail
      increment_identity := by
        intro j x hx hZ
        rw [Z₀.realFunction_identity x hx, Calculation.Constant.value Z 0 x hx, fixed x hZ j]
        simp
      germ_invariance := fun sign g g' hg hg' agrees ν =>
        passive_germ_invariance Z S.retainedOrdinary (project S free)
          inhab fixed ordinary_analytic base insertion (fun _ => Z₀.tree.array)
          (fun _ => zeroArray) sign g g' hg hg' agrees ν
      arguments_identity := fun x _ => congrFun arguments.symm x }
  exact ⟨relation, rfl, rfl, rfl, rfl, rfl, fun _ sign ν => zeroArray sign ν⟩

#print axioms exists_passiveRetest_on_core
end Hilbert16.CleanRoom.PrimitiveProjection
