import Hilbert16.Blueprint.ComplexFiniteJet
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
import Hilbert16.Blueprint.TaylorRetest
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.PrimitiveProjection
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.InsertionCoordinates
import Hilbert16.CleanRoom.Tools.PassiveGermInvariance
import Hilbert16.CleanRoom.Tools.PassivePrimitiveProjection
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.FlagInsertion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.InsertionTransport
import Hilbert16.Retest.PrefixSupport
/-! # Terminal coefficients of the passive primitive diagram

The signed extraction of an actual primitive retest keeps the retained
coefficients and gives zero in unused exponent coordinates.
Source: `04-calculus.tex:1091–1117,1121–1133`. -/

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
  {T : Type}
  {new : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}

private theorem terminal_of_passive_array_extraction {X : Type} {c c' : X}
    {old : PacketCore (FlagLift F) F n b}
    {source : PairedArray m n b}
    {target : PairedArray S.scaleCount S.ordinaryCount S.flag.ordinaryLimit}
    (oldArray : old.tree.array = source) (newArray : new.tree.array = target)
    (op : TaylorRetest
      (c := ({context := c',dimension := S.ordinaryCount,point := S.flag.ordinaryLimit} :
        Retest.OrdinaryChart X)) (m' := S.scaleCount) (pairedArrayInChart c source))
    (kept : ∀ γ i, exponentCoordinates S.scaleCount
      (op.insertion.map (exponentOfCoordinates m γ)) (S.oldNode i) = γ i)
    (added : ∀ γ j, j ∉ range S.oldNode → exponentCoordinates S.scaleCount
      (op.insertion.map (exponentOfCoordinates m γ)) j = 0)
    (projection : op.ordinary.toFun = ordinary S)
    (zero : ∀ sign j ν, ((op.increment sign j).coeff ν).germ = 0)
    (germs : ∀ sign ν, (op.apply sign ν).germ = (target sign).coeff ν) :
    Terminal S old.toPacketAtlas new.toPacketAtlas := by
  classical
  have inserted (γ : Space m) : op.insertion.map (exponentOfCoordinates m γ) =
      exponentOfCoordinates S.scaleCount (extendScaleCoefficient S.oldNode γ) := by
    apply (exponentCoordinateEquiv S.scaleCount).symm.injective
    change exponentCoordinates S.scaleCount _ = exponentCoordinates S.scaleCount _
    rw [exponentCoordinates_ofCoordinates]
    funext j
    by_cases h : j ∈ range S.oldNode
    · obtain ⟨i,rfl⟩ := h
      rw [kept,extendScaleCoefficient_old]
    · rw [added _ _ h,extendScaleCoefficient_new _ _ _ h]
  have zero' (sign : Bool) j ν : (op.increment sign j).coeff ν = 0 :=
    ComplexChartGerm.ext (zero sign j ν)
  let a := fun sign μ => (pairedArrayInChart c source sign).coeff μ
  have read (sign : Bool) ν : (target sign).coeff ν =
      (ComplexChartMap.pullback op.ordinary (op.insertion.extendCoefficients (a sign) ν)).germ := by
    rw [← germs, zero_increment_coefficient op sign (zero' sign), Retest.FlagInsertion.coeff_seriesRingHom]
    rfl
  unfold Terminal
  rw [show old.toPacketAtlas.tree.array = source from oldArray,
    show new.toPacketAtlas.tree.array = target from newArray]
  constructor
  · intro sign γ
    rw [read sign, ← inserted γ]
    have hit (μ : Retest.FlagExponent m) :
        op.insertion.extendCoefficients (a sign) (op.insertion.map μ) = a sign μ :=
      op.insertion.orderEmbedding.injective.extend_apply (a sign) 0 μ
    rw [hit]
    let f : Germ (𝓝 b) ℂ := ((source sign).coeff (exponentOfCoordinates m γ) : ComplexOrdinaryGerm b)
    have base : op.ordinary.toFun S.flag.ordinaryLimit = b := op.ordinary.map_point
    have tends : Tendsto op.ordinary.toFun (𝓝 S.flag.ordinaryLimit) (𝓝 b) := by
      have atImage : Tendsto op.ordinary.toFun (𝓝 S.flag.ordinaryLimit)
          (𝓝 (op.ordinary.toFun S.flag.ordinaryLimit)) := op.ordinary.analytic.continuousAt
      exact atImage.mono_right (le_of_eq (congrArg nhds base))
    change f.compTendsto op.ordinary.toFun tends =
      ((Quotient.out f ∘ ordinary S) : Germ (𝓝 S.flag.ordinaryLimit) ℂ)
    calc
      _ = ((Quotient.out f ∘ op.ordinary.toFun) : Germ (𝓝 S.flag.ordinaryLimit) ℂ) := by
        conv_lhs => rw [← Quotient.out_eq f]
        rfl
      _ = _ := by rw [projection]
  · intro sign ν j missing nonzero
    have outside : ¬∃ μ, op.insertion.map μ = exponentOfCoordinates S.scaleCount ν := by
      rintro ⟨μ,hμ⟩
      have empty := added (exponentCoordinates m μ) j missing
      rw [exponentOfCoordinates_coordinates,hμ,exponentCoordinates_ofCoordinates] at empty
      exact nonzero empty
    have empty : op.insertion.extendCoefficients (a sign) (exponentOfCoordinates S.scaleCount ν) = 0 :=
      Function.extend_apply' _ _ _ outside
    rw [read,empty,map_zero]
    exact map_zero (ComplexChartGerm.ringEquiv _)

/-- Interpret a signed extraction with zero ordinary increments as the
terminal coefficient comparison on the original and refined cores. -/
theorem terminal_of_passive_extraction {X : Type} {c c' : X}
    {old : PacketCore (FlagLift F) F n b}
    (op : TaylorRetest
      (c := ({context := c',dimension := S.ordinaryCount,point := S.flag.ordinaryLimit} :
        Retest.OrdinaryChart X)) (m' := S.scaleCount) (pairedArrayInChart c old.tree.array))
    (kept : ∀ γ i, exponentCoordinates S.scaleCount
      (op.insertion.map (exponentOfCoordinates m γ)) (S.oldNode i) = γ i)
    (added : ∀ γ j, j ∉ range S.oldNode → exponentCoordinates S.scaleCount
      (op.insertion.map (exponentOfCoordinates m γ)) j = 0)
    (projection : op.ordinary.toFun = ordinary S)
    (zero : ∀ sign j ν, ((op.increment sign j).coeff ν).germ = 0)
    (germs : ∀ sign ν, (op.apply sign ν).germ = (new.tree.array sign).coeff ν) :
    Terminal S old.toPacketAtlas new.toPacketAtlas :=
  terminal_of_passive_array_extraction rfl rfl op kept added projection zero germs

/-- The passive primitive diagram pays the complete retained and unused
terminal coefficient comparison on its actual old and new cores. -/
theorem terminal_of_possible
    {old : PacketCore (FlagLift F) F n b}
    {a : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
    {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {input : PrimitiveFlagMap model C} {replay : PrimitiveFlagMap model D}
    {table : PrimitiveTable model} {word : List (Fin a)} {free : Fin k ↪o Fin S.freeCount}
    (law : UniformDatumLaw new)
    (oldReal : table.Realized input word old) (newReal : table.Realized replay word new)
    (possible : Possible input replay S.oldNode free S.retainedOrdinary (project S free) law) :
    Terminal S old.toPacketAtlas new.toPacketAtlas := by
  obtain ⟨ok,e,sub,fits⟩ := possible
  obtain ⟨X,c,c',op,hinsertion,hordinary,hzero,hcoeff⟩ :=
    signed_extraction input replay S.oldNode free S.retainedOrdinary (project S free) law ok
      e sub fits oldReal newReal
  refine terminal_of_passive_extraction op ?_ ?_ hordinary hzero hcoeff
  · rw [hinsertion]
    exact fits.exponent_coordinates
  · rw [hinsertion]
    exact fits.exponent_zero_elsewhere

/-- The selected library's passive terminal comparison uses the actual
zero increment packet on the refined primitive room. The packet data of
that primitive suffice to form the nullary operation.
Source: `04-calculus.tex:1089–1133`, `11-counting.tex:881–894`. -/
theorem terminal_of_projected_library_packets
    {old : PacketCore (FlagLift F) F n b}
    {a : ℕ} {kernel : ScalarKernel a} {model : PrimitiveCertificate kernel}
    {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {input : PrimitiveFlagMap model C} {replay : PrimitiveFlagMap model D}
    {word : List (Fin a)} {free : Fin k ↪o Fin S.freeCount}
    {E : FlagChartExtension D} {V : Set (Space S.freeCount)}
    (Q : ChartFramePacket replay word E V) (library : RetestablePrimitiveLibrary model)
    (oldArray : old.tree.array = (library.packet m n k F b C input word).core.tree.array)
    (newArray : Q.core.tree.array = (library.packet S.scaleCount S.ordinaryCount S.freeCount
      S.signature S.flag.ordinaryLimit D replay word).core.tree.array)
    (eligible : FloorPlan.eligible S free)
    (maps : MapsTo (project S free) D.domain C.domain)
    (scales : ∀ x ∈ D.domain, ∀ i, D.scale x (S.oldNode i) = C.scale (project S free x) i)
    (sub : ℕ → ℕ) (strict : StrictMono sub)
    (references : ∀ q, project S free (D.reference q) = C.reference (sub q))
    (arguments : replay.arguments = input.arguments ∘ project S free) :
    Terminal S old.toPacketAtlas Q.core.toPacketAtlas := by
  obtain ⟨insertion,kept,inserted⟩ := exists_flagInsertion_on m S.scaleCount S.oldNode
  let Z := Q.core
  let Z₀ := Calculation.Constant.core Z 0
  let data : PacketData Z₀ := Hilbert16.PacketCalculus.polyOrdinaryPacketData
    (Calculation.Constant.inputs Z) (Calculation.Constant.maps Z) (.constant 0) Q.data (fun i => Fin.elim0 i)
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
    filter_upwards [Q.reference_covered] with q hq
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
    obtain ⟨q,hq⟩ := Q.reference_covered.exists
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
      domain_inside := Q.chart_domain
      oldCoordinates := project S free
      coordinates_analytic := analytic
      old_admissible := fun _ hx => maps (Q.chart_domain hx)
      exact_scales := fun x hx i => (scales x (Q.chart_domain hx) i).symm
      free_recovery := fun x _ i => Fin.append_right _ _ i
      subsequence := sub
      strictMono := strict
      reference_domain := Q.reference_covered
      perturbation := by
        simpa only [references,dist_self] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      ordinary := fun x => x ∘ S.retainedOrdinary
      ordinary_analytic := ordinary_analytic
      ordinary_base := base
      IncrementTag := fun _ => FlagLift S.signature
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
  obtain ⟨diagram⟩ := library.descent m n k S.scaleCount S.ordinaryCount S.freeCount F S.signature
    b S.flag.ordinaryLimit C D input replay relation word
  exact terminal_of_passive_array_extraction oldArray newArray diagram.extraction
    (by rw [diagram.insertion_identity]; exact kept)
    (by rw [diagram.insertion_identity]; exact inserted)
    diagram.ordinary_identity (fun sign j ν => (diagram.increments_identity sign j ν).trans
      (zeroArray sign ν)) diagram.coefficient_identity

#print axioms terminal_of_projected_library_packets
#print axioms terminal_of_passive_extraction
#print axioms terminal_of_possible

end Hilbert16.CleanRoom.PrimitiveProjection
