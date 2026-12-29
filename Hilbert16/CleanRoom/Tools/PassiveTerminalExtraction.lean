import Hilbert16.Blueprint.ComplexFiniteJet
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.CleanRoom.PrimitiveTable
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.Tools.ProjectedRetestChart
import Hilbert16.CleanRoom.Tools.InsertionCoordinates
import Hilbert16.CleanRoom.Tools.PassiveGermInvariance
/-! # Terminal coefficients of the passive primitive diagram

The signed extraction of an actual primitive retest keeps the retained
coefficients and gives zero in unused exponent coordinates.
Source: `04-calculus.tex:1091–1117,1121–1133`. -/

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

end Hilbert16.CleanRoom.PrimitiveProjection
