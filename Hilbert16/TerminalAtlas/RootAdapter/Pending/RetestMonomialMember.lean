import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalLeaves
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedMonomialFamily
/-! # Append the retested displayed monomial

The old occurrence inherits the old frame's background atlas. The
new member uses the retained exponents, with exponent zero at every
inserted node.
Source: `04-calculus.tex:315–354,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.PacketCalculus Hilbert16.FlagSequences Hilbert16.ExponentialMonomial JointGrowth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {O : Set (ComplexSpace S.ordinaryCount)} {K : PacketCore (FlagLift F) F n b}

/-- A displayed occurrence over the old chart extends the exact refined list. -/
theorem extendsWith_retested_monomial
    (Q : RealPacketField (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (eligible : FloorPlan.eligible S free) (γ : Space m)
    (w : Joint.Occurrences (FlagLift F) (.monomial γ : RootExpression C))
    (before : Joint.RealizesAt (.monomial γ : RootExpression C) w K)
    (value : ∀ x ∈ K.realDomain, K.realFunction x = ((RootExpression.monomial γ : RootExpression C).eval x : ℂ))
    (oldFrame : RootFrame C P.core) (newFrame : RootFrame D Q.core)
    (oldAtlas : K.backgroundAtlas = P.core.backgroundAtlas)
    (projected : MapsTo (project S free) Q.core.realDomain K.realDomain)
    (newScales : ∀ x ∈ Q.core.realDomain, Q.scale x = D.scale x)
    (scales : ∀ x ∈ Q.core.realDomain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j) :
    ExtendsWith (L := Q.core) (RetestedMember (D := D) free Q.core O (.monomial γ : RootExpression C) K w) := by
  intro v T list room
  have listed := list
  obtain ⟨_, _, _, _, _, _, c₀, isContext⟩ := listed
  let δ := extendScaleCoefficient S.oldNode γ
  let Z := monomialAtom (T c₀) δ
  let T' := Fin.snoc (α := fun _ => FrameAtom Q.core) T Z
  let occurrence : Joint.Presented (FlagLift S.signature) D := ⟨.monomial δ, ULift.up ()⟩
  have core : Z.core = Calculation.currentCore Q.core δ :=
    congrArg (fun L => Calculation.currentCore L δ) isContext
  have Zroom : Z.core.realDomain = Q.core.realDomain := by rw [core]; rfl
  have sameRoom (j : Fin (v + 1)) : (T' j).core.realDomain = Q.core.realDomain := by
    induction j using Fin.lastCases with
    | last => rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]; exact Zroom
    | cast j => simpa only [T', Fin.snoc_castSucc] using room j
  have after : RootExpression.displayed δ Z.core := monomialAtom_built D (T c₀) δ
  have terminal : Terminal S K.toPacketAtlas Z.core.toPacketAtlas :=
    terminal_of_displayed_monomials (retest_chart_projection S free eligible).1
      oldFrame newFrame oldAtlas Z.backgroundAtlas_frame before after
  have unused : RawUnused S.oldNode Z.core.coefficientFamily O := by
    rw [core]
    exact displayedCore_rawUnused newFrame.atlasFrame δ
      (fun sign _ i => Calculation.scaleGerm Q.core sign i.val)
      (fun sign _ i => Calculation.scaleRepresentative Q.core sign i.val)
      (extendScaleCoefficient_new S.oldNode γ) O
  have actual (x) (hx : x ∈ Z.core.realDomain) :
      Z.core.realFunction x = (occurrence.1.eval x : ℂ) := by
    rw [core, Calculation.current_core_value Q δ x (core ▸ hx), newScales x (Zroom ▸ hx)]
    rfl
  refine ⟨v + 1, T', Fin.last v, CanonicalList.Extends.snoc T Z, list.monomial c₀ δ, sameRoom, ?_⟩
  rw [show T' (Fin.last v) = Z from Fin.snoc_last _ _]
  refine ⟨occurrence, ⟨rfl, after⟩, after, terminal, unused, actual, ?_, Zroom⟩
  intro x hx
  rw [actual x hx, value _ (projected (Zroom ▸ hx))]
  change (Real.exp (-(∑ j, extendScaleCoefficient S.oldNode γ j * D.scale x j)) : ℂ) =
    (Real.exp (-(∑ j, γ j * C.scale (project S free x) j)) : ℂ)
  rw [extendScaleCoefficient_sum]
  exact congrArg (fun y : ℝ => (Real.exp (-y) : ℂ))
    (Finset.sum_congr rfl fun j _ => congrArg (γ j * ·) (scales x (Zroom ▸ hx) j))

#print axioms extendsWith_retested_monomial

end Hilbert16.CleanRoom.Refinement
