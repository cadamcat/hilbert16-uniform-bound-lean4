import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.FrameMaps.CanonicalMonomialSourcePreparation
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.DisplayedMapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.TerminalAtlas.RootAdapter.Expressions
import Hilbert16.TerminalAtlas.RootAdapter.Leaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveMonomialTerminal
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedOrdinaryLeaf
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Mapped leaves of the replayed atomic family

Retain the actual packet data and prepared map of each analytic germ or
finite exponential weight, before using that leaf in a polynomial.
Source: `04-calculus.tex:185–241,315–354,1107–1137`, `11-counting.tex:838–871`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FrameMaps Hilbert16.FramePolynomial
open Hilbert16.PacketCalculus Hilbert16.OneRateLayers Hilbert16.FlagSequences
open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial
open scoped Topology
open Refinement

/-- Equal maps to one packet carry the same local samples. -/
theorem mapSamples_of_heq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C P P' : PacketCore Tag F n b} (same : P = P') {M : PreparedPacketEvaluationMap C P}
    {M' : PreparedPacketEvaluationMap C P'} (equal : HEq M M') (samples : MapSampleTransport M'.toLoose) :
    Nonempty (MapSampleTransport M.toLoose) := by
  subst same
  cases equal
  exact ⟨samples⟩

/-- The selected mapped leaf on the carrier's frame. Its actual prepared
map accompanies its two real readings and signed terminal comparison. -/
structure ReplayedMappedAtom
    {Tag T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {old : RealPacketField Tag F n b} {B : PacketRegimeWitness old.core}
    (S : FlagSaturation (packetOrdinaryFlag old.core B)) (free : Fin k ↪o Fin S.freeCount)
    {C : RealFlagCoordinates F n b}
    (D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (carrier : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (Y : PacketCore Tag F n b) (f : RootExpression C) where
  atom : FrameAtom carrier
  data : PacketData atom.core
  paths : PacketPathSupply atom.core data
  map : PreparedPacketEvaluationMap carrier atom.core
  loss : PreparedScaleLossTransport map
  samples : Nonempty (MapSampleTransport map.toLoose)
  domains : PreparationDomainPullbacks carrier map.prepare
  cutoff : (∀ c r s, (carrier.cutoff c).value r = (carrier.cutoff c).value s) →
    ∀ c r s, (atom.core.cutoff c).value r = (atom.core.cutoff c).value s
  expression : RootExpression D
  occurrences : Occurrences T expression
  realizes : RealizesAt expression occurrences atom.core
  real : ∀ x ∈ atom.core.realDomain, atom.core.realFunction x = (expression.eval x : ℂ)
  projected : ∀ x ∈ atom.core.realDomain, atom.core.realFunction x = (f.eval (project S free x) : ℂ)
  terminal : Terminal S Y.toPacketAtlas atom.core.toPacketAtlas

/-- A displayed monomial extends its exponent by zero at unused nodes.
Its packet on the refined carrier is the displayed one. It comes with its
actual scaled map, the pulled-back real value, and the retained signed terminal arrays.
Source: `04-calculus.tex:315–354,1121–1133`, `11-counting.tex:844–894`. -/
theorem exists_projectedMonomialLeaf
    {Tag T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {old : RealPacketField Tag F n b} {B : PacketRegimeWitness old.core}
    {S : FlagSaturation (packetOrdinaryFlag old.core B)} {free : Fin k ↪o Fin S.freeCount}
    {C : RealFlagCoordinates F n b}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (P : RealPacketField T S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (flag : FieldFlagIdentity P D) (oldFrame : RootFrame C old.core)
    (newFrame : RootFrame D P.core) {Y : PacketCore Tag F n b}
    (chart : Y.backgroundAtlas = old.core.backgroundAtlas)
    (γ : Space m) (source : RootExpression.displayed γ Y)
    (scales : ∀ x ∈ P.core.realDomain, ∀ i, D.scale x (S.oldNode i) =
      C.scale (project S free x) i)
    (base : ordinary S S.flag.ordinaryLimit = b) :
    let δ := extendScaleCoefficient S.oldNode γ
    let f := RootExpression.monomial (C := D) δ
    ∃ M : MonomialPacket P.core δ,
      M.core.realDomain = P.core.realDomain ∧
      PreparedScaleLossTransport M.evaluationMap ∧ Nonempty (MapSampleTransport M.evaluationMap.toLoose) ∧
      Hilbert16.FramePolynomial.PreparationDomainPullbacks P.core M.evaluationMap.prepare ∧
      ((∀ c r s, (P.core.cutoff c).value r = (P.core.cutoff c).value s) →
        ∀ c r s, (M.core.cutoff c).value r = (M.core.cutoff c).value s) ∧
      f.built M.core ∧
      (∀ x ∈ M.core.realDomain, M.core.realFunction x = (f.eval x : ℂ)) ∧
      (∀ x ∈ M.core.realDomain, f.eval x =
        (RootExpression.monomial (C := C) γ).eval (project S free x)) ∧
      Terminal S Y.toPacketAtlas M.core.toPacketAtlas ∧
      ∃ (coeff : Bool → (j : Fin S.scaleCount) → LaterRate j → ComplexOrdinaryGerm S.flag.ordinaryLimit)
        (rep : ∀ sign j i, OrdinaryCoefficient S.ordinaryCount S.flag.ordinaryLimit (coeff sign j i)),
        M.core = Hilbert16.ExponentialMonomial.displayedCore S.signature P.core δ coeff rep := by
  let δ := extendScaleCoefficient S.oldNode γ
  obtain ⟨M,room,unit,loss,cutoff,domains,coeff,rep,core,map,_⟩ :=
    Hilbert16.FrameMaps.exists_canonicalMonomialPacket_with_domainPullbacks P.core P.data δ
  let selected := Hilbert16.TerminalModels.TerminalRecipe.canonicalMonomialConstruction P δ M unit
  have formula := Hilbert16.TerminalAtlas.RootAdapter.monomial flag selected
  have value := (Hilbert16.TerminalAtlas.RootAdapter.core_value formula).2
  have displayed : RootExpression.displayed δ M.core :=
    ⟨P.core,⟨M.actual⟩,((congrArg (fun Q => Q.tree.array) selected.core).symm.trans
      selected.taylor_array.symm)⟩
  have read (x) (hx : x ∈ M.core.realDomain) :
      M.core.realFunction x = ((RootExpression.monomial (C := D) δ).eval x : ℂ) := by
    simpa only [selected.core] using value x (selected.core.symm ▸ hx)
  refine ⟨M,room,loss,mapSamples_of_heq core map (displayedMapSamples P.core δ coeff rep),domains,cutoff,displayed,read,?_,?_,coeff,rep,core⟩
  · intro x hx
    change Real.exp (-(∑ j, extendScaleCoefficient S.oldNode γ j * D.scale x j)) =
      Real.exp (-(∑ j, γ j * C.scale (project S free x) j))
    rw [extendScaleCoefficient_sum]
    congr 2
    exact Finset.sum_congr rfl fun j _ => by rw [scales x (room ▸ hx) j]
  · exact terminal_of_displayed_monomials base oldFrame newFrame chart
      M.actual.restriction.backgroundAtlas source displayed

#print axioms exists_projectedMonomialLeaf

end Hilbert16.CleanRoom.Joint
