import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketData
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.ScalarGraphSources
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Full scalar packets after a regular implicit substitution

The scalar's complete recursively transformed tree is retained. Actual
representatives are chosen on the admitted graph rooms, and their full
packet data use the common new background and primitive dictionaries.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem} {tails : AmbientCoefficientTails S}
  {basis : OldImplicitTailBasis S} {L : OldImplicitTailLibrary S tails basis}
  {G : LiftedImplicitGraph S R B} {A : ImplicitTailAtlases L G}
  {Q : PacketCore Tag F (n + q) (Fin.append b root)}

/-- Full actual scalar output, with the transformed negative-prefix
grammar and cofinal real graph domain. Only admitted old scalar germs
are required to be represented; raw local inclusions preserve all
independent jets on the chosen rooms.
Source: 04-calculus.tex:1068–1105. -/
structure ImplicitScalarPacket (I : OldScalarGraphPresentation S R B basis Q)
    (C : ImplicitGraphPacketAtlases A) (D : ImplicitGraphPacketData C) where
  core : PacketCore G.Lift F n b
  data : PacketData core
  planned : PlannedPacketEstimates data
  complex : PacketComplexPathSupply core data
  tree : core.tree = (A.atlas (L.basisIndex I.index)).tree
  raw_to : ∀ sign α, LocalLiftedInclusion (core.raw sign α)
    ((A.atlas (L.basisIndex I.index)).raw sign α)
  central_to : LocalLiftedInclusion core.central (G.central.pullback G.erase Q.central)
  backgroundAtlas : core.backgroundAtlas = C.context.backgroundAtlas
  background : core.background = C.context.background
  logarithm : core.logarithm = C.context.logarithm
  lift : core.realLift = C.context.realLift
  domain : core.realDomain = C.context.realDomain
  ordinary : core.ordinaryDomain = C.context.ordinaryDomain
  free : core.freeDomain = C.context.freeDomain
  firstBand : core.firstBand = C.context.firstBand
  primitive_type : core.PrimitiveLift = C.context.PrimitiveLift
  primitive_lift : ∀ lift, HEq (core.primitiveLift lift) (C.context.primitiveLift lift)
  originalPrimitive : core.PrimitiveLift → Q.PrimitiveLift
  original_lift : ∀ lift,
    originalPrimitive (core.primitiveLift lift) = Q.primitiveLift (G.erase lift)
  cutoff_type : core.Cutoff = C.context.Cutoff
  cutoff : HEq core.cutoff C.context.cutoff
  real : ∀ y ∈ core.realDomain,
    core.realFunction y = Q.realFunction (realOrdinaryGraphInput y (B.value y))
  admitted_root : ∀ sign lift y (a : AdmittedImplicitGraphSample G sign 0 lift y)
    (old : RepresentativeAt (Q.raw sign (PacketLabel.root m)) (G.erase lift)
      (ordinaryGraphInput y a.representative.value)),
    ∃ rep : RepresentativeAt (core.raw sign (PacketLabel.root m)) lift y,
      rep.value = old.value ∧
        (core.raw sign (PacketLabel.root m)).value rep.representative =ᶠ[𝓝 y]
          (fun z => (Q.raw sign (PacketLabel.root m)).value old.representative
            (ordinaryGraphInput z ((G.atDepth sign 0).value a.representative.representative z)))
  positive : Q.tree.array.IsPositive → core.tree.array.IsPositive
  zero : Q.tree.array.IsZero → core.tree.array.IsZero
  /-- Formal substitution on the same branch does not lower the support: the solved
  coordinates differ from the limiting graph by arrays of positive exponents.
  Source: 04-calculus.tex:1091–1105. -/
  lower_support : ∀ sign (ν : Retest.FlagExponent m),
    (∀ μ, μ < ν → (Q.tree.array sign).coeff μ = 0) →
      ∀ μ, μ < ν → (core.tree.array sign).coeff μ = 0
  /-- At the first exponent of the old scalar the new coefficient is the old one on the
  limiting graph: no positive increment contributes there.
  Source: 04-calculus.tex:1091–1105. -/
  leading_coefficient : ∀ sign (ν : Retest.FlagExponent m),
    (∀ μ, μ < ν → (Q.tree.array sign).coeff μ = 0) →
      (core.tree.array sign).coeff ν = G.ordinary.pullback ((Q.tree.array sign).coeff ν)
  order : ℕ
  context_order : D.order ≤ order
  scalar_order : data.coherenceOrder ≤ order

end Hilbert16.Blueprint
