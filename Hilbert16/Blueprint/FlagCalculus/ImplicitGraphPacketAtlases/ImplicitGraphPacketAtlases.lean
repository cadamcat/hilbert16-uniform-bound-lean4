import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AdmittedGraphSamples
import Hilbert16.Blueprint.FlagCalculus.FullOwningSeeds
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.CoordinateGerm
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitPrimitiveLift
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitPrimitiveLift2
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.ImplicitTailAtlases
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailAtlases.InsertOwning
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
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
# `ImplicitGraphPacketAtlases`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem}

/-- The complete fixed background chart and solved-coordinate packet
cores. Local identities restrict to the admitted graph determinations;
real domains contain cofinal genuine original anchor targets.
Source: 04-calculus.tex:141–158,998–1105. -/
structure ImplicitGraphPacketAtlases {tails : AmbientCoefficientTails S}
    {basis : OldImplicitTailBasis S} {L : OldImplicitTailLibrary S tails basis}
    {G : LiftedImplicitGraph S R B} (A : ImplicitTailAtlases L G) where
  context : PacketCore G.Lift F n b
  firstBand : context.firstBand = S.context.firstBand
  primitive_type : context.PrimitiveLift = ImplicitPrimitiveLift S basis
  primitive_lift : ∀ lift, HEq (context.primitiveLift lift) (implicitPrimitiveLift S basis (G.erase lift))
  lift : context.realLift = G.realLift
  real_subset : context.realDomain ⊆ G.realDomain
  cofinal : ∀ O : PacketRequest m (n + q) k (Fin.append b root),
    ∃ O' : PacketRequest m (n + q) k (Fin.append b root), O.Refines O' ∧
      ∀ targets : PacketTargets S.context O', ∀ᶠ a in atTop,
        eraseGraphState (targets.point a) ∈ context.realDomain
  background_tree : ∀ l, (context.backgroundAtlas l).tree = (A.atlas (L.backgroundIndex l)).tree
  background_raw : ∀ l, (context.backgroundAtlas l).raw = (A.atlas (L.backgroundIndex l)).raw
  background_central : ∀ l, LocalLiftedInclusion (context.backgroundAtlas l).central
    (G.central.pullback G.erase (S.context.backgroundAtlas l).central)
  background_to : ∀ sign band l, LocalLiftedInclusion (context.background sign band l)
    ((G.atDepth sign band.castSucc).pullback G.erase (S.context.background sign band l))
  logarithm_to : ∀ sign band l, LocalLiftedInclusion (context.logarithm sign band l)
    ((G.atDepth sign band.castSucc).pullback G.erase (S.context.logarithm sign band l))
  coordinate : Fin q → PacketCore G.Lift F n b
  coordinate_backgroundAtlas : ∀ i, (coordinate i).backgroundAtlas = context.backgroundAtlas
  coordinate_background : ∀ i, (coordinate i).background = context.background
  coordinate_logarithm : ∀ i, (coordinate i).logarithm = context.logarithm
  coordinate_lift : ∀ i, (coordinate i).realLift = context.realLift
  coordinate_free : ∀ i, (coordinate i).freeDomain = context.freeDomain
  coordinate_domain : ∀ i, (coordinate i).realDomain = context.realDomain
  coordinate_firstBand : ∀ i, (coordinate i).firstBand = context.firstBand
  coordinate_primitive_type : ∀ i, (coordinate i).PrimitiveLift = context.PrimitiveLift
  coordinate_primitive_lift : ∀ i lift,
    HEq ((coordinate i).primitiveLift lift) (context.primitiveLift lift)
  coordinate_cutoff_type : ∀ i, (coordinate i).Cutoff = context.Cutoff
  coordinate_cutoff : ∀ i, HEq (coordinate i).cutoff context.cutoff
  coordinate_central : ∀ i, LocalLiftedInclusion (coordinate i).central (G.central.coordinate i)
  coordinate_zero : ∀ i sign p,
    LocalLiftedInclusion ((coordinate i).raw sign ⟨p, 0⟩) ((G.atDepth sign p).coordinate i)
  coordinate_real : ∀ i y, y ∈ context.realDomain →
    (coordinate i).realFunction y = (B.value y i : ℂ)
  coordinate_positive : ∀ i, (coordinate i).tree.array.IsPositive
  coordinate_ordinary : ∀ i sign,
    ((coordinate i).tree.array sign).coeff 0 = G.ordinary.coordinateGerm i
  coordinate_children : ∀ i sign band,
    (coordinate i).tree.children sign band 0 =
      insert 0 {a : ℝ | owningExponent a ∈ implicitPositiveClosure (fullOwningSeeds P sign band)}
  correction_to : ∀ i sign band a, 0 < a → ∀ α,
    IsLaterTailLabel (owningTailStart band) α →
      LocalLiftedInclusion ((coordinate i).raw sign (PacketLabel.insertOwning band a α))
        ((A.atlas (L.correctionIndex band a i)).raw sign α)
  correction_from : ∀ i sign band a, 0 < a → ∀ α,
    IsLaterTailLabel (owningTailStart band) α →
      LocalLiftedInclusion ((A.atlas (L.correctionIndex band a i)).raw sign α)
        ((coordinate i).raw sign (PacketLabel.insertOwning band a α))
  correction_coefficient : ∀ i sign band a, 0 < a → ∀ ν : Space m,
    IsLaterTailLabel (owningTailStart band) (PacketLabel.leaf m ν) →
      ((coordinate i).tree.array sign).coeff (exponentOfCoordinates m (Function.update ν band a)) =
        ((A.atlas (L.correctionIndex band a i)).tree.array sign).coeff (exponentOfCoordinates m ν)
  admitted_coordinate : ∀ i sign p lift y (a : AdmittedImplicitGraphSample G sign p lift y),
    ∃ rep : RepresentativeAt ((coordinate i).raw sign ⟨p, 0⟩) lift y,
      ((coordinate i).raw sign ⟨p, 0⟩).value rep.representative =ᶠ[𝓝 y]
        (fun z => (G.atDepth sign p).value a.representative.representative z i)
  admitted_background : ∀ sign band l lift y
    (a : AdmittedImplicitGraphSample G sign band.castSucc lift y)
    (old : RepresentativeAt (S.context.background sign band l) (G.erase lift)
      (ordinaryGraphInput y a.representative.value)),
    ∃ rep : RepresentativeAt (context.background sign band l) lift y,
      rep.value = old.value
  admitted_logarithm : ∀ sign band l lift y
    (a : AdmittedImplicitGraphSample G sign band.castSucc lift y)
    (old : RepresentativeAt (S.context.logarithm sign band l) (G.erase lift)
      (ordinaryGraphInput y a.representative.value)),
    ∃ rep : RepresentativeAt (context.logarithm sign band l) lift y,
      rep.value = old.value
