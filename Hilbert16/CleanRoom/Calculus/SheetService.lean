import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.GraphRules
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SheetDemands
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Old tests through the sheets of a graph

The estimates of a solved list read the old functions at the points of the sheets over a carried family of the solved chart, and on
the segments between two adjacent sheets over the fringes. The old chart serves one family of trials through all these points, for
all members, signs and bands together. So one family of old tests gives all these reads, with common constants. This file states
what is asked of the graph: the sheets with bounded derivatives, the derivative of the equations near its value at the ordinary
point, and the served trials.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,795–855,889–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- At a point of a band the real derivative of the equations in the unknowns is within one half of an isomorphism, for all
representatives at one determination. Source: `04-calculus.tex:210–220,839–869,943–977`. -/
def EquationsClose (P : OrdinaryImplicitProblem Tag F n q b u) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (sign : Bool) (j : Fin m) (L : Tag)
    (x : ComplexSpace ((n + q) + k)) : Prop :=
  ∀ r : ∀ c, RepresentativeAt ((P.equation c).raw sign ⟨j.castSucc, 0⟩) L x,
    ‖ContinuousLinearMap.id ℝ (ComplexSpace q) - J.symm.toContinuousLinearMap.comp ((fderiv ℝ (fun X c =>
      ((P.equation c).raw sign ⟨j.castSucc, 0⟩).value (r c).representative X) x).comp (unknownInclusion n k q))‖ ≤ 1 / 2

/-- The sheets of a graph over a family of the new variables, with one served family of old trials through all points of the sheets and
through all points of the segments between adjacent sheets over the fringes. The sheets have bounded derivatives. The order of the steps between
adjacent sheets is not asked: the equations pay it.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,795–855,889–1004`. -/
structure SheetService (G : LiftedImplicitGraph S R B) (V : ServedChart S.context) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift)
    (branch : Space (n + k) → Space q) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (ρ : ℝ) (O : PacketRequest m (n + q) k (Fin.append b u))
    {c : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b c ι) (N : ℕ) where
  /-- The indices of the trials, over the members of the family. -/
  Index : Type
  member : Index → ι
  near : Set (ComplexSpace (n + q))
  order : ℕ
  order_large : m + 6 ≤ order
  trials : FrameTrials V.chart near order (A.reindex member)
  box : trials.box ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ
  serving : FrameServing V.chart V.mark V.power O trials
  /-- At their columns the trials run over the real branch. -/
  column : ∀ a, trials.tests.reference a (trials.point a).re =
    Fin.append ((A.test (member a)).ordinary.real_reference (trials.point a).re)
      (branch (packetRealSourcePath (A.test (member a)) (trials.point a).re))
  far : RateThreshold m
  common : CommonFar A far
  size : ℝ
  /-- Over every far point of a usable band above the real ray lies a sheet at the mark of the path, with bounded derivatives, and a
  trial runs through it. -/
  sheet : ∀ i sign j z, z ∈ usablePacketBand (A.test i) sign j → 0 < signedHeight sign z → far.Ready (A.test i).path z.re →
    ∃ s : VectorRepresentativeAt (G.atDepth sign j.castSucc) (mark (A.test i).path.freeLog sign j) ((A.test i).input z),
      (∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
        ‖complexVectorJet w ((G.atDepth sign j.castSucc).value s.representative) ((A.test i).input z)‖ ≤ size) ∧
      EquationsClose P J sign j (V.mark (A.test i).path.freeLog sign j)
        ((G.atDepth sign j.castSucc).graphInput s.representative ((A.test i).input z)) ∧
      ∃ a, member a = i ∧ trials.sign a = sign ∧ trials.band a = j ∧ trials.point a = z ∧
        trials.input a = (G.atDepth sign j.castSucc).graphInput s.representative ((A.test i).input z)
  /-- Over the fringe of a band trials of this band run through all points of the segment between the two adjacent sheets. -/
  segment : ∀ i sign (j : Fin m) (h : j.val + 1 < m) z, z ∈ ((A.test i).geometry.room sign j).fringe → far.Ready (A.test i).path z.re →
    ∀ (s : VectorRepresentativeAt (G.atDepth sign j.castSucc) (mark (A.test i).path.freeLog sign j) ((A.test i).input z))
      (s' : VectorRepresentativeAt (G.atDepth sign (⟨j.val + 1, h⟩ : Fin m).castSucc) (mark (A.test i).path.freeLog sign ⟨j.val + 1, h⟩)
        ((A.test i).input z)), ∀ t ∈ Icc (0 : ℝ) 1,
      let x := segmentAt ((G.atDepth sign (⟨j.val + 1, h⟩ : Fin m).castSucc).graphInput s'.representative ((A.test i).input z))
        ((G.atDepth sign j.castSucc).graphInput s.representative ((A.test i).input z)) t
      EquationsClose P J sign ⟨j.val + 1, h⟩ (V.mark (A.test i).path.freeLog sign ⟨j.val + 1, h⟩) x ∧
        ∃ a, member a = i ∧ trials.sign a = sign ∧ trials.band a = j ∧ trials.point a = z ∧ trials.input a = x

/-- What the solved list reads from a graph and its served chart. In one neighbourhood of the ordinary point, for every old request and
every number of derivatives, the carried families of all requests which follow the old one have sheets with one served family of old
trials through them. The old requests are the working requests of the old answers and of the angular laws of the equations. The sheets
solve the equations at the old marks.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,795–855,889–1004`. -/
structure ServesSheets (G : LiftedImplicitGraph S R B) (V : ServedChart S.context) {C' : PacketCore G.Lift F n b} (V' : ServedChart C')
    (branch : Space (n + k) → Space q) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) : Prop where
  rules : GraphRules G
  erased : ∀ φ sign j, G.erase (V'.mark φ sign j) = V.mark φ sign j
  serves : ∀ ρ : ℝ, 0 < ρ → ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
    ∀ (O : PacketRequest m (n + q) k (Fin.append b u)) (N : ℕ), ∃ (side : ℝ) (jets : ℕ), ∀ c : PacketRequest m n k b,
      TrialControls G near O side jets c → ∀ (ι : Type) (A : ControlledPacketTests F b c ι), A.InAngularRooms → V'.carrier.Carries A →
        Nonempty (SheetService G V V'.mark branch J ρ O A N)

/-- The solved scalars have the same germs at the lifts of every evaluation and at the marks of the free paths: on every carried angular
family, at every seed of the solved frame, far out in each band the functions of the band of the frame and of every solved core have
the same germs at the lift of the seed and at the mark of the free path, in both directions.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:95–109,223–241,998–1004`. -/
def SolvedSameGerms {T : Type} {C' : PacketCore T F n b} (V' : ServedChart C') {v : ℕ} (cores : Fin v → PacketCore T F n b) : Prop :=
  ∀ {W : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b W ι), A.InAngularRooms → V'.carrier.Carries A →
    ∀ seed : ∀ i, PacketFlagEvaluation C' (A.test i), ∃ far : RateThreshold m, CommonFar A far ∧
      ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → far.Ready (A.test i).path z.re →
        ∀ K : PacketCore T F n b, (K = C' ∨ ∃ e, K = cores e) →
          SameGerms K sign j ((seed i).lift sign j) (V'.mark (A.test i).path.freeLog sign j) ((A.test i).input z) ∧
          SameGerms K sign j (V'.mark (A.test i).path.freeLog sign j) ((seed i).lift sign j) ((A.test i).input z)

#print axioms ServesSheets

end Hilbert16.CleanRoom.Series
