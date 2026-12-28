import Hilbert16.Blueprint.Controls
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
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.Stage Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- The sheets of a graph over a family of the new variables, with one served family of old trials through all points of the sheets and
through all points of the segments between adjacent sheets over the fringes. The sheets have bounded derivatives. The order of the steps between
adjacent sheets is not asked: the equations pay it.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,95–109,223–241,663–709,795–855,889–1004`. -/
structure WindowSheetService (G : LiftedImplicitGraph S R B) (V : ServedChart S.context) (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift)
    (branch : Space (n + k) → Space q) (J : ComplexSpace q ≃L[ℝ] ComplexSpace q) (ρ : ℝ) (O : PacketRequest m (n + q) k (Fin.append b u))
    {c : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b c ι) (N : ℕ) where
  /-- The indices of the trials, over the members of the family. -/
  Index : Type
  member : Index → ι
  near : Set (ComplexSpace (n + q))
  order : ℕ
  order_large : m + 6 ≤ order
  trials : WindowFrameTrials V.chart near order (A.reindex member)
  box : trials.box ⊆ ball (Blueprint.complexify (Fin.append b u)) ρ
  serving : WindowFrameServing V.chart V.mark V.power O trials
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

/-- The sign and band at which the trial reads its transition. -/
def WindowSheetService.trialOwner {G : LiftedImplicitGraph S R B} {V : ServedChart S.context}
    {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → G.Lift} {branch : Space (n + k) → Space q}
    {J : ComplexSpace q ≃L[ℝ] ComplexSpace q} {ρ : ℝ} {O : PacketRequest m (n + q) k (Fin.append b u)}
    {c : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b c ι} {N : ℕ}
    (X : WindowSheetService G V mark branch J ρ O A N) (i : X.Index) : Bool × Fin m :=
  (X.trials.sign i, X.trials.band i)

#print axioms WindowSheetService

end Hilbert16.CleanRoom.Series
