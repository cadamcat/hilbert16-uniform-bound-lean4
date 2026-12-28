import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LayoutSlots
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootOutput
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SmallerScale
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AlignedLowerCalibration
import Hilbert16.CleanRoom.Tools.AlignedLowerThicknessFamily
import Hilbert16.CleanRoom.Tools.CompositeControlledProfile
import Hilbert16.CleanRoom.Tools.CompositeMeasuredPowers
import Hilbert16.CleanRoom.Tools.FixedProfileBoundaries
import Hilbert16.CleanRoom.Tools.FixedThicknessCorrection
import Hilbert16.CleanRoom.Tools.InverseTangentRoom
import Hilbert16.CleanRoom.Tools.MatchedHigherThicknessPrefix
import Hilbert16.CleanRoom.Tools.MatchedThicknessMember
import Hilbert16.CleanRoom.Tools.MeasuredThicknessSuffix
import Hilbert16.CleanRoom.Tools.PrefixWidthTransfer
import Hilbert16.CleanRoom.Tools.ThicknessOrdinaryReadings
/-! # The common family of matched higher-order thicknesses

From the fixed lower family and the common geometry, preassign the
lifted profile, all trial powers and the measured composite profile.
Only after those choices increase the finite lower accuracy to pay
the fixed losses of the final member. Source:
`05-elimination.tex:636–685,870–909,931–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination LiftRequest
open scoped Topology

variable {T : Type} {m n k e pw tolerance order base : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Y I V J K U : Endpoint source} {center : ActiveCenter source}
  {centers : List (ActiveCenter source)} {rest : CenterRequests centers}
  {B : Segment X I V} {A₀ : Segment X X Y} {G : Segment X J K}
  {i : Fin (X.d+1)} {refs : Fin center.count ↪ Fin (I.n+I.k)}
  {plan : List (PendingStep I.m I.k)} {p : Retention I J} {t : ℕ → ℕ} {w : StageWidth J}
  {q : Retention center.augmented U} {s : ℕ → ℕ} {u : StageWidth U}
  {fixed : PrefixData U} {data : PrefixData J}

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The order of all power choices is preserved by the actual
whole-history assembly. The higher request chooses its lower
precision only after the two profiles and trial powers are fixed. -/
theorem MatchedThicknessPrefix.coarse_family (calculus : Packages.FormulaPacketClosure source)
    (matched : MatchedThicknessPrefix B A₀ G p t w data refs pw)
    (E : ℕ → Endpoint source) (C : ∀ a, Segment center.physical U (E a))
    (L : ∀ a, Layout (C a) e center.count) (R : ∀ a, LiftRequest Y K (L a))
    (geometry : ∀ a, MatchedThicknessLift (R a) matched i u plan tolerance)
    (lowerReg : u.Regular U) (lowerAligned : center.augmented.AnchorsKept center.completed center.block.earlier)
    (lowerStart : q.Starts s)
    (largeBase : max 1 (fixed.powers 0).availableSource < 2*(4*base))
    (lower : ∀ a, (MeasuredMember center.slot center.block center.pending center.references q s u
       ((tolerance+3)*(2*center.multiple)) (max order 2+1) (2*(4*(a+base))) fixed (C a) (L a) ∧
      NestedReplay rest ((tolerance+3)*(2*center.multiple)) (max order 2+1) (2*(4*(a+base))) (C a) u center.block.changes.length))
    (sameMode : ∀ a, (R a).mode=(R 0).mode)
    (sameWidth : ∀ a, (R a).width=(R 0).width)
    (sameRetention : ∀ a, (R a).retention=(R 0).retention)
    (one : 1≤order) :
    ∃ (D : PrefixData J) (family : CenterRequests (center :: centers)), ∀ accuracy : ℕ,
      Reached source fun Z => ∃ (Q : Segment X J Z) (M : Layout Q e center.count),
        CoarseMember i B plan family refs p t w tolerance order accuracy D Q M := by
  let accuracies (a : ℕ) := 2*(4*(a+base))
  have large (a : ℕ) : max 1 (fixed.powers 0).availableSource < accuracies a := by
    dsimp [accuracies]; omega
  have exo (a : ℕ) : (L a).ExogenousAnchorsKept := by
    obtain ⟨_,_,_,_,_,_,_,h,_⟩ := (lower a).1
    exact h
  have thick : (R 0).mode.fresh=1 := by
    obtain ⟨_,_,_,_,mode,_⟩ := (geometry 0).mode
    rw [mode]; rfl
  have calibrated (a : ℕ) : (R a).Calibrated := by
    obtain ⟨_,_,_,_,mode,_⟩ := (geometry a).mode
    exact ((R a).calibrated_of_aligned_lower calculus lowerReg lowerAligned lowerStart (lower a).1 (exo a)
      (large a) (geometry a).centerWidth mode (geometry a).small).1
  obtain ⟨profile,N,trial,margin,_,produce⟩ := fixed_family_of_aligned_lower_with_orders calculus E C L R accuracies large
    lowerReg lowerAligned lowerStart lower exo (fun a => (geometry a).centerWidth) thick sameMode sameWidth sameRetention calibrated
  let request : CenterRequest center := ⟨U,q,s,lowerStart,u,lowerReg,(tolerance+3)*(2*center.multiple),max order 2+1,
      fixed.weakenWidth 2,K,profile,N,trial⟩
  let D := (G.compositeSchema data profile matched.dimension).withBoundaryPowers
    (Layout.compositeMeasuredPowers (measuredSuffixPowers fixed profile N) 4 order)
  refine ⟨D,.cons request rest,fun accuracy => ?_⟩
  let old := (fixed.weakenWidth 2).powers fixed.shape.length
  let new := profile.powers profile.shape.length
  let a := accuracy+old.tangentSource+old.record 1+old.inverseDerivative 1+new.inverseDerivative 1+pw+1
  let precision := a+base
  have replay : old.tangentSource<2*(4*precision) := by dsimp [precision,a]; omega
  have loss : 4*accuracy+old.record 1+old.inverseDerivative 1+new.inverseDerivative 1≤4*precision := by
    dsimp [precision,a]; omega
  have big : pw<precision := by dsimp [precision,a]; omega
  have enough : accuracy≤precision := by dsimp [precision,a]; omega
  apply Reached.elim (produce a (2*(4*precision)) (2*(4*precision)) 1 le_rfl)
  intro Z hZ
  obtain ⟨S,M,member,read,recs,exos,saved,records,extras⟩ := hZ
  exact matched.selected_member calculus (geometry a) lowerReg lowerAligned lowerStart (lower a) (large a)
    replay loss one big enough member read recs exos records extras saved margin

#print axioms MatchedThicknessPrefix.coarse_family

end Hilbert16.CleanRoom
