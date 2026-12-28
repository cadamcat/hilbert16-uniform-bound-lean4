import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineReply
import Hilbert16.CleanRoom.AffineRetype
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawAffineForward
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Evaluation
import Hilbert16.OrdinaryPacketPackages.Affine.Growth
import Hilbert16.OrdinaryPacketPackages.Affine.Inverse
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Push
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
import Hilbert16.OrdinaryPacketPackages.Affine.Responses
import Hilbert16.OrdinaryPacketPackages.Affine.Tests
/-! # Affine passage of the short column windows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.AffineListed

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n} (L : Space n ≃L[ℝ] Space n)

private theorem listReplyWithin_of_eq {precision : ℝ} {v : ℕ} {W : ListRequest m n k v c} {ι : Type} {K : PacketCore Tag F n c}
    {Ys : Fin v → FrameAtom K} {X Y : ControlledPacketTests F c W.controls ι} (h : X = Y)
    {cuts : ∀ e, WorkingCuts (Ys e).core (W.member e)}
    {seedX : ∀ e i, PacketFlagEvaluation (Ys e).core ((X.withItems (W.items e)).test i)}
    {seedY : ∀ e i, PacketFlagEvaluation (Ys e).core ((Y.withItems (W.items e)).test i)}
    (hs : ∀ e i, HEq (seedX e i) (seedY e i)) {G : Fin v → PacketRequest m n k c → ℝ}
    {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))} {width : ℝ} :
    (∃ J : OwnEstimates W X Ys, (∀ e, precision ≤ (J.bounds e).sourcePrecision) ∧
      ListReplyWithinAt W X Ys cuts seedX G Good width J) →
    ∃ J : OwnEstimates W Y Ys, (∀ e, precision ≤ (J.bounds e).sourcePrecision) ∧
      ListReplyWithinAt W Y Ys cuts seedY G Good width J := by
  subst h
  have : seedX = seedY := funext fun e => funext fun i => eq_of_heq (hs e i)
  subst this
  exact id

section Reply

variable {v : ℕ} {C : PacketCore Tag F n b} {W : ListRequest m n k v b} {ι : Type}
  {A : ControlledPacketTests F c (pullRequest b c L W.controls) ι} {Ys : Fin v → FrameAtom C}

set_option maxHeartbeats 1000000 in
/-- Affine pullback preserves the source precision of the chosen
estimates on the same short column windows.
Source: `03-separation.tex:149–172`; `04-calculus.tex:42–64,95–127,223–241`. -/
theorem pull_listReplyWithin_precision {cuts : ∀ e, WorkingCuts (Ys e).core (W.member e)}
    (seed : ∀ e i, PacketFlagEvaluation (affineCore b c L (Ys e).core)
      ((A.withItems (pullRequest b c L (W.items e))).test i))
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    {width precision : ℝ} {J : OwnEstimates W (pushControlled b c L A) Ys}
    (paid : ∀ e, precision ≤ (J.bounds e).sourcePrecision)
    (h : ListReplyWithinAt W (pushControlled b c L A) Ys cuts
      (fun e i => Hilbert16.OrdinaryPacketPackages.pushFlagEvaluation b c L (W := W.member e)
        (T := (A.withItems (pullRequest b c L (W.items e))).test i) (seed e i)) G Good width J) :
    ∃ K : OwnEstimates (pullList (c := c) L W) A (fun e => affineFrameAtom L (Ys e)),
      (∀ e, precision ≤ (K.bounds e).sourcePrecision) ∧
      ListReplyWithinAt (pullList (c := c) L W) A (fun e => affineFrameAtom L (Ys e)) (fun e => affineCuts L (cuts e)) seed
      (fun e S => pulledGrowth c L S (G e (pushRequest b c L S)))
      (fun lift o => affinePacketInput k b c L ⁻¹' Good lift o) width K := by
  have htest : ∀ e i, ((roundFamily L A).withItems (pullRequest b c L (W.items e))).test i =
      (A.withItems (pullRequest b c L (W.items e))).test i := fun e i => by rw [roundFamily_eq]
  let seedR : ∀ e i, PacketFlagEvaluation (affineCore b c L (Ys e).core)
      (((roundFamily L A).withItems (pullRequest b c L (W.items e))).test i) := fun e i =>
    cast (congrArg (PacketFlagEvaluation (affineCore b c L (Ys e).core)) (htest e i)).symm (seed e i)
  have hseed : ∀ e i, HEq (seedR e i) (seed e i) := fun e i => cast_heq _ _
  refine listReplyWithin_of_eq (roundFamily_eq L A) hseed ?_
  obtain ⟨hlift, hcut, htr, hbtr, hgrowth, far, hfar, hready, hcol⟩ := h
  have floorReady : ∀ i (z : ℂ), ForwardTarget (roundFamily L A)
      (withLogFloor far (logFloor (pushControlled b c L A))) i z →
      ForwardTarget (pushControlled b c L A) far i z := fun i z hz => ⟨hz.1, hz.2.1, (withLogFloor_ready hz.2.2).1⟩
  refine ⟨pullOwnEstimates L J, fun e => paid e, ?_, ?_, ?_, ?_, ?_, withLogFloor far (logFloor (pushControlled b c L A)),
    commonFar_withLogFloor hfar _, ?_, ?_⟩
  · intro e i
    exact (hlift e i).trans (flag_lift_of_heq (htest e i) (hseed e i)).symm
  · intro e i r word z hz hz'
    have hdom : z ∈ (seed e i).cutoffDomain r := by
      rw [← flag_cutoffDomain_of_heq (htest e i) (hseed e i)]
      exact hz'
    refine Eq.trans ?_ (congrFun (congrFun (flag_cutoff_jet_of_heq (htest e i) (hseed e i) r).symm word) z)
    change expandJet L ((J.evaluation e i).cutoff r).jet word z = _
    rw [expandJet_congr L (fun w => hcut e i r w z hz hdom) word]
    exact expandJet_expandJet_symm L _ word z
  · intro e t ht
    exact congrArg (affineTruncation (c := c) L) (htr e t ht)
  · intro e l sign j t ht matchAt
    exact congrArg (affineTruncation (c := c) L) (hbtr e l sign j t ht matchAt)
  · intro e Q hQ
    exact retypeLabelGrowth L (pullLabelGrowth b c L
      (hgrowth e (pushRequest b c L Q) ((pushRequest_refines hQ).trans (push_pull_refines (W.member e)))))
  · intro i z hz
    have base := hready i z (floorReady i z hz)
    intro comparison hc
    rcases List.mem_append.mp hc with left | right
    · exact base comparison left
    · exact hz.2.2 comparison (List.mem_append_right _ right)
  · intro e i u start target good
    refine pull_safeColumn L (J.bounds e) i u (hcol e i u start (floorReady i u target)
      ⟨?_, fun j hj active v hv window => ?_⟩)
    · have hgood := good.column
      change affinePacketInput k b c L (packetRealSourcePath (pullPacketTest b c L (pushPacketTest b c L (A.test i)))
        u) ∈ Good (seedR e i).lift none at hgood
      rw [affine_sourcePath, flag_lift_of_heq (htest e i) (hseed e i)] at hgood
      exact hgood
    · have hgood := good.window j hj active v hv window
      change affinePacketInput k b c L (packetRealSourcePath (pullPacketTest b c L (pushPacketTest b c L (A.test i)))
        v) ∈ Good (seedR e i).lift (some j) at hgood
      rw [affine_sourcePath, flag_lift_of_heq (htest e i) (hseed e i)] at hgood
      exact hgood

set_option maxHeartbeats 1000000 in
/-- Carry the safe columns of the selected affine reply at their given
window width, with the old and new families sharing the window times.
Source: `03-separation.tex:149–172`; `04-calculus.tex:42–64,95–127,223–241`. -/
theorem pull_listReplyWithin {cuts : ∀ e, WorkingCuts (Ys e).core (W.member e)}
    (seed : ∀ e i, PacketFlagEvaluation (affineCore b c L (Ys e).core)
      ((A.withItems (pullRequest b c L (W.items e))).test i))
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    {width : ℝ} (h : ListReplyWithin W (pushControlled b c L A) Ys cuts
      (fun e i => Hilbert16.OrdinaryPacketPackages.pushFlagEvaluation b c L (W := W.member e)
        (T := (A.withItems (pullRequest b c L (W.items e))).test i) (seed e i)) G Good width) :
    ListReplyWithin (pullList (c := c) L W) A (fun e => affineFrameAtom L (Ys e)) (fun e => affineCuts L (cuts e)) seed
      (fun e S => pulledGrowth c L S (G e (pushRequest b c L S)))
      (fun lift o => affinePacketInput k b c L ⁻¹' Good lift o) width := by
  obtain ⟨J, reply⟩ := h
  obtain ⟨K, _, pulled⟩ := pull_listReplyWithin_precision L seed
    (J := J) (precision := 0) (fun e => (J.bounds e).sourcePrecision_positive.le) reply
  exact ⟨K, pulled⟩

end Reply

#print axioms pull_listReplyWithin_precision
#print axioms pull_listReplyWithin

end Hilbert16.CleanRoom.AffineListed
