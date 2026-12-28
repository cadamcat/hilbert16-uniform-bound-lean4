import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.PassiveCut
import Hilbert16.CleanRoom.PassiveEstimates
import Hilbert16.CleanRoom.PassiveListCore
import Hilbert16.CleanRoom.PassiveShadow
import Hilbert16.OrdinaryPacketPackages.Passive.Bounds
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
/-! # Replies of a list under a passive extension

A list request of the extended germ over an old list request has, in a room over the old larger set, a working list
request: its controls are the working controls of the new controls over the old ones in the room, and each member
keeps the demands of the old member with the pulled old words and its own words. Its members are the working requests
of the members in the room. The joint estimates of the old members along the projection of a family lift to the
members along the family, and so does the reply of an answered request: the seeds are projected, the truncations
lifted, the good inputs read through the projection, and the growth constant of a request is that of its push.
A field with the core of an atom of the frame is an atom of the frame, equal to the atom.
Source: `03-separation.tex:78–205`; `04-calculus.tex:34–77,95–134,407–429,1077–1105,1089–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PassiveLaw

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.JointGrowth
open scoped Topology

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k} {b : Space n} {r : Space q}

/-! ### Atoms which are fields -/

/-- A field with the core of an atom of a frame, as an atom of the frame. -/
def fieldAtom {K : PacketCore Tag F n b} (Y : FrameAtom K) (P : RealPacketField Tag F n b) (hP : P.core = Y.core) :
    FrameAtom K where
  core := P.core
  backgroundAtlas_frame :=
    (congrArg (fun c : PacketCore Tag F n b => c.backgroundAtlas) hP).trans Y.backgroundAtlas_frame
  background_frame := (congrArg (fun c : PacketCore Tag F n b => c.background) hP).trans Y.background_frame
  logarithm_frame := (congrArg (fun c : PacketCore Tag F n b => c.logarithm) hP).trans Y.logarithm_frame
  realLift_frame := (congrArg (fun c : PacketCore Tag F n b => c.realLift) hP).trans Y.realLift_frame
  freeDomain_frame := (congrArg (fun c : PacketCore Tag F n b => c.freeDomain) hP).trans Y.freeDomain_frame

theorem frameAtom_ext_core {K : PacketCore Tag F n b} {Y Z : FrameAtom K} (h : Y.core = Z.core) : Y = Z := by
  obtain ⟨c₁, _, _, _, _, _⟩ := Y
  obtain ⟨c₂, _, _, _, _, _⟩ := Z
  change c₁ = c₂ at h
  subst h
  rfl

theorem fieldAtom_eq {K : PacketCore Tag F n b} (Y : FrameAtom K) (P : RealPacketField Tag F n b)
    (hP : P.core = Y.core) : fieldAtom Y P hP = Y :=
  frameAtom_ext_core hP

/-! ### Working list requests -/

section Requests

variable {v : ℕ}

/-- The working list request of a list request of the extended germ over an old one, in a room. -/
def passiveListRequest (N : ListRequest m (n + q) k v (Fin.append b r)) (W : ListRequest m n k v b)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) : ListRequest m (n + q) k v (Fin.append b r) :=
  ⟨roomRequest r N.controls W.controls O, fun e => passiveWorkingRequest r (N.member e) (W.member e)⟩

theorem passiveListRequest_member (N : ListRequest m (n + q) k v (Fin.append b r)) (W : ListRequest m n k v b)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) (e : Fin v) :
    (passiveListRequest N W O).member e = roomRequest r (N.member e) (W.member e) O := rfl

theorem passiveListRequest_select {u : ℕ} (N : ListRequest m (n + q) k v (Fin.append b r)) (W : ListRequest m n k v b)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) (index : Fin u → Fin v) :
    (passiveListRequest N W O).select index = passiveListRequest (N.select index) (W.select index) O := rfl

variable {N : ListRequest m (n + q) k v (Fin.append b r)} {W : ListRequest m n k v b}
  {O : OrdinaryRoom (n + q) (Fin.append b r)} {ι : Type}

/-- A family of the working controls at the demands of one member. -/
abbrev memberFamily (A : ControlledPacketTests F (Fin.append b r) (roomRequest r N.controls W.controls O) ι)
    (e : Fin v) : ControlledPacketTests F (Fin.append b r) (roomRequest r (N.member e) (W.member e) O) ι :=
  A.withItems (passiveWorkingRequest r (N.member e) (W.member e))

/-- A room over the old controls lies over the old larger set of every member. -/
theorem RoomOver.member (hO : RoomOver O W.controls) (e : Fin v) : RoomOver O (W.member e) := hO

theorem cutPush_withItems (hO : RoomOver O W.controls)
    (A : ControlledPacketTests F (Fin.append b r) (roomRequest r N.controls W.controls O) ι) (e : Fin v) :
    (cutPushFamily hO A).withItems (W.items e) =
      cutPushFamily (R := N.member e) (W := W.member e) hO (memberFamily A e) := rfl

end Requests

/-! ### Joint estimates and replies -/

section Own

variable {C : RealPacketField Tag F n b} {v : ℕ} {Y : Fin v → FrameAtom C.core} {P : Fin v → RealPacketField Tag F n b}
  {hP : ∀ e, (P e).core = (Y e).core} {N : ListRequest m (n + q) k v (Fin.append b r)} {W : ListRequest m n k v b}
  {O : OrdinaryRoom (n + q) (Fin.append b r)} {ι : Type}
  {A : ControlledPacketTests F (Fin.append b r) (roomRequest r N.controls W.controls O) ι}

/-- Joint estimates of the old members along the projected family lift to the members along the family.
Source: `03-separation.tex:91–205`; `04-calculus.tex:46–77,95–127,407–429,1089–1144`. -/
def passiveOwnEstimates (hO : RoomOver O W.controls)
    (hW : ∀ e, WordsOver (N.member e) (W.member e))
    (J : OwnEstimates W (cutPushFamily hO A) (fun e => fieldAtom (Y e) (P e) (hP e))) :
    OwnEstimates (passiveListRequest N W O) A (fun e => passiveFrameAtom (fieldAtom (Y e) (P e) (hP e)) (P e) rfl q r) where
  evaluation e i := liftEvaluation (P := P e) (R := N.member e) (hO.member e) (J.evaluation e i)
  bounds e := liftDifferentiatedBounds (hO.member e) (hW e) (memberFamily A e) (J.evaluation e) (J.bounds e)
  threshold := J.threshold
  threshold_expressions := J.threshold_expressions
  bounds_ready e i u h := J.bounds_ready e i u h
  bounds_rates e := J.bounds_rates e
  joinWeight := J.joinWeight
  joinWeight_nonnegative := J.joinWeight_nonnegative
  join_room e src j hj := by
    let L := libraryLift (hO.member e) (hW e) (memberFamily A e)
    let s := toLibraryIndex (hO.member e) (hW e) (memberFamily A e) (J.evaluation e) src
    let sOld := passiveOldIndex L (J.evaluation e) (J.bounds e).toUniformPacketBounds s
    have hjoin : s.term.mechanism.joinIndex = sOld.term.mechanism.joinIndex :=
      lossLift_joinIndex_eq L (J.evaluation e) (J.bounds e).toUniformPacketBounds s
    have hprec : s.term.precision = sOld.term.precision :=
      lossLift_term_precision L (J.evaluation e) (J.bounds e).toUniformPacketBounds s
    have hlow : s.term.costLower = sOld.term.costLower :=
      lossLift_term_costLower L (J.evaluation e) (J.bounds e).toUniformPacketBounds s
    have key := J.join_room e sOld j (hjoin.symm.trans hj)
    change _ ≤ (J.bounds e).joinReserve * (s.term.precision * s.term.costLower)
    rw [hprec, hlow]
    exact key
  own_losses e := passiveOwnLosses (hO.member e) (hW e) (memberFamily A e) (J.evaluation e) (J.bounds e) (J.own_losses e)
  cross_losses ε hε := by
    obtain ⟨c, H, hc, hfar, hcross⟩ := J.cross_losses ε hε
    refine ⟨c, H, hc, hfar, fun e e' src => ?_⟩
    let L' := libraryLift (hO.member e') (hW e') (memberFamily A e')
    let s := toLibraryIndex (hO.member e') (hW e') (memberFamily A e') (J.evaluation e') src
    let sOld := passiveOldIndex L' (J.evaluation e') (J.bounds e').toUniformPacketBounds s
    have hjoin : s.term.mechanism.joinIndex = sOld.term.mechanism.joinIndex :=
      lossLift_joinIndex_eq L' (J.evaluation e') (J.bounds e').toUniformPacketBounds s
    have hact : ∀ {z}, z ∈ s.active → z ∈ sOld.active := fun hz =>
      lossLift_mem_old_active L' (J.evaluation e') (J.bounds e').toUniformPacketBounds s hz
    have h := hcross e e' sOld
    refine ⟨fun hnone z hz hready => ?_, fun j hj z hz hready => ?_⟩
    · have hcost : s.term.cost z = sOld.term.cost z :=
        lossLift_term_cost L' (J.evaluation e') (J.bounds e').toUniformPacketBounds s z
      have hf := h.1 (hjoin.symm.trans hnone) z (hact hz) hready
      have hc : src.term.cost z = sOld.term.cost z := hcost
      rw [hc]
      exact passiveLossFactors (hO.member e) (hW e) (memberFamily A e) (J.evaluation e) (J.bounds e) hf
    · exact passiveJoinLossFactors (hO.member e) (hW e) (memberFamily A e) (J.evaluation e) (J.bounds e)
        (h.2 j (hjoin.symm.trans hj) z (hact hz) hready)
  safe_columns i a hstart hready := by
    obtain ⟨u, hu, hsafe⟩ := J.safe_columns i a hstart hready
    exact ⟨u, hu, fun e => passiveSafeColumn (T := (memberFamily A e).test i) (hO.member e) (hW e) (hsafe e)⟩
  cutoff_sources e src := by
    let L := libraryLift (hO.member e) (hW e) (memberFamily A e)
    let s := toLibraryIndex (hO.member e) (hW e) (memberFamily A e) (J.evaluation e) src
    let sOld := passiveOldIndex L (J.evaluation e) (J.bounds e).toUniformPacketBounds s
    have hjoin : s.term.mechanism.joinIndex = sOld.term.mechanism.joinIndex :=
      lossLift_joinIndex_eq L (J.evaluation e) (J.bounds e).toUniformPacketBounds s
    exact hjoin.trans (J.cutoff_sources e sOld)
  cutoff_control e := by
    obtain ⟨κ, c, hκ, hc, cutoff⟩ := J.cutoff_control e
    exact ⟨κ, c, hκ, hc, fun i sign j z V below ready scales entering =>
      passiveLossFactors (hO.member e) (hW e) (memberFamily A e) (J.evaluation e) (J.bounds e)
        (cutoff i sign j z V below ready scales entering)⟩

/-- The reply of an answered request lifts: the seeds are projected, the truncations lifted, the good inputs are read
through the projection, and the growth constant of a request is that of its push.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–77,95–134,407–429,1077–1105,1089–1144`. -/
theorem passiveListReply (hO : RoomOver O W.controls)
    (hW : ∀ e, WordsOver (N.member e) (W.member e))
    (cuts : ∀ e, WorkingCuts (P e).core (W.member e))
    (seed : ∀ e i, PacketFlagEvaluation (passiveCore (P e) q r) ((memberFamily A e).test i))
    (G : Fin v → PacketRequest m n k b → ℝ) (shape : ∀ e P P', P.SameGrowthShape P' → G e P = G e P')
    (Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k)))
    (h : ListReply W (cutPushFamily hO A) (fun e => fieldAtom (Y e) (P e) (hP e)) cuts
      (fun e i => cutPushFlagEvaluation (P := P e) (T := (memberFamily A e).test i) (hO.member e) (seed e i)) G Good) :
    ListReply (passiveListRequest N W O) A (fun e => passiveFrameAtom (fieldAtom (Y e) (P e) (hP e)) (P e) rfl q r)
      (fun e => passiveCuts (R := N.member e) (O := O) (cuts e)) seed (fun e Q => G e (passivePushRequest r Q))
      (fun lift o => passiveInputProjection (𝕜 := ℝ) n q k ⁻¹' Good lift o) := by
  obtain ⟨J, lifts, cutoffs, truncations, backgroundTruncations, growth, far, common, ready, columns⟩ := h
  refine ⟨passiveOwnEstimates hO hW J, fun e i => lifts e i, ?_, ?_, ?_, ?_, far, common, ready, ?_⟩
  · intro e i c word z hz hz'
    exact lifted_jet_eq (cutPushTest_input (hO.member e) ((memberFamily A e).test i)) ((J.evaluation e i).cutoff c)
      ((seed e i).cutoff c) hz' (fun v => cutoffs e i c v z hz hz') word
  · intro e t ht
    exact congrArg (passiveTruncation r) (truncations e t ht)
  · intro e l sign j t ht matchAt
    exact congrArg (passiveTruncation r) (backgroundTruncations e l sign j t ht matchAt)
  · intro e Q hQ
    have hG := growth e (growthRequest Q (W.member e)) (growthRequest_refines (hW e) hQ)
    rw [shape e _ _ (growthRequest_shape Q (W.member e))] at hG
    exact passiveLabelGrowth (hO.member e) (hW e) (memberFamily A e) (J.evaluation e) hG
  · intro e i u start target good
    refine passiveSafeColumn (T := (memberFamily A e).test i) (hO.member e) (hW e)
      (columns e i u start target ⟨?_, fun j hj active v hv window => ?_⟩)
    · change packetRealSourcePath (cutPushTest hO (A.test i)) u ∈ Good (seed e i).lift none
      rw [← source_cutPush hO (T := A.test i) u]
      exact good.column
    · change packetRealSourcePath (cutPushTest hO (A.test i)) v ∈ Good (seed e i).lift (some j)
      rw [← source_cutPush hO (T := A.test i) v]
      exact good.window j hj active v hv window

end Own

#print axioms fieldAtom_eq
#print axioms passiveOwnEstimates
#print axioms passiveListReply

end Hilbert16.CleanRoom.PassiveLaw
