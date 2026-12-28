import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawGrowth
import Hilbert16.CleanRoom.Tools.JointLawSampleLocalRawDomains
import Hilbert16.FramePolynomial.Pending.FrameEstimatesOverlay
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Consumers of joint laws with planned growth -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b} {ι : Type}
  {T : ControlledPacketTests F b W ι} {Y : Fin s → FrameAtom C}

/-- At the requested overlay the entire growth function in the frame
estimates can be taken to be the data's fixed growth function. -/
theorem frame_on_overlay {seed : ∀ e i, PacketEvaluation (Y e).core (T.test i)}
    (J : FrameEstimates T s Y seed (fun _ _ _ _ => True))
    (hR : R.Refines W) (G : Fin s → PacketRequest m n k b → ℝ)
    (growth : GrowthOn R G J.evaluation) :
    let T' := T.weaken (PacketRequest.frameOverlay_refines_right hR) rfl
    ∃ (seed' : ∀ e i, PacketEvaluation (Y e).core (T'.test i))
      (J' : FrameEstimates T' s Y seed' (fun _ _ _ _ => True)),
      J'.growthBound = G ∧ J'.crossJoinWeight = J.crossJoinWeight ∧
      ∀ e i sign j, (J'.evaluation e i).lift sign j = (J.evaluation e i).lift sign j := by
  classical
  intro T'
  let self : W.Refines W := W.refines_refl
  have eqFrame (U : ControlledPacketTests F b W ι) (eq : U = T) :
      ∃ (start : ∀ e i, PacketEvaluation (Y e).core (U.test i))
        (B : FrameEstimates U s Y start (fun _ _ _ _ => True)),
        GrowthOn R G B.evaluation ∧ B.crossJoinWeight = J.crossJoinWeight ∧
        ∀ e i sign j, (B.evaluation e i).lift sign j = (J.evaluation e i).lift sign j := by
    subst U
    exact ⟨seed, J, growth, rfl, fun _ _ _ _ => rfl⟩
  let U := T.weaken (PacketRequest.frameOverlay_refines_right self) rfl
  have eq : U = T := family_self T
  obtain ⟨start, B, hB, hweight, hlift⟩ := eqFrame U eq
  let planned : FrameEstimates U s Y start (fun _ _ _ _ => True) :=
    { B with
      growthBound := fun e L => if L.Refines (R.frameOverlay W) then G e L else B.growthBound e L
      growth := by
        intro e L h
        by_cases inside : L.Refines (R.frameOverlay W)
        · rw [ite_eq_left inside]
          exact hB e L inside
        · rw [ite_eq_right inside]
          exact B.growth e L h }
  obtain ⟨B', constants, evaluations, _, weights, _⟩ :=
    FrameEstimates.overlay_mono_output T self hR planned
  let result : FrameEstimates T' s Y
      (fun e i => (start e i).weaken (PacketRequest.frameOverlay_mono_left W hR))
      (fun _ _ _ _ => True) :=
    { B' with
      growthBound := G
      growth := by
        intro e L h
        have current := B'.growth e L h
        rw [constants e] at current
        simpa [planned, h] using current }
  refine ⟨_, result, rfl, weights.trans hweight, ?_⟩
  intro e i sign j
  change (B'.evaluation e i).lift sign j = _
  rw [evaluations e i]
  exact hlift e i sign j

export Stage (cuttable)
export Calculation (Done)
export Hilbert16.CleanRoom (Result)
theorem ordinary_store {d : ℕ} {Y : Fin (d + 1) → RealPacketField Tag F n b} {A : PacketRegimeWitness (Y 0).core}
    {v : Space (n + k) → ℝ} {Q : RealPacketField Tag F n b} (h : Result (fun i => (Y i).core) A v Q) :
    Stage.cuttable (Fin.snoc Y Q : Fin (d + 1 + 1) → RealPacketField Tag F n b) Q.core.ordinaryDomain Q.core.freeDomain := by
  obtain ⟨_, ⟨inside, list⟩, _⟩ := h
  have own : Inside Q.core Q.core.ordinaryDomain Q.core.freeDomain :=
    ⟨Q.core.ordinaryDomain_open, Q.core.ordinary_contains, Q.core.freeDomain_open, fun _ h => (Q.core.real_domain_product _).mpr h⟩
  have old (i : Fin (d + 1)) : ((Fin.snoc Y Q : Fin (d + 1 + 1) → RealPacketField Tag F n b) i.castSucc).core = (Y i).core := by
    rw [Fin.snoc_castSucc]
  have new : ((Fin.snoc Y Q : Fin (d + 1 + 1) → RealPacketField Tag F n b) (Fin.last (d + 1))).core = Q.core := by
    rw [Fin.snoc_last]
  have all : ∀ i, Inside ((Fin.snoc Y Q : Fin (d + 1 + 1) → RealPacketField Tag F n b) i).core Q.core.ordinaryDomain
      Q.core.freeDomain := by
    intro i
    induction i using Fin.lastCases with
    | last => rw [new]; exact own
    | cast i => rw [old]; exact inside i
  refine ⟨all, ?_⟩
  have context : recut ((Fin.snoc Y Q : Fin (d + 1 + 1) → RealPacketField Tag F n b) 0).core Q.core.ordinaryDomain
      Q.core.freeDomain (all 0) = recut (Y 0).core Q.core.ordinaryDomain Q.core.freeDomain (inside 0) :=
    recut_congr (old 0) (all 0)
  rw [context]
  refine (congrArg (Recorded _) (funext fun i => ?_)).mp list
  induction i using Fin.lastCases with
  | last => rw [Fin.snoc_last, recut_congr new (all _), recut_self]
  | cast i => rw [Fin.snoc_castSucc, recut_congr (old i) (all _)]

theorem admitted {C : PacketCore Tag F n b} {Y : Fin s → FrameAtom C} (D : ∀ e, PacketData (Y e).core)
    {W : PacketRequest m n k b} {Q : Fin s → PacketRequest m n k b} (fits : ∀ e, ((D e).plan (Q e)).working.Refines W)
    (taylor : ∀ e, ((D e).plan (Q e)).working.taylorOrder = W.taylorOrder) {ι : Type} (A : ControlledPacketTests F b W ι)
    (seed : ∀ e i, PacketFlagEvaluation (Y e).core (A.test i)) (e : Fin s)
    (admission : (D e).Admits (Q e) (A.weaken (fits e) (taylor e))) :
    (D e).familyRooms (Q e) ι (A.weaken (fits e) (taylor e)) :=
  (D e).familyRooms_angular (Q e) ι _ admission (fun i => JointGrowth.weakenFlag (seed e i) (fits e))

#print axioms ordinary_store
#print axioms admitted

#print axioms frame_on_overlay

end Hilbert16.CleanRoom.JointGrowth
