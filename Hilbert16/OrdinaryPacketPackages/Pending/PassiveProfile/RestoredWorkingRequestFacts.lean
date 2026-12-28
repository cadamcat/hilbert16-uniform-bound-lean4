import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Rooms
import Hilbert16.OrdinaryPacketPackages.Passive.Words
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveRequestFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveWordFacts
set_option autoImplicit false
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages
open Hilbert16.Blueprint

/-- Pulled derivative words grow when the old word set grows. -/
private theorem passivePullWords_mono {n q k : ℕ}
    {S S' : Finset (List (ComplexDerivativeSlot (n + k)))} (h : S ⊆ S') :
    passivePullWords (q := q) S ⊆ passivePullWords (q := q) S' := by
  intro w hw
  rw [(passiveWordFacts n q k).2.2.1 S w] at hw
  rw [(passiveWordFacts n q k).2.2.1 S' w]
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨v, h hv, rfl⟩

/-- Cutting against a smaller old room keeps the new room and its slack, so both
working sets shrink. -/
private theorem passiveWorkingRoom_antitone {n q : ℕ} {b : Space n} (r : Space q)
    (O : OrdinaryRoom (n + q) (Fin.append b r)) {W W' : OrdinaryRoom n b}
    (hSmaller : W'.smaller ⊆ W.smaller) (hLarger : W'.larger ⊆ W.larger) :
    (passiveWorkingRoom r O W').smaller ⊆ (passiveWorkingRoom r O W).smaller ∧
      (passiveWorkingRoom r O W').larger ⊆ (passiveWorkingRoom r O W).larger := by
  constructor
  · intro x hx
    simp only [passiveWorkingRoom, roomOfFacts, passiveWorkingSmaller, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.1, hSmaller hx.2.1, hx.2.2⟩
  · intro x hx
    simp only [passiveWorkingRoom, roomOfFacts, passiveWorkingLarger, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨hx.1, hLarger hx.2.1, hx.2.2⟩

/-- Restoring the original outer room before the working construction
retains its passive slack and the full later derivative words.
Source: 03-separation.tex:91–112,1211–1287;04-calculus.tex:34–77,1089–1144. -/
/- The source normalized join has the later full controls and pushed words.
Its refinement to W' and the original push refinement give the restored
push refinement. The working room uses the original R₀ slack, and W'.larger
is inside W.larger; the given room equality identifies the full later room.
The remaining refinement and later-extension fields are copied metadata. -/
theorem passiveRestoredWorkingRequest_facts
    {m n q k : ℕ} {b : Space n} (r : Space q)
    (R₀ : PacketRequest m (n + q) k (Fin.append b r))
    (W : PacketRequest m n k b)
    (refines : (passivePushRequest r R₀).Refines W)
    (R' : PacketRequest m (n + q) k (Fin.append b r))
    (later : LaterRequestExtension (passiveWorkingRequest r R₀ W) R')
    (room : R'.ordinary = (passiveWorkingRequest r R₀ W).ordinary)
    (epsilon : ℝ) (positive : 0 < epsilon)
    (W' : PacketRequest m n k b) (sourceLater : LaterRequestExtension W W')
    (sourceRefines :
      ((passiveJoinRequest r W R' epsilon positive).withRoom W.ordinary).Refines W') :
    let R'' := passiveWorkingRequest r (R'.withRoom R₀.ordinary) W'
    (passivePushRequest r (R'.withRoom R₀.ordinary)).Refines W' ∧
      R'.Refines R'' ∧ LaterRequestExtension (passiveWorkingRequest r R₀ W) R'' ∧
      R''.retainedJoins = W'.retainedJoins ∧ R''.backstep = W'.backstep ∧
      R''.collarWindowConstant = W'.collarWindowConstant := by
  suffices
      (passivePushRequest r (R'.withRoom R₀.ordinary)).Refines W' ∧
      R'.Refines (passiveWorkingRequest r (R'.withRoom R₀.ordinary) W') ∧
      LaterRequestExtension (passiveWorkingRequest r R₀ W)
        (passiveWorkingRequest r (R'.withRoom R₀.ordinary) W') ∧
      (passiveWorkingRequest r (R'.withRoom R₀.ordinary) W').retainedJoins = W'.retainedJoins ∧
      (passiveWorkingRequest r (R'.withRoom R₀.ordinary) W').backstep = W'.backstep ∧
      (passiveWorkingRequest r (R'.withRoom R₀.ordinary) W').collarWindowConstant =
        W'.collarWindowConstant by
    exact this
  rcases refines with ⟨_, _, _, _, _, _, _, _, _, _, _, hPushSmall, hPushLarge, _⟩
  rcases sourceRefines with
    ⟨jLabels, jJoins, jDerivs, jUses, jWeight, jEps, jTrans, jNorms, jJet, jTaylor, jBack,
      jSmall, jLarge, jReq⟩
  rcases sourceLater with ⟨hSourceRefines, hSourceEps, hSourceAng, hSourceSafe, hSourceCol,
    hSourceNorm⟩
  rcases hSourceRefines with
    ⟨sLabels, sJoins, sDerivs, sUses, sWeight, sEps, sTrans, sNorms, sJet, sTaylor, sBack, _, _, _⟩
  rcases later with ⟨hLaterRefines, _, _, _, _, _⟩
  rcases hLaterRefines with ⟨_, _, hLaterDeriv, _, _, _, _, _, _, _, _, _, _, hLaterReq⟩
  have hPushed : passivePushWords R'.derivatives ⊆ W'.derivatives :=
    Finset.subset_union_right.trans jDerivs
  have hR₀Words : R₀.derivatives ⊆ R'.derivatives :=
    Finset.subset_union_right.trans hLaterDeriv
  have hOldWords :
      passivePullWords W.derivatives ∪ R₀.derivatives ⊆
        passivePullWords W'.derivatives ∪ R'.derivatives :=
    Finset.union_subset ((passivePullWords_mono sDerivs).trans Finset.subset_union_left)
      (hR₀Words.trans Finset.subset_union_right)
  have hCut := passiveWorkingRoom_antitone r R₀.ordinary jSmall jLarge
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
  · refine ⟨jLabels, jJoins, hPushed, jUses, jWeight, jEps, jTrans, jNorms, jJet, jTaylor, jBack,
      jSmall.trans hPushSmall, jLarge.trans hPushLarge,
      fun U h => jReq U (List.mem_append_right _ h)⟩
  · refine ⟨jLabels, jJoins, Finset.subset_union_right, jUses, jWeight, jEps, jTrans, jNorms,
      jJet, jTaylor, jBack, ?_, ?_, fun _ h => List.mem_append_left _ h⟩
    · rw [room]
      exact hCut.1
    · rw [room]
      exact hCut.2
  · refine ⟨⟨sLabels, sJoins, hOldWords, sUses, sWeight, sEps, sTrans, sNorms, sJet, sTaylor,
      sBack, hCut.1, hCut.2, fun U h => List.mem_append_left _ (hLaterReq U h)⟩, hSourceEps, hSourceAng, hSourceSafe, hSourceCol,
      hSourceNorm⟩

end Hilbert16.OrdinaryPacketPackages
