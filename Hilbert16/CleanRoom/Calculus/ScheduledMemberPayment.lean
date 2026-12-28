import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ListedCleanupMember
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.ScheduledMemberCeilings
import Hilbert16.CleanRoom.Calculus.ScheduledPointCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledTrialCleanup
import Hilbert16.CleanRoom.Calculus.SolvedListConstants
import Hilbert16.CleanRoom.Calculus.SolvedMemberPays
import Hilbert16.CleanRoom.Calculus.SolvedOldDemand
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Words
/-! # The angular cost of a solved member at the actual old requests

The old answer contains the member's demand, including its whole set
of words. Its smaller gap probes therefore need only pay for the
negative children. Their prices are attached to the original bands.
Source: `03-separation.tex:91–147,191–205`, `04-calculus.tex:417–429,494–537,839–869,1011–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint JointGrowth JointGrowth.ReserveDraft Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Co : PacketCore Tag F (n + q) (Fin.append b u)} {old : Fin v → FrameAtom Co}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ} {V : ServedChart Co}
  {clean : Bool} (e : Fin v) (equations : Fin q → Fin v)

def memberAngle (old : Fin v → FrameAtom Co) (K : MemberKept m v)
    (base : Fin m → ℝ) (rate : CleanupMember q clean → ℝ) (Wi : PacketRequest m n k b) : Fin m → ℝ :=
  K.memberCap base (fun i : CleanupMember q clean => i.oldIndex e equations)
    (fun i => deletionCap (old (i.oldIndex e equations)).core (rate i)) Wi

theorem memberAngle_pos (old : Fin v → FrameAtom Co) (K : MemberKept m v)
    {base : Fin m → ℝ} (low : ∀ j, 0 < base j) {rate : CleanupMember q clean → ℝ} (pos : ∀ i, 0 < rate i)
    (Wi : PacketRequest m n k b) (j : Fin m) : 0 < memberAngle e equations old K base rate Wi j :=
  K.memberCap_pos _ _ _ low (fun i => deletionCap_pos _ (pos i)) Wi j

theorem memberAngle_same (old : Fin v → FrameAtom Co) (K : MemberKept m v)
    (base : Fin m → ℝ) (rate : CleanupMember q clean → ℝ)
    {R Q : PacketRequest m n k b} {j : Fin m}
    (same : ∀ t : TransitionRequest m, t.band = j → (t ∈ R.transitions ↔ t ∈ Q.transitions)) :
    memberAngle e equations old K base rate R j = memberAngle e equations old K base rate Q j :=
  K.memberCap_band _ _ _ same

variable {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : ServedChart S.context} {cut : PacketRestriction S.context Co}
  {law : PreparedListAnswerData (W.restrict cut) old g}

theorem memberAngle_payment (K : MemberKept m v) (Wi : PacketRequest m n k b) (d : ℕ)
    (a : law.Answer) (base : Fin m → ℝ) {rate : CleanupMember q clean → ℝ} (pos : ∀ i, 0 < rate i)
    (covered : ∀ x, DemandsIn (K.request Wi d (concentricRoom (Fin.append b u) one_pos) x)
      ((law.working a).member x))
    (small : ∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ memberAngle e equations old K base rate Wi j)
    (i : CleanupMember q clean) (positive : (old (i.oldIndex e equations)).core.tree.array.IsPositive)
    {D : PacketData (old (i.oldIndex e equations)).core} (supply : RoomComplexPathSupply _ D)
    {plan : ChildCut m k (Fin.append b u)} {ask : PacketRequest m (n + q) k (Fin.append b u)} {lead : ℝ}
    {power : ℝ} (carried : CarriedOn D W.chart power) (child : ChildJetReply D W.mark plan ask (rate i) lead) :
    TrialCleanupInput (law := law) a (i.oldIndex e equations)
      (i.cuts (K.request Wi d (concentricRoom (Fin.append b u) one_pos)) e equations) supply plan ask d lead power := by
  let x := i.oldIndex e equations
  refine Or.inr ⟨rfl, positive, fun w hw => (covered x).words
    (Hilbert16.OrdinaryPacketPackages.mem_wordsUpTo.mpr hw),
    fun t ht => (covered x).transitions t (mem_zeroPrefixTransitions.mp ht).1,
    rate i, pos i, ?_, carried, child⟩
  intro t ht _
  exact (small t.band).trans (K.memberCap_price base (fun l : CleanupMember q clean => l.oldIndex e equations)
    (fun l => deletionCap (old (l.oldIndex e equations)).core (rate l)) Wi d
    (concentricRoom (Fin.append b u) one_pos) i (mem_zeroPrefixTransitions.mp ht).1)

#print axioms memberAngle_pos
#print axioms memberAngle_same
#print axioms memberAngle_payment

end Hilbert16.CleanRoom.Series
