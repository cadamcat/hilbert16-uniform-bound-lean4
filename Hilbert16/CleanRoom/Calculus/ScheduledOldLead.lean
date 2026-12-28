import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedOldMemberFrames
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RequestSweepOrder
import Hilbert16.CleanRoom.Calculus.ScheduledFrameLead
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The common physical lead for primary and sweep columns

After the order of the old list is bounded, both trial services can
use one physical lead before the old model is selected. Their strips
stay in the common old neighborhood.
Source: `03-separation.tex:91–147`, `04-calculus.tex:34–77,795–869,943–996`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswerData (V.restrict frameCut) old g)

theorem preparedOldMemberFrameSettings_at_bounded_orders
    {depth : RayDepth V.chart} {order : ℕ}
    (cleanupOrder bound : ℕ)
    (short : law.ShortWindows) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    {near : Set (ComplexSpace (n + q))} {jets : ℕ}
    (opened : IsOpen near) (germ : Blueprint.complexify (Fin.append b u) ∈ near)
    (room : OrdinaryRoom (n + q) (Fin.append b u)) (inside : near ⊆ room.larger)
    (frame : ∀ R : PacketRequest m (n + q) k (Fin.append b u),
      R.jetOrder ≤ max cleanupOrder bound → R.taylorOrder ≤ max cleanupOrder bound →
      (∀ j, R.maximumJoinEpsilon j ≤ cap j) →
      WindowServesRoomsWith V.chart V.mark order V.power near depth jets R) :
    ∃ lead : ℝ, 0 ≤ lead ∧ ∀ template : PacketRequest m (n + q) k (Fin.append b u),
      template.jetOrder ≤ bound → template.taylorOrder ≤ bound →
      PreparedOldMemberFrameService law (depth := depth) (order := order) template cleanupOrder
        cap near jets lead := by
  obtain ⟨lead, pos, select⟩ :=
    frameLeadAtOrders (PacketRequest.empty room) inside Subset.rfl positive frame
  refine ⟨lead, pos, fun template jet taylor => ?_⟩
  let key (N : ℕ) := { template.forSweepOrder N with
    maximumJoinEpsilon := cap, maximumJoinEpsilon_positive := positive }
  have same (N) : (template.forSweepOrder N).SameBeforeCeiling (key N) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have serve (N) (small : N ≤ cleanupOrder) :
      ∀ R, (key N).SameBeforeCeiling R → (∀ j, R.maximumJoinEpsilon j ≤ (key N).maximumJoinEpsilon j) →
        ∃ side, WindowServesRoomsAt V.chart V.mark order V.power near depth jets R side lead := by
    intro R model angles
    exact select R (model.jetOrder.trans_le (max_le_max small (max_le jet taylor)))
      (model.taylorOrder.trans_le (max_le_max small taylor)) angles
  simpa only [inter_self, max_self, min_self, key] using
    preparedOldMemberFrameSettings_at_orders law template cleanupOrder short (key cleanupOrder) (key 0)
      (same _) (same _) opened opened germ germ pos (serve cleanupOrder le_rfl) (serve 0 (Nat.zero_le _))

#print axioms preparedOldMemberFrameSettings_at_bounded_orders

end Hilbert16.CleanRoom.Series
