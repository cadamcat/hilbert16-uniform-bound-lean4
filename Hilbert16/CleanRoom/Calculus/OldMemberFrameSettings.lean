import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.PairedSweepService
import Hilbert16.CleanRoom.Calculus.SelectedOldMemberFrameClasses
import Hilbert16.CleanRoom.Calculus.WindowServiceItems
/-! # The common lead of the earlier solve trials

The two frame classes determine their common lead before the physical
reserve, side weight and controlled family are chosen.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,795–869`.
-/
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)

set_option quotPrecheck false in
local notation "Working" => (law.working a).controls

/-- Increasing the two orders by the same sweep level preserves the
class before the angles. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.SameBeforeCeiling.forSweepOrder
    {R Q : PacketRequest m (n + q) k (Fin.append b u)} (same : R.SameBeforeCeiling Q) (d : ℕ) :
    (R.forSweepOrder d).SameBeforeCeiling (Q.forSweepOrder d) :=
  ⟨same.labels, same.retainedJoins, same.domainUses, same.derivatives, same.transitions, same.normalizations,
    congrArg₂ (fun jets taylor => max d (max jets taylor)) same.jetOrder same.taylorOrder,
    congrArg (max d) same.taylorOrder, same.angularBufferPowers, same.safeIntervalLength, same.collarWindowConstant,
    same.ordinary, same.ordinaryDomainRequirements⟩

end Hilbert16.CleanRoom.Series
