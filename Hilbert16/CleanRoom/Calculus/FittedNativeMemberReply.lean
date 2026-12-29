import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSheetsFromNative
import Hilbert16.CleanRoom.Calculus.PreparedMemberCarrier
import Hilbert16.CleanRoom.Calculus.PreparedMemberReads
import Hilbert16.CleanRoom.Calculus.PreparedMemberNativeSheets
import Hilbert16.CleanRoom.Calculus.SolvedTerminalSeamMargin
/-! # The fitted numerical controls of a prepared native member

Intersect the selected ordinary room with the inverse image of the
limiting Jacobian ball. The numerical fit at the exact working cut
then gives the native prepared reply on every admitted family.
Source: `03-separation.tex:91–112`;
`04-calculus.tex:42–77,795–855,889–925,1060–1086`.
-/
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {Ko : PacketCore Tag F (n + q) (Fin.append b u)} {frameCut : PacketRestriction S.context Ko}
  {old : Fin v → FrameAtom Ko} {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)
  (Gx : SheetGraph Xw L weight)
  {C' : PacketCore Gx.graph.Lift F n b} (V' : ServedChart C')

set_option quotPrecheck false in
local notation "Working" => (law.working a).controls
set_option quotPrecheck false in
local notation "pathMarks" => fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j

/-- The selected graph and limiting ball give an ordinary neighbourhood
which pays the limiting Jacobian domain of the terminal reads. -/
theorem exists_preparedTerminalNeighbourhood {ρ : ℝ} (ρ0 : 0 < ρ) :
    ∃ near : Set (ComplexSpace n), IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      ∀ t ∈ near, t ∈ Gx.graph.ordinary.complexDomain →
        Gx.graph.ordinary.complexInput t ∈ ball (Blueprint.complexify (Fin.append b u)) ρ := by
  let near := L.complexDomain ∩ L.complexInput ⁻¹' ball (Blueprint.complexify (Fin.append b u)) ρ
  have opened : IsOpen near :=
    L.complex_analytic.continuousOn.isOpen_inter_preimage L.complex_open isOpen_ball
  have base : L.complexInput (Blueprint.complexify b) = Blueprint.complexify (Fin.append b u) := by
    change L.complexInput (fun j => (b j : ℂ)) = _
    rw [L.reality b L.real_contains, L.real_base]
    rfl
  have germ : Blueprint.complexify b ∈ near :=
    ⟨L.complex_contains, by
      change L.complexInput (Blueprint.complexify b) ∈ ball (Blueprint.complexify (Fin.append b u)) ρ
      rw [base]
      exact mem_ball_self ρ0⟩
  exact ⟨near, opened, germ, fun _ held _ => held.2⟩

end Hilbert16.CleanRoom.Series
