import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.SegmentTrials
import Hilbert16.CleanRoom.Calculus.SheetPoints
import Hilbert16.CleanRoom.Calculus.SheetService
import Hilbert16.CleanRoom.Calculus.SolvedSheetPlacement
import Hilbert16.CleanRoom.Calculus.TerminalBounds
/-! # The segment trial between two recorded sheets

Both roots have the same real branch Taylor centre at the target
column. The old equation on the next band has a uniformly regular
Jacobian along their whole segment.
Source: `04-calculus.tex:839–855,889–977,1060–1084`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {branch : Space (n + k) → Space q} {sign : Bool} {j : Fin m} {z : ℂ}
  {nextTag : Tag} {N broad : ℕ} {C : ℝ}

/-- The full graph input is affine in the solved unknowns. -/
theorem ordinaryGraphInput_segment (y : ComplexSpace (n + k)) (x₀ x₁ : ComplexSpace q) (t : ℝ) :
    ordinaryGraphInput y (segmentAt x₀ x₁ t) =
      segmentAt (ordinaryGraphInput y x₀) (ordinaryGraphInput y x₁) t := by
  simp only [← inclusions_add, segmentAt, map_add, map_sub, map_smul, smul_sub, smul_add]
  abel

/-- Two high-order sheet values give a segment target with the same
Taylor remainder bound and the regularity of the next trace. -/
theorem read_native_sheet_segment {x₀ x₁ : ComplexSpace q}
    (inner : ‖x₁ - branchTaylor branch T (N - 1) z‖ ≤ C * |z.im| ^ N)
    (outer : ‖x₀ - branchTaylor branch T (N - 1) z‖ ≤ C * |z.im| ^ N)
    (inside₁ : ‖x₁ - branchTaylor branch T (N - 1) z‖ ≤ |z.im| ^ broad)
    (inside₀ : ‖x₀ - branchTaylor branch T (N - 1) z‖ ≤ |z.im| ^ broad)
    (close : ∀ v, ‖v - branchTaylor branch T (N - 1) z‖ ≤ |z.im| ^ broad →
      EquationsClose P (limitJacobian P) sign j nextTag (ordinaryGraphInput (T.input z) v))
    {t : ℝ} (between : t ∈ Icc (0 : ℝ) 1) :
    ‖segmentAt x₀ x₁ t - branchTaylor branch T (N - 1) z‖ ≤ C * |z.im| ^ N ∧
      EquationsClose P (limitJacobian P) sign j nextTag
        (segmentAt (ordinaryGraphInput (T.input z) x₀) (ordinaryGraphInput (T.input z) x₁) t) := by
  rw [← ordinaryGraphInput_segment]
  exact ⟨norm_segmentAt_sub_le between outer inner, close _ (norm_segmentAt_sub_le between inside₀ inside₁)⟩

#print axioms ordinaryGraphInput_segment
#print axioms read_native_sheet_segment

end Hilbert16.CleanRoom.Series
