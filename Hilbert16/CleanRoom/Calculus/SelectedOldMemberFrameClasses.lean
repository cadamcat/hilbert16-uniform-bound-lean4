import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClasses
import Hilbert16.CleanRoom.Calculus.PairedSweepService
/-! # The two earlier frame classes of a solved member

The primary class pays the cleanup orders, and the paired class pays the
orders of the answer's old sweeps. Both serve at the original angles under
their common ceiling. Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,795–869,1077–1086`.
-/
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

/-- A trial with more jets can use the same service and tests. -/
theorem WindowServesRoomsAt.raiseJets
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order small large : ℕ} {power side lead : ℝ} {near : Set (ComplexSpace n)}
    {depth : RayDepth C} {W : PacketRequest m n k b}
    (h : WindowServesRoomsAt C mark order power near depth small W side lead) (needed : small ≤ large) :
    WindowServesRoomsAt C mark order power near depth large W side lead := by
  intro n₁ b₁ R₁ ι A sides joins jet taylor angular explicit inner less powers window X inside fit starts
  exact h A sides joins (needed.trans jet) (needed.trans taylor) angular explicit inner less powers X inside fit starts

end Hilbert16.CleanRoom.JointGrowth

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
set_option quotPrecheck false in
local notation "Sweep" => (Working).forSweepOrder (law.good a).sweeps.order

variable {reserve oldReserve sideFloor : ℝ} (reserve0 : 0 ≤ reserve) (old0 : 0 ≤ oldReserve)
  (cleanupOrder : ℕ)

set_option quotPrecheck false in
local notation "High" => (Working).forSweepOrder cleanupOrder

set_option quotPrecheck false in
local notation "Primary" => ((High).raiseSideWeight sideFloor).withBackstep
  ((Working).backstep + reserve) (le_add_of_nonneg_right reserve0)
set_option quotPrecheck false in
local notation "Columns" => (Working).withBackstep ((Working).backstep + oldReserve)
  (le_add_of_nonneg_right old0)
set_option quotPrecheck false in
local notation "EarlierSweep" => (Sweep).withBackstep ((Working).backstep + oldReserve)
  (le_add_of_nonneg_right old0)

end Hilbert16.CleanRoom.Series
