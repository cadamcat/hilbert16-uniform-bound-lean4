import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.OneCeilingFrameDatum
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedRouteCanonicalRecord
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Calculus.PreparedInitialReserveClass
/-! # The selected answers and windows of a prepared list -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}
  {order : ℕ} {members : Fin v → FrameAtom C}

/-- The list and the chart's window service share a chart and coherence order.
The reserve class is paid by the same answers as the short-window replies.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,223–241,795–823`. -/
structure SelectedPreparedList (V : ServedChart C) (near : ℕ → Set (ComplexSpace n))
    (order : ℕ) (members : Fin v → FrameAtom C) where
  law : PreparedFiniteListLaw (fun _ _ => True) V near order members
  windows : ChartWindowService V
  growth : Fin v → PacketRequest m n k b → ℝ
  growth_shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R
  answers : PreparedListAnswers V members growth (fun _ _ => True)
  short : answers.ShortWindows
  reserve_bound : answers.toCanonical.InitialClassesWithReserveBound

/-- An original list starts with reserve zero on its selected chart.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:34–77,223–241`. -/
def SelectedPreparedList.ofUnreserved {room : Set (ComplexSpace n)}
    (law : FiniteListLaw V room order members) (windows : ChartWindowService V)
    {growth : Fin v → PacketRequest m n k b → ℝ}
    (shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R)
    (answers : ListAnswers V members growth) (short : answers.ShortWindows) :
    SelectedPreparedList V (fun _ => room) order members := by
  let prepared := ListAnswers.withPreparedReply (fun _ _ => True) answers
  have short' : prepared.ShortWindows :=
    LaterWordsDraft.ListAnswers.ShortWindows.withPreparedReply (LaterWords := fun _ _ => True) short
  exact ⟨⟨PreparedRoomServices.of_fixed law.service, law.background_marks, law.marks, law.reads,
      law.coherent, ⟨growth, shape, prepared, short'⟩, law.inside, law.zero_pruned⟩,
    windows, growth, shape, prepared, short', prepared.toCanonical.initialClassesWith_of_fixed 0 (fun _ => le_rfl)⟩

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.TerminalAtlas.InitialChartData
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} {free : Set (Space k)} {hm : 0 < m}
  {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "K" => initialChartCore D hm E free opened inside

end Hilbert16.CleanRoom.JointGrowth
