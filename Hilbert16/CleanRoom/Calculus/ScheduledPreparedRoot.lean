import Hilbert16.CleanRoom.Calculus.LegacyFamilyAdmission
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.CanonicalFlagSeed
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.InitialChartAnswers
import Hilbert16.CleanRoom.Calculus.OneCeilingFrameDatum
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedSelectedList
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
/-! # The finite-word schedule of the prepared root list -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}
  {order : ℕ} {members : Fin v → FrameAtom C}

/-- Schedule the exact replies of the selected list, with its working
cuts and its bound for the initial reserves. -/
def SelectedPreparedList.scheduledAnswers (S : SelectedPreparedList V near order members) :
    ReserveDraft.ScheduledPreparedListAnswers V members S.growth :=
  S.answers.toCanonical.schedule S.reserve_bound

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.TerminalAtlas.InitialChartData LaterWordsDraft ReserveDraft

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {E : FlagChartExtension D} {free : Set (Space k)} {hm : 0 < m}
  {opened : IsOpen free} {inside : free ⊆ D.freeDomain}

local notation "K" => initialChartCore D hm E free opened inside

end Hilbert16.CleanRoom.JointGrowth
