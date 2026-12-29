import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.FlagSeeds
/-! # The frame of a chart along its controlled families

The laws of a packet read its raws along a test once the backgrounds and the logarithms of
the chart are evaluated along that test. A regular square needs these readings at the trial
inputs of every admitted family of the solved chart, so the old chart has to serve its frame at
trials over such families. `oldRaws_of_comparisonGraph` records the part of a comparison graph
which reads old raws at such inputs. `ChartFrameServed` passes to every restriction of the chart.
Source: `04-calculus.tex:46–77,95–127,223–241,663–694,795–855`.
-/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

section Necessity

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {system : RealSquarePacketSystem P}
  {room : PacketRealImplicitRoom system} {branch : RealOrdinaryBranch room.problem}

end Necessity

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private def copyEvaluation {d : ℕ} {g h : LiftedFunction Tag d} {input : ℂ → ComplexSpace d} {D : Set ℂ}
    (eq : g = h) (e : LiftedEvaluation g D input) : LiftedEvaluation h D input :=
  ⟨e.lift, e.jet, by subst h; exact e.locally_represented⟩

/-- An evaluation of the frame of a chart is a flag evaluation of every scalar with that frame,
with one determination for all of its cutoffs.
Source: `04-calculus.tex:95–100,115–122,223–241`. -/
def Seed.onFrame {C K : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (background : K.background = C.background) (logarithm : K.logarithm = C.logarithm)
    (e : PacketFlagEvaluation C T) (t : Tag) : PacketFlagEvaluation K T where
  lift := e.lift
  root_lifts := by
    rw [show K.firstBand = C.firstBand from Fin.ext (K.firstBand_zero.trans C.firstBand_zero.symm)]
    exact e.root_lifts
  background sign j i := copyEvaluation (congrArg (fun f => f sign j i) background.symm)
    (e.background sign j i)
  logarithm sign j i := copyEvaluation (congrArg (fun f => f sign j i) logarithm.symm)
    (e.logarithm sign j i)
  background_lift := e.background_lift
  logarithm_lift := e.logarithm_lift
  background_identity := e.background_identity
  logarithm_identity := e.logarithm_identity
  cutoffDomain c := Seed.domain (K.cutoff c) T.input t
  cutoff c := Seed.along (K.cutoff c) T.input t

/-- Two scalars with one frame read the same real backgrounds. -/
theorem realBackground_of_frame {C D : PacketCore Tag F n b} (background : D.background = C.background)
    (lift : D.realLift = C.realLift) (inside : D.realDomain ⊆ C.realDomain)
    {x : Space (n + k)} (hx : x ∈ D.realDomain) :
    D.realBackgroundFunction x = C.realBackgroundFunction x :=
  Hilbert16.EliminationCharts.realBackgroundFunction_eq_of_shared_backgrounds C D background
    (Fin.ext (D.firstBand_zero.trans C.firstBand_zero.symm)) lift (inside hx) hx

end Hilbert16.CleanRoom
