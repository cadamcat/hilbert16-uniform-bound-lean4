import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
import Hilbert16.CleanRoom.RawSolve
/-! # Reading the complete library produced on a selected graph -/

noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.LocalElimination

variable {T : Type} {m n k q d s : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem T F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S} {branch : RealOrdinaryBranch R.problem}
  {G : LiftedImplicitGraph S R branch}
  {old : Fin (d + 1 + s) → RealPacketField T F (n + q) (Fin.append b u)}

namespace RawLibrary

variable (h : RawLibrary G old)

def cores := h.choose

theorem listed : JointGrowth.Recorded (h.cores 0) h.cores :=
  h.choose_spec.1

theorem laws (i : Fin (d + 1 + s)) : ComplexDatumLaw (h.cores i) :=
  h.listed.complex i

theorem actual (i : Fin (d + 1 + s)) (x : Space (n+k)) (hx : x ∈ (h.cores i).realDomain) :
    let y := realOrdinaryGraphInput x (branch.value x)
    y ∈ (old i).core.realDomain ∧ (h.cores i).realFunction x = ((old i).value y : ℂ) ∧
    (h.cores i).realScaleFunction x = (old i).scale y :=
  (h.choose_spec.2.2.1 i).real x hx

def index (d s : ℕ) : Fin (d + 1 + s) ≃ Fin (d + s + 1) :=
  finCongr (by omega)

/-- Old slots keep their indices. The following slots are the
transported values of the specified old raw expressions. -/
def slots (i : Fin (d + s + 1)) : RealPacketField G.Lift F n b :=
  let j := (index d s).symm i
  realize (h.cores j) (h.laws j) (fun x hx => by
    rw [(h.actual j x hx).2.1,Complex.ofReal_im])

end RawLibrary

variable (Y : Fin (d + 1) → RealPacketField T F (n+q) (Fin.append b u))
  (B : PacketRegimeWitness (Y 0).core) (idx : Fin q → Fin (d+1))

/-- Select only the positive equations from the current library.
The other slots, including earlier pullbacks, remain raw.
Source: `04-calculus.tex:210–221,1068–1087`. -/
def subsystem : Fin (q+1) → RealPacketField T F (n+q) (Fin.append b u) :=
  Fin.cons (Y 0) (Y ∘ idx)

variable (ready : SolverReady (subsystem Y idx)) (reg : Regular (subsystem Y idx) Fin.succ)

/-- Select one graph before any further raw list is requested. The current
slots are also carried alone, with the calculated coefficients of the
positive ones. Source: `04-calculus.tex:210–241,943–953,1068–1105`. -/
def RawStep : Prop :=
  ∃ (room : PacketRealImplicitRoom (system (subsystem Y idx) Fin.succ ready reg))
    (br : RealOrdinaryBranch room.problem)
    (graph : LiftedImplicitGraph (system (subsystem Y idx) Fin.succ ready reg) room br),
    ComparisonGraph graph ∧
    (∀ s (fs : Fin s → PacketFormula (d+1) (n+q) m k)
      (formed : (evaluateList Y B fs).isSome), RawLibrary graph (oldList Y B fs formed)) ∧
    StoredOn graph Y

theorem RawStep.library {Y : Fin (d + 1) → RealPacketField T F (n+q) (Fin.append b u)}
    {B : PacketRegimeWitness (Y 0).core} {idx : Fin q → Fin (d+1)}
    {ready : SolverReady (subsystem Y idx)} {reg : Regular (subsystem Y idx) Fin.succ}
    (h : RawStep Y B idx ready reg) (fs : Fin s → PacketFormula (d+1) (n+q) m k)
    (formed : (evaluateList Y B fs).isSome) :
    RawLibrary h.choose_spec.choose_spec.choose (oldList Y B fs formed) :=
  h.choose_spec.choose_spec.choose_spec.2.1 s fs formed

end Hilbert16.CleanRoom.Stage
