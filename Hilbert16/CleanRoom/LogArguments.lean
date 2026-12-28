import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallMatch
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LogPadding
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
/-! # The inserted variable in the analytic log remainder

The new call reads the retained arguments of the old one,
with the same operation and the same order. It is the very
tuple compared at the old arity, with all its derivatives.
Source: `05-elimination.tex:103–115,254–269,310–332,439–493`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {p : CommonInputs U E R.mode.fresh} {V : Segment X I Z}
  {c : ℝ} {a : Space U.n}

def logCall (U : Endpoint source) (c : ℝ) (a : Space U.n) : EndpointCall U :=
  ⟨(PacketFormula.logSupport a).card, PacketFormula.logOperation c (a ∘ PacketFormula.logInputs a), univ,
    fun i => .ordinary (PacketFormula.logInputs a i)⟩

def projectedCall (p : CommonInputs U E e) (c : ℝ) (a : Space U.n) : EndpointCall E :=
  ⟨(PacketFormula.logSupport a).card, PacketFormula.logOperation c (a ∘ PacketFormula.logInputs a), univ,
    fun i => .ordinary (p.ordinary (PacketFormula.logInputs a i))⟩

/-- The call at the padded remainder is the projected call. -/
theorem logCall_pad (p : CommonInputs U E e) (keep : p.retains) (c : ℝ) (a : Space U.n) :
    logCall E c (PacketFormula.pad p.ordinary a) = projectedCall p c a := by
  have calls := congrArg PacketFormula.calls (PacketFormula.logUnit_pad (d := E.d + 1) (m := E.m) (k := E.k)
    p.ordinary (p.retained_mono keep) c a)
  rw [PacketFormula.log_calls] at calls
  have empty : (List.ofFn fun _ : Fin (PacketFormula.logSupport a).card =>
      ([] : List (EndpointCall E))).flatten = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    obtain ⟨xs, mem, seen⟩ := List.mem_flatten.mp h
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp mem
    cases seen
  simp only [PacketFormula.calls, empty, List.nil_append] at calls
  exact (List.cons.inj calls).1

theorem callMatch.log_pad (keep : p.retains)
    (old : R.callMatch V U E pw order accuracy (logCall U c a) (projectedCall p c a)) :
    R.callMatch V U E pw order accuracy (logCall U c a)
      (logCall E c (PacketFormula.pad p.ordinary a)) := by
  rwa [logCall_pad p keep]

#print axioms logCall_pad
#print axioms callMatch.log_pad

end Hilbert16.CleanRoom.LiftRequest
