import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The purely arithmetic expressions of the opening

Reverse polynomials of slots and monomials, and the final
equation of a thickness change, introduce no analytic
arguments. Only the prescribed width is evaluated by the
original analytic operations.
Source: `05-elimination.tex:233–245,254–281,345–352,408–423`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ} {f : PacketFormula d n m k}

theorem PacketFormula.calls_pow (none : f.calls = []) (j : ℕ) :
    (f.pow j).calls = [] := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [pow, calls, ih, none, List.nil_append]

theorem PacketFormula.calls_jet (none : f.calls = []) (w : Fin n) (j : ℕ) :
    ((PacketFormula.deriv w)^[j] f).calls = [] := by
  induction j with
  | zero => exact none
  | succ j ih => rw [Function.iterate_succ_apply', calls, ih]

theorem PacketFormula.calls_reverse (none : f.calls = []) (w : Fin n) (depth : ℕ) :
    (f.reverseTaylor w depth).calls = [] := by
  have neg : ((PacketFormula.const (-1) : PacketFormula d n m k).mul (.ordinary w)).calls = [] :=
    rfl
  induction depth with
  | zero => rfl
  | succ j ih =>
    simp only [reverseTaylor, calls, ih, calls_pow neg, calls_jet none, List.nil_append]

theorem Replacement.width_calls (d n m k a : ℕ) :
    (widthEquation d n m k a).calls = [] := by
  have base : (PacketFormula.base (Fin.last d) : PacketFormula (d + 1) (n + 2) m k).calls = [] := rfl
  simp only [widthEquation, PacketFormula.diff, PacketFormula.calls, PacketFormula.calls_pow base,
    List.nil_append]

def Instruction.arithmetic : Instruction → Prop
  | .absorb f => f.calls = []
  | _ => True

theorem Change.Auxiliary.arithmetic {c : Change m k} (h : c.Auxiliary) :
    ∀ i ∈ c.instructions, i.arithmetic := by
  intro i hi
  cases h with
  | ordinary j =>
    obtain rfl := List.mem_singleton.mp hi
    rfl
  | reverse γ pos j dep =>
    obtain rfl := List.mem_singleton.mp hi
    exact PacketFormula.calls_reverse rfl j dep

theorem reverse_block_arithmetic (n d m k depth : ℕ) (c : Change m k)
    (mem : c ∈ reverseBlock n d m k depth) : ∀ i ∈ c.instructions, i.arithmetic := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
  intro i hi
  obtain rfl := List.mem_singleton.mp hi
  exact PacketFormula.calls_reverse rfl _ _

theorem Position.arithmetic_sites {T : Type} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
    {source : RootCertificate P A} {N : ℕ} (q : Position source N)
    (arith : q.instruction.arithmetic) : q.sites = [] := by
  unfold sites
  split
  · next h =>
    rw [h.choose_spec] at arith
    change h.choose.calls = [] at arith
    rw [arith, List.map_nil]
  · rfl

#print axioms PacketFormula.calls_reverse
#print axioms Replacement.width_calls
#print axioms Change.Auxiliary.arithmetic
#print axioms reverse_block_arithmetic
#print axioms Position.arithmetic_sites

end Hilbert16.CleanRoom
