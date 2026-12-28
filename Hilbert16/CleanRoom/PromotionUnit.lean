import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The logarithmic remainder in a stored promotion operand

An equality of the store instructions identifies the coordinates
of the log remainder before the solve. The correction, if present,
is retained as a separate unit in exactly those coordinates.
Source: `05-elimination.tex:103–115,254–269,295–317,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k d l M K : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U : Endpoint source}

private theorem indices_at_store {d' l' M' K' : ℕ}
    {f : PacketFormula d l M K} {g : PacketFormula d' l' M' K'}
    (same : Instruction.absorb f = .absorb g) :
    d = d' ∧ l = l' ∧ M = M' ∧ K = K' ∧ HEq f g := by
  cases same
  exact ⟨rfl, rfl, rfl, rfl, HEq.rfl⟩

theorem Width.log_at_store (w : StageWidth U) (c : ℝ) (u : Space l)
    (γ : Space M) (strict : 0 < exponentOfCoordinates M γ)
    (v : Option (PacketFormula d l M K)) (corr : Correction U v)
    (same : Instruction.absorb w.formula =
      .absorb (Width.corrected (⟨γ, strict, .logUnit c u⟩ : Width d l M K) v).formula) :
    ∃ (a : Space U.n) (prior : Option (PacketFormula (U.d + 1) U.n U.m U.k)),
      HEq a u ∧ HEq prior v ∧ Correction U prior ∧
        w.unit = (Width.corrected (⟨w.exponent, w.strict, .logUnit c a⟩ : StageWidth U) prior).unit := by
  obtain ⟨hd, hl, hm, hk, eq⟩ := indices_at_store same
  subst d l M K
  refine ⟨u, v, HEq.rfl, HEq.rfl, corr, ?_⟩
  have unit := (PacketFormula.mul.inj (eq_of_heq eq)).1
  cases v <;> exact unit

#print axioms Width.log_at_store

end Hilbert16.CleanRoom
