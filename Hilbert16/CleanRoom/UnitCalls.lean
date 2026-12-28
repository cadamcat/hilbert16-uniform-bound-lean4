import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.CallDepth
import Hilbert16.CleanRoom.CorrectionInverse
import Hilbert16.CleanRoom.CorrectionProduct
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactoredUnit
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontSpecial
import Hilbert16.CleanRoom.NetWidthProduct
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.Root
/-! # The common analytic tuple of divisor corrections

The factored Taylor ratio uses arithmetic on the reverse slot.
Inverting that ratio evaluates a regular analytic function at a
single argument whose two ordinary limiting germs are one.
Neither the numerator nor the recovery of an exterior monomial
introduces a further evaluation.
Source: `05-elimination.tex:283–317,408–423,452–461`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E : Endpoint source}
  {f g : E.Expression}

def unitCalls (E : Endpoint source) (f : E.Expression) : Prop :=
  ∀ c ∈ f.calls, (AnalyticSite.mk E c).profile = some (AnalyticProfile.unit E.b)

namespace unitCalls

theorem empty (h : f.calls = []) : E.unitCalls f := by
  intro c mem
  rw [h] at mem
  cases mem

theorem mul (one : E.unitCalls f) (two : E.unitCalls g) : E.unitCalls (f.mul g) :=
  fun c mem => (List.mem_append.mp mem).elim (one c) (two c)

theorem exterior (h : E.unitCalls f) (γ : Space E.m) : E.unitCalls (f.mul (.monomial γ)) :=
  h.mul (empty rfl)

theorem recover (h : E.unitCalls f) (γ : Space E.m) : E.unitCalls (f.recoverUnit γ) :=
  (h.exterior γ).exterior (-γ)

theorem numerator (j : Fin (E.d + 1)) (ν : Space E.m) (h : E.unitCalls f) :
    E.unitCalls (PacketFormula.numeratorUnit j f ν) :=
  mul (empty rfl) h

theorem factored (j : Fin (E.d + 1)) (ν α : Space E.m) :
    E.unitCalls (((PacketFormula.base j).mul (.monomial ν)).factoredUnit α) :=
  empty rfl

theorem inverse (h : E.unitCalls f) (good : Correction E (some f)) :
    E.unitCalls f.unitInverse := by
  intro c mem
  rw [PacketFormula.unitInverse, PacketFormula.calls] at mem
  rcases List.mem_append.mp mem with inside | outer
  · obtain ⟨xs, seen, sub⟩ := List.mem_flatten.mp inside
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp seen
    exact h c sub
  obtain rfl := List.mem_singleton.mp outer
  exact good.unit_profile _ _

#print axioms recover
#print axioms numerator
#print axioms factored
#print axioms inverse

end unitCalls
end Hilbert16.CleanRoom.Endpoint
