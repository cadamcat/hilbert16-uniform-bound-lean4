import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.CenterCharge
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExponentSpan
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HalfExponent
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.OpeningCharges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SpanCosts
/-! # The common factors of structural widths and their inverses

At every stage the width exponent comes from the fixed opening
or from an old width. The lower bound for each of its two signs
is taken on the same sequence of center hits.
Source: `05-elimination.tex:264–281,283–317,419–423,668–671`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order M N : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {α β : Space M} {ν γ : Space I.m} {powers : Powers}

def generatedFactor (R : LiftRequest X I L) {M : ℕ} (a : Space M) : Prop :=
  R.centerCharge a ∧ R.inSpan a

namespace generatedFactor

theorem covered (h : R.generatedFactor α) : R.coveredOrder α := h.1.covered h.2

theorem neg (h : R.generatedFactor α) : R.generatedFactor (-α) := ⟨h.1.neg, h.2.neg⟩

theorem add (calculus : Packages.FormulaPacketClosure source)
    (h : R.generatedFactor α) (g : R.generatedFactor β) : R.generatedFactor (α + β) :=
  ⟨h.1.add calculus g.1, h.2.add g.2⟩

theorem reindex (h : R.generatedFactor α) (eq : N = M) : R.generatedFactor (α ∘ Fin.cast eq) :=
  ⟨h.1.reindex eq, h.2.reindex eq⟩

theorem cast {δ : Space N} (h : R.generatedFactor α) (eq : M = N) (same : HEq δ α) :
    R.generatedFactor δ := ⟨h.1.cast eq same, h.2.cast eq same⟩

theorem old (moderate : R.Moderate powers order) {δ : Space J.m}
    (mem : δ ∈ Factors.inventory J.F J.instructions C.changes) : R.generatedFactor δ :=
  ⟨centerCharge.of_hit rfl (moderate.2.2 _ mem), inSpan.old R mem⟩

theorem opening (R : LiftRequest X I L) (calculus : Packages.FormulaPacketClosure source) :
    R.generatedFactor R.width.exponent :=
  ⟨R.width_charge calculus, inSpan.prescribed (R.width_charge calculus)⟩

theorem half (R : LiftRequest X I L) (calculus : Packages.FormulaPacketClosure source) :
    R.generatedFactor (halfExponent R.width.exponent) :=
  ⟨R.half_charge calculus, inSpan.half (R.half_charge calculus)⟩

theorem width (h : R.generatedFactor γ) (seen : ν ∈ Factors.width I.F γ) :
    R.generatedFactor ν :=
  ⟨h.1.width seen, inSpan.width h.1 h.2 seen⟩

#print axioms old
#print axioms opening
#print axioms width

end generatedFactor
end Hilbert16.CleanRoom.LiftRequest
