import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplaySites
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.Retest.PrefixSupport
/-! # Relative Taylor accuracy at the current monomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U W : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r}

/-- Read the multiplier of the actual monomial stored before
the fresh input is inserted. Source: `05-elimination.tex:295–308,
345–352,917–926`. -/
def Change.factor {m k : ℕ} (c : Change m k) (U : Endpoint source)
    (γ : Space U.m) (unit : PacketFormula (U.d + 1) U.n U.m U.k) : Prop :=
  c.instructions.head? = some (.absorb (.mul unit (.monomial γ))) ∧
  match c with
  | .thickness .. | .scaling .. | .promotion .. => True
  | _ => False

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- Compare the multiplier in the new expression with the old
factor divided by the actual current monomial. The ordinary box
uses the width at each of its own points. The power ball uses the
reference width. Source: `05-elimination.tex:295–314,439–493,508–526`. -/
def relative (V : Segment X I E) (p : CommonInputs U W R.mode.fresh)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (old : Space (U.n + U.k) → ℝ) (γ : Space W.m)
    (unit : PacketFormula (W.d + 1) W.n W.m W.k) : Prop :=
  let current := W.history.value (.monomial γ)
  let correction := W.history.value unit
  let ideal := fun x => old (p.project x) / current x
  ∃ (h : I.Earlier W) (suffix : W.Earlier E) (r ε K : ℝ), 0 < r ∧ 0 < ε ∧ 0 < K ∧
  (∀ᶠ a in atTop, ∀ x : Space (W.n + W.k),
    dist (W.field.ordinaryInput x) W.b < r →
    W.field.freeInput x = W.field.freeInput (W.anchors.point a) →
    let y := I.inputAt W h x
    let width := R.width.current I y ^ R.mode.power
    x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
    y ∈ I.field.core.realDomain ∧ 0 < width ∧ ε ≤ |correction x| ∧ |correction x| ≤ K ∧
    |correction x - ideal x| ≤ K * width ^ accuracy) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop,
    ∀ x ∈ V.boxAt W (V.hitAt W suffix a) (c * V.hitScale ρ a ^ power),
      x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
      0 < current x ∧ ε ≤ |correction x| ∧
      ∀ l, l ≤ order →
        ‖iteratedFDeriv ℝ l ((correction - ideal) ∘ V.freezeAt W (V.hitAt W suffix a)) x‖ ≤
          K * V.hitScale ρ a ^ accuracy

/-- Select the new structural occurrence and use its actual unit,
including any previous correction factors in the old expression.
Source: `05-elimination.tex:295–314,451–462`. -/
def relativeWidths (V : Segment X I E) (ρ : ℕ → ℝ) (N : ℕ → ℕ)
    (order accuracy : ℕ) : Prop :=
  ∀ i < C.changes.length, ∀ c, C.changes[i]? = some c →
    let U := C.stage i
    ∀ γ unit, c.factor U γ unit →
      ∃ j < V.changes.length,
        V.structuralIndex j + C.shape.length = C.structuralIndex i + V.shape.length ∧
        ∃ d, V.changes[j]? = some d ∧
        let W := V.stage j
        ∃ (p : CommonInputs U W R.mode.fresh) (ν : Space W.m)
          (mult : PacketFormula (W.d + 1) W.n W.m W.k),
          p.retains ∧ HEq ν γ ∧ d.factor W ν mult ∧
          R.relative V p ρ (N (C.structuralIndex i)) order accuracy
            (U.history.value (.mul unit (.monomial γ))) ν mult

#print axioms relativeWidths

end LiftRequest
end Hilbert16.CleanRoom
