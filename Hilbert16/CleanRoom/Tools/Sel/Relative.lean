import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Relative
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.ReplaySites
import Hilbert16.CleanRoom.Tools.TaylorSliceSel
/-! # Relative Taylor accuracy at the current monomial, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
-/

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

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

namespace LiftRequest

variable (R : LiftRequest X I L)

/-- Compare the multiplier in the new expression with the old
factor divided by the actual current monomial. The ordinary box
uses the width at each of its own points. The power ball uses the
reference width. Source: `05-elimination.tex:295–314,439–493,508–526`. -/

def relativeSel (fr : Fin kF → Fin X.k) (V : Segment X I E) (p : CommonInputs U W R.mode.fresh)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (old : Space (U.n + U.k) → ℝ) (γ : Space W.m)
    (unit : PacketFormula (W.d + 1) W.n W.m W.k) : Prop :=
  let current := W.history.value (.monomial γ)
  let correction_sel := W.history.value unit
  let ideal := fun x => old (p.project x) / current x
  ∃ (h : I.Earlier W) (suffix : W.Earlier E) (r ε K : ℝ), 0 < r ∧ 0 < ε ∧ 0 < K ∧
  (∀ᶠ a in atTop, ∀ x : Space (W.n + W.k),
    dist (W.field.ordinaryInput x) W.b < r →
    W.field.freeInput x = W.field.freeInput (W.anchors.point a) →
    let y := I.inputAt W h x
    let width := R.width.current I y ^ R.mode.power
    x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
    y ∈ I.field.core.realDomain ∧ 0 < width ∧ ε ≤ |correction_sel x| ∧ |correction_sel x| ≤ K ∧
    |correction_sel x - ideal x| ≤ K * width ^ accuracy) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop,
    ∀ x ∈ V.boxAtSel fr W (V.hitAt W suffix a) (c * V.hitScale ρ a ^ power),
      x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
      0 < current x ∧ ε ≤ |correction_sel x| ∧
      ∀ l, l ≤ order →
        ‖iteratedFDeriv ℝ l ((correction_sel - ideal) ∘ V.freezeAtSel fr W (V.hitAt W suffix a)) x‖ ≤
          K * V.hitScale ρ a ^ accuracy

end LiftRequest

end Hilbert16.CleanRoom


