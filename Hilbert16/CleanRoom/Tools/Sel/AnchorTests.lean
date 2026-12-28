import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorTests
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
import Hilbert16.CleanRoom.Tools.Sel.PrefixBounds
import Hilbert16.CleanRoom.TrialBlock
/-! # Independent estimates before the final correction, with a chosen set of frozen inputs

The same statements with the free inputs of the base frozen only along a
chosen family `fr`; the whole family gives the present forms.
Source: `05-elimination.tex:319–332,383–400,425–435,528–573`.  -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set Metric

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

variable {kF : ℕ} {fr : Fin kF → Fin X.k} [X.CoversRoot fr]

/-- Compare the lower inputs and all records by comparing their
whole vector on the augmented start. The component omitted there
is exactly the old transverse variable. Source: `05-elimination.tex:
254–262,319–332,334–345,425–435`. -/

def inputsAtAnchorSel (fr : Fin kF → Fin X.k) (V : Segment X I E) (U W : Endpoint source)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ) : Prop :=
  ∃ (old : J.Earlier U) (new : I.Earlier W) (p : CommonInputs U W R.mode.fresh)
    (proj : CommonInputs J I 1),
    p.retains ∧ (∀ i, (proj.ordinary i).val = i.val) ∧
    CloseOn W.anchors.point (ρ ∘ I.indexAt W new) power order accuracy
      (fun a => {x | let y := V.freezeSel fr W a x
                     y ∈ W.field.core.realDomain ∧ p.project y ∈ U.field.core.realDomain})
      (fun a x => proj.project (I.inputAt W new (V.freezeSel fr W a x)))
      (fun a x => J.inputAt U old (p.project (V.freezeSel fr W a x)))

/-- Compare the selected vector on an independent trial ball,
using the same order of the final unknown block on both charts.
Source: `04-calculus.tex:210–221`, `05-elimination.tex:319–332,528–573`. -/

def trialAtAnchorSel (fr : Fin kF → Fin X.k) (V : Segment X I E) (U W : Endpoint source)
    (ρ : ℕ → ℝ) (power order accuracy : ℕ)
    (l l' : ℕ) {q d d' : ℕ} (idx : Fin q → Fin (d+1)) (idx' : Fin q → Fin (d'+1)) : Prop :=
  ∃ (new : I.Earlier W) (p : CommonInputs U W R.mode.fresh)
    (du : U.n = l+q) (dw : W.n = l'+q) (hu : d = U.d) (hw : d' = W.d),
    p.retains ∧ (∀ j, p.ordinary (Fin.cast du.symm (Fin.natAdd l j)) = Fin.cast dw.symm (Fin.natAdd l' j)) ∧
    CloseOn W.anchors.point (ρ ∘ I.indexAt W new) power order accuracy
      (fun a => {x | let y := V.freezeSel fr W a x
                     y ∈ W.field.core.realDomain ∧ p.project y ∈ U.field.core.realDomain})
      (fun a x => W.equations idx' hw (V.freezeSel fr W a x))
      (fun a x => U.equations idx hu (p.project (V.freezeSel fr W a x)))

/-- Compare the old and new equations on the same
tube about the center root. The unknown is varied after choosing
the input to the graph and before evaluating either equation.
Source: `05-elimination.tex:319–332,425–435,528–573`. -/

def tubeAtAnchorSel (fr : Fin kF → Fin X.k) (V : Segment X I E) (U U' W W' : Endpoint source)
    (ρ : ℕ → ℝ) (power trial order accuracy : ℕ)
    (l l' : ℕ) {q d d' : ℕ} (idx : Fin q → Fin (d+1)) (idx' : Fin q → Fin (d'+1)) : Prop :=
  ∃ (old : U.Earlier U') (lifted : W.Earlier W') (start : I.Earlier W')
    (p : CommonInputs U W R.mode.fresh) (after : CommonInputs U' W' R.mode.fresh)
    (du : U.n = l+q) (dw : W.n = l'+q) (hu : d = U.d) (hw : d' = W.d),
    p.retains ∧ after.retains ∧
    (∀ j, p.ordinary (Fin.cast du.symm (Fin.natAdd l j)) = Fin.cast dw.symm (Fin.natAdd l' j)) ∧
    ∃ c t K : ℝ, 0 < c ∧ 0 < t ∧ 0 < K ∧
    ∀ᶠ a in atTop,
      let r := ρ (I.indexAt W' start a)
      let F := U.equations idx hu
      let G := W.equations idx' hw
      ∀ y ∈ V.boxSel fr W' a (c * r ^ power),
        let z := after.project y
        let center := U.inputAt U' old z
        let root := W.inputAt W' lifted y
        y ∈ W'.field.core.realDomain ∧ z ∈ U'.field.core.realDomain ∧
        center ∈ U.field.core.realDomain ∧ root ∈ W.field.core.realDomain ∧
        F center = 0 ∧ G root = 0 ∧
        (∀ j, j ∉ range (U.axis du) → p.project root j = center j) ∧
        ‖W.trialValues dw root - U.trialValues du center‖ ≤ K * r ^ accuracy ∧
        ∀ v : Space q, ‖v‖ ≤ t * r ^ trial →
          let x := W.trialPoint dw root (U.trialValues du center + v)
          x ∈ W.field.core.realDomain ∧ p.project x ∈ U.field.core.realDomain ∧
          ∀ j, j ≤ order →
            ‖iteratedFDeriv ℝ j
              ((fun w => G w - F (p.project w)) ∘ V.freezeSel fr W (W.indexAt W' lifted a)) x‖ ≤
                K * r ^ accuracy

end Hilbert16.CleanRoom.LiftRequest


