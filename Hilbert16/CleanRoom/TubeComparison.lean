import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.TrialBlock
/-! # Independent trial tubes for compared equations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} (R : LiftRequest X I L)

/-- Compare the old and new equations on the same
tube about the center root. The unknown is varied after choosing
the input to the graph and before evaluating either equation.
Source: `05-elimination.tex:319–332,425–435,528–573`. -/
def LiftRequest.graphTube (V : Segment X I E) (U U' W W' : Endpoint source)
    (ρ : ℕ → ℝ) (power trial order accuracy : ℕ)
    (l l' : ℕ) {q d d' : ℕ} (idx : Fin q → Fin (d+1)) (idx' : Fin q → Fin (d'+1)) : Prop :=
  ∃ (old : U.Earlier U') (lifted : W.Earlier W') (_start : I.Earlier W') (suffix : W'.Earlier E)
    (p : CommonInputs U W R.mode.fresh) (after : CommonInputs U' W' R.mode.fresh)
    (du : U.n = l+q) (dw : W.n = l'+q) (hu : d = U.d) (hw : d' = W.d),
    p.retains ∧ after.retains ∧
    (∀ j, p.ordinary (Fin.cast du.symm (Fin.natAdd l j)) = Fin.cast dw.symm (Fin.natAdd l' j)) ∧
    ∃ c t K : ℝ, 0 < c ∧ 0 < t ∧ 0 < K ∧
    ∀ᶠ a in atTop,
      let r := V.hitScale ρ a
      let q₀ := V.hitAt W' suffix a
      let F := U.equations idx hu
      let G := W.equations idx' hw
      ∀ y ∈ V.boxAt W' q₀ (c * r ^ power),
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
              ((fun w => G w - F (p.project w)) ∘ V.freezeAt W (W.inputAt W' lifted q₀)) x‖ ≤
                K * r ^ accuracy

#print axioms LiftRequest.graphTube

end Hilbert16.CleanRoom
