import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.DirectChargeSyntax
import Hilbert16.CleanRoom.Tools.PhysicalSelectedGeometry
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.ReplayKinds
/-! # The projected center after the stores of the ordinary inputs

The selected projected center is realized as the zero section of a regular
chart which first stores every ordinary input of the original chart and
selects its anchors, then normalizes the direction, forms the center sum and replaces the regular
coordinate, and finally re-anchors at the original physical hits. The
center scalar of the section takes the selected values of the projected
center. The stores keep every input, so the physical prefix keeps its hits
and its back reading; the stored slots read the ordinary inputs of the
original chart on every later chart.
Source: `05-elimination.tex:84–98,254–269,710–748,870–909`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The stores of the ordinary inputs of a chart, in order. -/
def _root_.Hilbert16.CleanRoom.Endpoint.ordinaryStores {source : RootCertificate P A} (X : Endpoint source) : List Instruction :=
  List.ofFn fun c : Fin X.n =>
    Instruction.absorb (PacketFormula.ordinary c : PacketFormula (X.d+c.val+1) X.n X.m X.k)

/-- The selected projected center realized after the stores of the
ordinary inputs: the zero section of a regular chart whose prefix stores
the ordinary inputs, selects the anchors, normalizes the direction, forms the center sum,
replaces the regular coordinate and re-anchors at the original hits; the
center scalar of the section reads the selected values of the projected
center. Source: `05-elimination.tex:84–98,254–269,710–748,870–909`. -/
def StoredCenterSection (source : RootCertificate P A) : Prop :=
  ∀ (X : Endpoint source) (i : Fin (X.d+1)) (p : ℕ) (Z : Endpoint source) (j : Fin (Z.d+1)) (l : ℕ)
    (s : ℕ → ℕ) (w : ℕ → ℝ), projected X i p Z j l s w → 0 < p →
    Reached source fun X₂ => Reached source fun Y => Reached source fun W =>
      Reached source fun U => Reached source fun K =>
        ∃ (C : Segment X X U) (sec : SectionOf U K) (t : ℕ → ℕ) (a : ℕ) (z : Fin Y.n)
          (i₂ : Fin (X₂.d+1)) (b : Space a) (u : Space 1)
          (hX₂ : X.Earlier X₂) (hY : X₂.Earlier Y) (hW : Y.Earlier W) (hU : W.Earlier U)
          (dimU : U.n = a+1),
          C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Replayable) ∧ U.n = X.n ∧ 0 < C.shape.length ∧
          X₂.instructions = X.instructions ++ X.ordinaryStores ++ [.select] ∧
          i₂.val = i.val ∧ axis X₂ i₂ p Y z ∧ Y.n = a+1 ∧
          W.instructions = Y.instructions ++
            [.absorb ((PacketFormula.base (Fin.last Y.d) :
              PacketFormula (Y.d+1) Y.n Y.m Y.k).centerSum z p l (p-1))] ++
            Replacement.regular b u 0 ((PacketFormula.deriv (Fin.last a))^[p-1]
              (.base (Fin.last Y.d).castSucc : PacketFormula (Y.d+2) (a+1) Y.m Y.k)) ∧
          U.instructions = W.instructions ++ [.select,.select,.adjust] ∧
          (∀ nz : ¬ (X.slots i).core.tree.array.IsZero,
            C.literalFactors = [-exponentCoordinates X.m (X.firstExponent i nz)]) ∧
          (∃ back : Space (X.n+X.k) → Space U.n,
            (∀ x ∈ U.field.core.realDomain, back (C.input x) = U.field.ordinaryInput x) ∧
            ∃ B : ℝ, 0 < B ∧ ∀ᶠ q in atTop,
              DifferentiableAt ℝ back (X.anchors.point (C.index q)) ∧
                ‖fderiv ℝ back (X.anchors.point (C.index q))‖ ≤ B) ∧
          StrictMono t ∧ C.index = s ∘ t ∧
          (∃ j' : Fin (K.d+1), j'.val = Y.d+1 ∧ ∀ q, K.samples j' q = Z.samples j (t q)) ∧
          ∀ q, U.anchors.point q (Fin.castAdd U.k (Fin.cast dimU.symm (Fin.last a))) = w (t q)

end Hilbert16.CleanRoom.InductionCases
