import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.RetestDeterminations
import Hilbert16.CleanRoom.Calculus.RetestFiniteCorrection
import Hilbert16.CleanRoom.Calculus.RetestFiniteRecipe
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestSingleNarrow
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CurrentPrimitive
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
/-! # Retest of an ordinary correction at the starting chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}

private theorem Retention.transport_primitive {E J U : Endpoint source}
    (same : E = U) (p : Retention E J) (sub : ℕ → ℕ) (initial : p.Primitive sub) :
    let q : Retention U J := same ▸ p
    q.Primitive sub ∧ HEq q.node p.node ∧ HEq q.free p.free := by
  subst U
  exact ⟨initial, HEq.rfl, HEq.rfl⟩

/-- A sole ordinary correction can be replayed after the initial cofinal selection.
The lift fixes the current free values and the extra ordinary inputs. The selected
corrected points carry an actual saturated regime, so the reached refined recipe has
one correction at the same chronological position. Source: `02-flags.tex:192–259`;
`04-calculus.tex:1121–1135`; `05-elimination.tex:43–48,138–155,254–269,387–400`. -/
theorem retestFiniteRecipeDetermined_of_oneOrdinaryCorrection {E J : Endpoint source}
    (empty : E.path = []) (offset : ℕ → Space (E.n + E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (fixedFree : ∀ a (i : Fin E.k), offset a (Fin.natAdd E.n i) = 0)
    (oldRoom : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    (primitive : Retention (E.adjustCoordinates offset small fixed oldRoom).first J) (sub : ℕ → ℕ) :
    RetestFiniteRecipeDetermined (E.adjustCoordinates offset small fixed oldRoom) J primitive sub := by
  intro matched _
  have original : (E.adjustCoordinates offset small fixed oldRoom).first = E :=
    (E.first_adjustCoordinates offset small fixed oldRoom).trans (by simp [Endpoint.first, empty])
  let p : Retention E J := original ▸ primitive
  obtain ⟨initial, nodes, freeNodes⟩ :=
    Retention.transport_primitive original primitive sub matched.1
  obtain ⟨chooseNew, grow, newRegime, _⟩ :=
    p.liftOrdinaryCorrection initial.2.2.2.1 offset small fixedFree
  let D := J.selectAnchors chooseNew grow
  let q := p.selectRefined grow
  let new (a : ℕ) : Space (D.n + D.k) := p.liftCorrection (offset (sub (chooseNew a)))
  have newSmall : Tendsto new atTop (𝓝 0) :=
    p.liftCorrection_tendsto (small.comp (initial.2.2.2.1.1.comp grow).tendsto_atTop)
  have newFixed : ∀ a i, new a (Fin.natAdd D.n (D.oldFree i)) = 0 :=
    fun a i => p.liftCorrection_fixedOriginal _ (fixed (sub (chooseNew a))) i
  have newRoom : RegimeAt (D.slots 0).core (fun a => D.anchors.point a + new a) := newRegime
  have adjustedFree (a : ℕ) : D.field.freeInput (newRoom.choose.point a) =
      D.field.freeInput (D.anchors.point a) := by
    have freeZero := p.liftCorrection_preservesFree (offset (sub (chooseNew a)))
      (fixedFree (sub (chooseNew a)))
    funext i
    rw [newRoom.choose_spec]
    change D.anchors.point a (Fin.natAdd D.n i) +
      p.liftCorrection (offset (sub (chooseNew a))) (Fin.natAdd D.n i) = D.anchors.point a (Fin.natAdd D.n i)
    rw [show p.liftCorrection (offset (sub (chooseNew a))) (Fin.natAdd D.n i) = 0 from congrFun freeZero i,
      add_zero]
  have chronology := p.chronological_initialSelect grow initial
  have within : q.CorrectionRoom newRoom.choose.point :=
    q.correctionRoom_of_fixedFree chronology.1 _ adjustedFree
  have shift : ∀ᶠ a in atTop, q.project (new a) = offset ((sub ∘ chooseNew) a) :=
    Eventually.of_forall fun a => p.project_liftCorrection (offset (sub (chooseNew a)))
  let corrected := D.adjustCoordinates new newSmall newFixed newRoom
  let out := q.adjustCoordinates small newSmall fixed newFixed oldRoom newRoom
  have first : corrected.first = J :=
    (D.first_adjustCoordinates new newSmall newFixed newRoom).trans
      ((J.first_selectAnchors chooseNew grow).trans (by simp [Endpoint.first, initial.2.1]))
  refine ⟨matched.1.receipt, corrected.reached _ ⟨first, out, sub ∘ chooseNew, ?_, ?_⟩⟩
  · refine ⟨nodes.symm, freeNodes.symm, matched.1.2.2.1, ?_⟩
    change J.n - (E.adjustCoordinates offset small fixed oldRoom).first.n = J.n - E.n
    rw [original]
  · exact q.chronological_adjustCoordinates small newSmall fixed newFixed oldRoom newRoom chronology shift within

#print axioms retestFiniteRecipeDetermined_of_oneOrdinaryCorrection

end Hilbert16.CleanRoom
