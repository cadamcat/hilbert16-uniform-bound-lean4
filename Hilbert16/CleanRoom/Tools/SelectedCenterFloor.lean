import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StageMaps
import Hilbert16.CleanRoom.Tools.CoalescedReferenceClock
import Hilbert16.CleanRoom.Tools.FixedRegularReplay
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.SelectedHistoryReplay
/-! # The inherited floor on an exact selected center

Source: `05-elimination.tex:636–659,870–898`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X Z Y I V J E : Endpoint source} {r l : ℕ} {s : ℕ → ℕ} {w : ℕ → ℝ}
  {i : Fin (X.d+1)} {j : Fin (Z.d+1)} {δ θ : NumericalWidth}

/-- The selected chart reads the same scalar at the original names
and cofinal indices, even when its history was replayed. -/
theorem Endpoint.SelectedFields.samples_eq {t : ℕ → ℕ} (selection : Z.SelectedFields Y t)
    (y : Fin (Y.d+1)) (slot : y.val = j.val) : Y.samples y = Z.samples j ∘ t := by
  obtain ⟨B',H',rfl,_,points,_⟩ := selection
  have same : y = j := Fin.ext slot
  subst y
  funext a
  change (Z.slots j).value (B'.point a) = (Z.slots j).value (Z.anchors.point (t a))
  rw [points]
  rfl

/-- Inherited floor values at the selected lower block are read at the
same original hits as the prescribed ambient floor. -/
theorem selected_center_floor_clock {v : ℕ → ℕ} (selected : Z.SelectedFields Y v)
    (ambient : Segment X I V) (lower : Segment Y J E)
    (call : InductionCases.centerCall X i r (.coarse δ) Z j l s w θ)
    (inherit : InductionCases.inherited (.coarse δ) s θ)
    (a t : ℕ → ℕ) (ha : StrictMono a) (ht : StrictMono t)
    (same : ∀ q, J.index (t q) = I.index (a q)) :
    ∀ᶠ q in atTop, θ.value (v (lower.clock (t q))) = δ.value (ambient.clock (a q)) := by
  obtain ⟨δ',eq | eq,hθ⟩ := inherit
  · cases eq
  have equal : δ' = δ := by cases eq; rfl
  subst δ'
  have projection := call.1.2.2.1
  filter_upwards [ha.tendsto_atTop.eventually ambient.initial.reference_clock,
    ht.tendsto_atTop.eventually lower.initial.reference_clock] with q upper below
  have word : s (v (lower.clock (t q))) = ambient.clock (a q) := by
    apply X.history.strict.injective
    change X.index (s (v (lower.clock (t q)))) = X.index (ambient.clock (a q))
    calc
      _ = Z.index (v (lower.clock (t q))) := (projection _).symm
      _ = Y.index (lower.clock (t q)) := (congrFun selected.root_times _).symm
      _ = J.index (t q) := below.symm
      _ = I.index (a q) := same q
      _ = _ := upper
  rw [hθ, Function.comp_apply, word]

#print axioms Endpoint.SelectedFields.samples_eq
#print axioms selected_center_floor_clock

end Hilbert16.CleanRoom
