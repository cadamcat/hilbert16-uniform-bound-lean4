import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.OverlayTransportForwardFamilies
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Family
import Hilbert16.PacketCalculus.Pending.PolyForwardFamilies.Properties
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
/-! # Same-path relations for polynomial histories -/

noncomputable section

namespace Hilbert16.PacketCalculus.PolyForwardFamilies

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}
  {A : PacketTuple C s} {evalMap : ∀ i, LooseEvaluationMap C (A.core i)}
  {p : PacketPolynomial s} {D : PacketData C}
  (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)

theorem image_values
    {R Y R' : PacketRequest m n k b}
    (S : SelectedHistoryFamily (polyOrdinaryAvailability A evalMap p D reads)
      D.uniform_forward_anchors.rateConstant R)
    (S_base : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant Y)
    (himage : S_base.ImageAlong PolyHistory.baseHistory S)
    (hvals : ∀ q sign (j : Fin m) z, z ∈ ((S.family.test q).geometry.room sign j).domain →
      (S.family.test q).ordinary.value z ∈ R'.ordinary.larger)
    (q : ℕ) (sign : Bool) (j : Fin m) (z : ℂ)
    (hz : z ∈ ((S_base.family.test q).geometry.room sign j).domain) :
    (S_base.family.test q).ordinary.value z ∈ R'.ordinary.larger := by
  let V := D.availability
  let M := map (A := A) (evalMap := evalMap) (p := p)
  let V' := polyOrdinaryAvailability A evalMap p D reads
  let hq : V'.History := S.history q
  have hbase_eq : hq.baseHistory = S_base.history q := himage.1 q
  have hmem1 : z ∈ (((V.state (S_base.history q)).family.test ()).geometry.room sign j).domain :=
    selectedRoomDomain_mem_of_heq (S_base.request q) (S_base.tests q) sign j z hz
  have hstate_test : (V'.state hq).family.test () =
    ((V.state hq.baseHistory).family.test ()).weaken
      (PacketRequest.overlay_refines_right ((M.refines _).trans hq.prep_refines)) := rfl
  have hmem2 : z ∈ (((V'.state hq).family.test ()).geometry.room sign j).domain := by
    rw [hstate_test]
    rw [((V.state hq.baseHistory).family.test ()).weaken_room_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines _).trans hq.prep_refines)) rfl]
    rw [hbase_eq]
    exact hmem1
  have hmem3 : z ∈ ((S.family.test q).geometry.room sign j).domain :=
    selectedRoomDomain_mem_of_heq (S.request q).symm (S.tests q).symm sign j z hmem2
  have hval_in := hvals q sign j z hmem3
  have hval_eq1 : ((V'.state hq).family.test ()).ordinary.value z =
      (S.family.test q).ordinary.value z :=
    selectedOrdinaryValue_eq_of_heq (S.request q) (S.tests q) z
  have hval_eq2 : ((V'.state hq).family.test ()).ordinary.value z =
      ((V.state hq.baseHistory).family.test ()).ordinary.value z := by
    rw [hstate_test]
    rfl
  have hval_eq3 : ((V.state (S_base.history q)).family.test ()).ordinary.value z =
      (S_base.family.test q).ordinary.value z :=
    selectedOrdinaryValue_eq_of_heq (S_base.request q) (S_base.tests q) z
  rw [hbase_eq] at hval_eq2
  rw [← hval_eq3, ← hval_eq2, hval_eq1]
  exact hval_in

end Hilbert16.PacketCalculus.PolyForwardFamilies
