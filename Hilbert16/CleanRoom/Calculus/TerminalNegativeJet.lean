import Hilbert16.AnalyticOperations.TerminalCleanup.Pending.NegativeCoefficient
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.SelectedCleanup
import Hilbert16.ExponentialMonomial.Pending.OrdinaryCoefficientRoomZero
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ActualInputs.CleanupCorrection
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.FormalArray
/-! # Vanishing of the actual negative children at the terminal band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {Tag : Type} {d n k : ℕ} {F : FlagSignature (d + 1) k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected negative leaf at the terminal zero prefix vanishes
throughout its genuine ordinary coefficient room.
Source: `04-calculus.tex:95–109,494–537`. -/
theorem terminalNegativeChild_value_eq_zero (positive : C.tree.array.IsPositive)
    (sign : Bool) {a : ℝ} (negative : a < 0) (V : OrdinaryRoom n b)
    (fits : V.larger ⊆ (C.coefficient sign (Fin.snoc (0 : Space d) a)).domain)
    (rep : (C.raw sign (PacketLabel.child (Fin.last d) 0 a)).Representative)
    {x : ComplexSpace (n + k)}
    (raw : x ∈ (C.raw sign (PacketLabel.child (Fin.last d) 0 a)).domain rep)
    (ordinary : (fun j => x (Fin.castAdd k j)) ∈ V.larger) :
    (C.raw sign (PacketLabel.child (Fin.last d) 0 a)).value rep x = 0 := by
  let ν : Space (d + 1) := Fin.snoc (0 : Space d) a
  have zero := Hilbert16.AnalyticOperations.terminal_negative_coefficient C.tree.array positive sign a negative
  have values := Hilbert16.ExponentialMonomial.ordinaryCoefficient_zero_on_room
    (C.coefficient sign ν) V fits zero
  exact (C.terminal_identity sign ν rep x raw (fits ordinary)).trans (values ordinary)

/-- At the terminal band, a negative child of the zero prefix has
identically zero actual raw germ on each paid target in its ordinary
coefficient room. Thus every independent weighted jet of that child
vanishes at each point of the selected evaluation domain.
Source: `04-calculus.tex:95–109,494–537,569–586`. -/
theorem terminalNegativeChild_jet_eq_zero (positive : C.tree.array.IsPositive)
    {Q : PacketRequest (d + 1) n k b} (P : PlannedPacketRequest C Q)
    {T : PacketTest F n b P.working} (E : PacketEvaluation C T)
    (t : TransitionRequest (d + 1)) (ht : t ∈ P.working.transitions)
    (last : t.band = Fin.last d) (zeroPrefix : t.prefixValues = 0)
    (a : ℝ) (term : a ∈ (P.truncation t ht).terms) (negative : a < 0)
    (fits : P.working.ordinary.larger ⊆ (C.coefficient t.sign (Fin.snoc (0 : Space d) a)).domain)
    (word : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (inside : z ∈ (T.geometry.room t.sign t.band).fringe)
    (domain : z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a)) :
    transitionChildJet E t a word z = 0 := by
  obtain ⟨sign, band, α, budget⟩ := t
  change band = Fin.last d at last
  subst band
  change α = 0 at zeroPrefix
  subst α
  let t : TransitionRequest (d + 1) := ⟨sign, Fin.last d, 0, budget⟩
  let ν : Space (d + 1) := Fin.snoc (0 : Space d) a
  obtain ⟨r, jets⟩ := (E.raw sign (PacketLabel.child t.band 0 a)).sample_representative domain
  let raw := C.raw sign (PacketLabel.leaf (d + 1) ν)
  let projection : ComplexSpace (n + k) → ComplexSpace n := fun x j => x (Fin.castAdd k j)
  let W := raw.domain r.representative ∩ projection ⁻¹' P.working.ordinary.larger
  have openW : IsOpen W :=
    (raw.domain_open _).inter (P.working.ordinary.larger_open.preimage
      (continuous_pi fun j => continuous_apply (Fin.castAdd k j)))
  have hit : T.input z ∈ W := by
    refine ⟨r.contains, ?_⟩
    simpa only [projection, mem_preimage, PacketTest.input, Fin.append_left] using
      (T.room_ordinary_range inside.1).2
  have same : raw.value r.representative =ᶠ[𝓝 (T.input z)] (fun _ => 0) := by
    filter_upwards [openW.mem_nhds hit] with x hx
    exact terminalNegativeChild_value_eq_zero positive sign negative P.working.ordinary fits
      r.representative hx.1 hx.2
  apply transitionChildJet_zero_of_raw
  intro w _
  rw [jets w]
  change complexIndependentJet w (raw.value r.representative) (T.input z) = 0
  rw [(complexIndependentJet_eventuallyEq same w).eq_of_nhds]
  cases w with
  | nil => rfl
  | cons a rest =>
    exact Hilbert16.PacketCalculus.complexIndependentJet_const (a :: rest) 0 (T.input z)
      (List.cons_ne_nil _ _)

#print axioms terminalNegativeChild_value_eq_zero
#print axioms terminalNegativeChild_jet_eq_zero

end Hilbert16.CleanRoom
