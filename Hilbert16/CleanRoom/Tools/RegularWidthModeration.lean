import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CommonModerate
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FlagWidth
import Hilbert16.CleanRoom.HitPureWidth
import Hilbert16.CleanRoom.OrdinaryCharge
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
/-! # The common generators in a subsequent regular-width realization

The order of flag scales determines moderation of a monomial in a
strict width. Removing the regular unit gives a pure monomial,
whose moderation is invariant under the change of actual regime.
Reinstate the same regular unit on the new chart, and compare the
width to the prescribed reference width by a fixed power.
Source: `05-elimination.tex:120–175,419–423,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint.Earlier

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {I E Z : Endpoint source} {w : StageWidth I} {γ : Space I.m}

/-- The moderation of an earlier generator in a regular width
transfers to every actual later regime of that width. -/
theorem width_moderate_transfer (h : I.Earlier E) (g : I.Earlier Z)
    (calculus : Packages.FormulaPacketClosure source) (reg : w.Regular I)
    (paid : Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point)
      (w.current I ∘ I.inputAt E h ∘ E.anchors.point)) :
    Factors.moderate γ (I.field.scale ∘ I.inputAt Z g ∘ Z.anchors.point)
      (w.current I ∘ I.inputAt Z g ∘ Z.anchors.point) := by
  have pure := h.pure_width_moderate calculus reg 1 (fun _ => pow_one _) paid
  obtain ⟨N,moderate⟩ := h.transport_moderate g pure
  have powers := g.width_power_bounds calculus reg (power := 1) one_pos N
  refine ⟨N+1,?_⟩
  filter_upwards [moderate,powers] with i hi hp
  simp only [pow_one] at hp
  exact ⟨hp.2.trans hi.1,hp.2.trans hi.2⟩

/-- A fixed power comparison of the new reference width with the
actual width retains moderation of the same generator. -/
theorem width_moderate_transfer_at_reference (h : I.Earlier E) (g : I.Earlier Z)
    (calculus : Packages.FormulaPacketClosure source) (reg : w.Regular I)
    (paid : Factors.moderate γ (I.field.scale ∘ I.inputAt E h ∘ E.anchors.point)
      (w.current I ∘ I.inputAt E h ∘ E.anchors.point))
    {ρ : ℕ → ℝ} (power : ℕ)
    (comparison : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i^power ≤ w.current I (I.inputAt Z g (Z.anchors.point i))) :
    Factors.moderate γ (I.field.scale ∘ I.inputAt Z g ∘ Z.anchors.point) ρ := by
  obtain ⟨N,test⟩ := h.width_moderate_transfer g calculus reg paid
  refine ⟨power*N,?_⟩
  filter_upwards [test,comparison] with i hi hc
  have bound : ρ i^(power*N) ≤ (w.current I (I.inputAt Z g (Z.anchors.point i)))^N := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_pos hc.1 _).le hc.2 _
  exact ⟨bound.trans hi.1,bound.trans hi.2⟩

#print axioms width_moderate_transfer
#print axioms width_moderate_transfer_at_reference

end Hilbert16.CleanRoom.Endpoint.Earlier
