import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Forward evaluations whose preparation may add derivative words

The ordinary jets of a packet are evaluated from the packet's own tests: a
jet along a word `w` has, along a word `v`, the packet's jets along `w ++ v`.
Its preparation therefore adds derivative words (and raises the jet and
Taylor orders) and keeps every other control. The growth and bounds
transports are those of prepared evaluation maps: they quantify over base
requests refined by the prepared request, so the base estimates along the
added words are available. A prepared evaluation map is such a loose map.
Source: 04-calculus.tex:95–127,245–313,356–402.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A preparation that may add derivative words and raise the jet and Taylor
orders, keeping every other control. -/
structure RequestControlsLoose (A B : PacketRequest m n k b) : Prop where
  retainedJoins : A.retainedJoins = B.retainedJoins
  derivatives : B.derivatives ⊆ A.derivatives
  minimumSideWeight : A.minimumSideWeight = B.minimumSideWeight
  maximumJoinEpsilon : A.maximumJoinEpsilon = B.maximumJoinEpsilon
  normalizations : A.normalizations = B.normalizations
  jetOrder : B.jetOrder ≤ A.jetOrder
  taylorOrder : B.taylorOrder ≤ A.taylorOrder
  backstep : A.backstep = B.backstep
  angularBufferPowers : A.angularBufferPowers = B.angularBufferPowers
  safeIntervalLength : A.safeIntervalLength = B.safeIntervalLength
  collarWindowConstant : A.collarWindowConstant = B.collarWindowConstant

theorem RequestControlsLoose.of_controlsSame {A B : PacketRequest m n k b} (h : A.ControlsSame B) :
    RequestControlsLoose A B :=
  ⟨h.retainedJoins, h.derivatives.ge, h.minimumSideWeight, h.maximumJoinEpsilon, h.normalizations,
    h.jetOrder.ge, h.taylorOrder.ge, h.backstep, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant⟩

theorem RequestControlsLoose.refl (A : PacketRequest m n k b) : RequestControlsLoose A A :=
  .of_controlsSame (PacketRequest.ControlsSame.refl A)

theorem RequestControlsLoose.trans {A B D : PacketRequest m n k b} (h₁ : RequestControlsLoose A B)
    (h₂ : RequestControlsLoose B D) : RequestControlsLoose A D :=
  ⟨h₁.retainedJoins.trans h₂.retainedJoins, h₂.derivatives.trans h₁.derivatives,
    h₁.minimumSideWeight.trans h₂.minimumSideWeight, h₁.maximumJoinEpsilon.trans h₂.maximumJoinEpsilon,
    h₁.normalizations.trans h₂.normalizations, h₂.jetOrder.trans h₁.jetOrder,
    h₂.taylorOrder.trans h₁.taylorOrder, h₁.backstep.trans h₂.backstep,
    h₁.angularBufferPowers.trans h₂.angularBufferPowers,
    h₁.safeIntervalLength.trans h₂.safeIntervalLength,
    h₁.collarWindowConstant.trans h₂.collarWindowConstant⟩


end Hilbert16.Blueprint
