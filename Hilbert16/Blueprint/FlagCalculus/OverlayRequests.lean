import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakeningData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Output demands on base numerical controls -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- Requests with the same numerical controls, independent of their derivative
word lists. A later history joins old and new words separately.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–39,59–63,101–109. -/
structure PacketRequest.NumericalControlsSame {m n k : ℕ} {b : Space n}
    (A B : PacketRequest m n k b) : Prop where
  /-- Retained joins are the same. Source: 03-separation.tex:197–204. -/
  retainedJoins : A.retainedJoins = B.retainedJoins
  /-- The side-weight control is the same. Source: 03-separation.tex:142–147. -/
  minimumSideWeight : A.minimumSideWeight = B.minimumSideWeight
  /-- Join precision guards are the same. Source: 03-separation.tex:197–204. -/
  maximumJoinEpsilon : A.maximumJoinEpsilon = B.maximumJoinEpsilon
  /-- Normalization demands are the same. Source: 04-calculus.tex:407–452. -/
  normalizations : A.normalizations = B.normalizations
  /-- Ordinary jet orders are the same. Source: 04-calculus.tex:46–54,101–109. -/
  jetOrder : A.jetOrder = B.jetOrder
  /-- Taylor orders are the same. Source: 04-calculus.tex:46–54. -/
  taylorOrder : A.taylorOrder = B.taylorOrder
  /-- The fixed backstep is the same. Source: 04-calculus.tex:40–54. -/
  backstep : A.backstep = B.backstep
  /-- Angular buffer demands are the same. Source: 03-separation.tex:142–147. -/
  angularBufferPowers : A.angularBufferPowers = B.angularBufferPowers
  /-- Safe-column intervals have the same length. Source: 03-separation.tex:159–172. -/
  safeIntervalLength : A.safeIntervalLength = B.safeIntervalLength
  /-- Entering-collar windows are the same. Source: 03-separation.tex:159–172. -/
  collarWindowConstant : A.collarWindowConstant = B.collarWindowConstant

/-- Forget only the equality of word lists.
Source: 04-calculus.tex:59–63,101–109. -/
def PacketRequest.ControlsSame.numerical {m n k : ℕ} {b : Space n}
    {A B : PacketRequest m n k b} (h : A.ControlsSame B) : A.NumericalControlsSame B where
  retainedJoins := h.retainedJoins
  minimumSideWeight := h.minimumSideWeight
  maximumJoinEpsilon := h.maximumJoinEpsilon
  normalizations := h.normalizations
  jetOrder := h.jetOrder
  taylorOrder := h.taylorOrder
  backstep := h.backstep
  angularBufferPowers := h.angularBufferPowers
  safeIntervalLength := h.safeIntervalLength
  collarWindowConstant := h.collarWindowConstant

/-- Overlay the output request's finite demands, including its derivative
words, onto the base numerical controls, ordinary room and ordinary domain requirements (when the
output request refines the base, as in every overlay of a prepared request, the base list
contains the output's; keeping the base's makes overlays absorb: `R.overlay (S.overlay Q)` is
`R.overlay Q`, which the composite transports read).
Source: 04-calculus.tex:46–77,59–63,101–109,245–313. -/
def PacketRequest.overlay {m n k : ℕ} {b : Space n}
    (S Q : PacketRequest m n k b) : PacketRequest m n k b :=
  { Q with
    transitions := S.transitions
    domainUses := S.domainUses
    labels := S.labels
    derivatives := S.derivatives
    derivatives_sublist := S.derivatives_sublist }

/-- Overlaying finite demands keeps all numerical controls.
Source: 04-calculus.tex:34–39,59–63. -/
def PacketRequest.overlay_controls {m n k : ℕ} {b : Space n}
    (S Q : PacketRequest m n k b) : (S.overlay Q).NumericalControlsSame Q :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Hilbert16.Blueprint
