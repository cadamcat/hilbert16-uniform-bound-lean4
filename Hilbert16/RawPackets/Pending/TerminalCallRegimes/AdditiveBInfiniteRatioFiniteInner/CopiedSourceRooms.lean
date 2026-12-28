import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PowerAnnuli.Additive.BKernel.Defs
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRoomRestriction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRestriction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CentralRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.SourceKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.TwoCallGraph
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalRecords.TerminalFiniteKernelRegimes
/-! # The same independent source rooms on copied argument coordinates

Coordinate copies retain the ordinary ball, affine chamber and source
primitive. Their actual argument identities transport each clock limit.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.PowerAnnuli Hilbert16.TerminalAnnuli
open Hilbert16.TerminalRecords
open scoped Topology

def ResidualSourceKernel.copied_room {S : AdditiveBSpec} (Q : ResidualSourceKernel S)
    {D : ℕ} (slot : Fin (bDim S) ↪ Fin D)
    {y : ℕ → Space (bDim S)} (room : LargeTerminalCallRoom Q.call y)
    (z : ℕ → Space D) (hargs : ∀ n, (renameCall Q.call slot).arguments (z n) = y n) :
    LargeTerminalCallRoom (renameCall Q.call slot) z where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := by
    change Tendsto (fun n => Q.primitive.model.withoutClocks ((renameCall Q.call slot).arguments (z n)))
      atTop (𝓝 room.ordinaryLimit)
    simp_rw [hargs]
    exact room.ordinary_converges
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := by
    intro i
    obtain ⟨ε, hε, hm⟩ := room.margin i
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hm] with n hn
    change room.lower i + ε ≤ ∑ j, room.coefficient i j *
      Q.primitive.model.clock j ((renameCall Q.call slot).arguments (z n))
    rw [hargs n]
    exact hn
  regime := by
    change Tendsto (fun n => (Q.certificate.layout ((renameCall Q.call slot).arguments (z n))).2.1 /
        (Q.certificate.layout ((renameCall Q.call slot).arguments (z n))).1) atTop atTop ∧
      (Tendsto (fun n => (Q.certificate.layout ((renameCall Q.call slot).arguments (z n))).1) atTop atTop ∨
        ∃ q₀ : ℝ, 1 < q₀ ∧ Tendsto
          (fun n => (Q.certificate.layout ((renameCall Q.call slot).arguments (z n))).1) atTop (𝓝 q₀))
    simp_rw [hargs]
    exact room.regime

variable {S : AdditiveBSpec} {reference : ℝ} {χ : Space S.slow.count}
  {η : Space S.ordinaryDimension} {δ M : ℝ}
  {R : SegmentFieldRoom S reference χ η δ M}

def SegmentKernel.copied_room (Q : SegmentKernel R)
    {D : ℕ} (slot : Fin (segmentCount S) ↪ Fin D)
    {y : ℕ → Space (segmentCount S)} (room : LargeTerminalCallRoom Q.call y)
    (z : ℕ → Space D) (hargs : ∀ n, (renameCall Q.call slot).arguments (z n) = y n) :
    LargeTerminalCallRoom (renameCall Q.call slot) z where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive :=  room.radius_positive
  ordinary_converges := by
    change Tendsto (fun n => Q.primitive.model.withoutClocks ((renameCall Q.call slot).arguments (z n)))
      atTop (𝓝 room.ordinaryLimit)
    simp_rw [hargs]
    exact room.ordinary_converges
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := by
    intro i
    obtain ⟨ε, hε, hm⟩ := room.margin i
    refine ⟨ε, hε, ?_⟩
    filter_upwards [hm] with n hn
    change room.lower i + ε ≤ ∑ j, room.coefficient i j *
      Q.primitive.model.clock j ((renameCall Q.call slot).arguments (z n))
    rw [hargs n]
    exact hn
  regime := by
    change Tendsto (fun n => (layerEquiv _ _ _ ((renameCall Q.call slot).arguments (z n))).1) atTop atTop
    simp_rw [hargs]
    exact room.regime

end Hilbert16.RawPackets.AdditiveBActionNormalization
