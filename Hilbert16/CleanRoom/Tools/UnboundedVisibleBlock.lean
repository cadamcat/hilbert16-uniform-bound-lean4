import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedPhysicalCenter
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.MeasuredCenterNear
import Hilbert16.CleanRoom.Tools.NormalizedVisibleBlock
import Hilbert16.CleanRoom.Tools.PaddedEndpoint
import Hilbert16.CleanRoom.Tools.PairedCorrectionSuffix
import Hilbert16.CleanRoom.Tools.QuietKeepsRoom
import Hilbert16.CleanRoom.Tools.RealizationSelectTail
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.ScalingRegrouping
import Hilbert16.CleanRoom.Tools.UnboundedCenterRatio
import Hilbert16.CleanRoom.Tools.UnboundedResponse
import Hilbert16.CleanRoom.Tools.UnboundedResponseMembers
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.VisibleChart
/-! # The block of the closed members of the visible center at unbounded ratio

The block of the members is the visible response of the center, normalized to a
start whose tail after the section of the parent holds selections only, read with
its scalings as their widths and padded with a selection before each correction.
Its start is closed without quiet stores, ends with a section followed by
selections and pairs the parents before the center sections; its hits are a
selection of the hits of the response; it keeps the room about its final anchors.
Replayed on an admitted strict closed realization of its start with one added
input of either kind, it is a measured center at every record accuracy, with powers
fixed before the accuracy, for a regular width whose logarithm is comparable with
that of the transverse value along the hits and whose value at the corrected hits
with the missed input of the realization is at least half the transverse value:
at unbounded ratio the scalar is small against the power of that floor.
Source: `05-elimination.tex:233–262,383–401,636–673,818–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

set_option backward.isDefEq.respectTransparency false in
/-- A start anchored at its hits stays anchored on the padded endpoint. -/
theorem Segment.ReferenceAligned.padded {Z I E : Endpoint source} {C : Segment Z I E}
    (h : C.ReferenceAligned) : C.padded.ReferenceAligned := by
  have hi := C.earlier.padAfter_indexAt (depth := I.path.length) le_rfl
  have hm := C.earlier.padAfter_inputAt (depth := I.path.length) le_rfl
  filter_upwards [h] with a ha
  show I.inputAt (E.padAfter I.path.length) (C.earlier.padAfter le_rfl) (E.anchors.point a) =
    I.anchors.point (I.indexAt (E.padAfter I.path.length) (C.earlier.padAfter le_rfl) a)
  rw [hm, hi]
  exact ha

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- The block of the closed members of the visible center at unbounded ratio. -/
theorem unbounded_visible_block (solved : SolvedRoomCofinal source)
    (calculus : Packages.FormulaPacketClosure source) (arrays : PureSelectedGraphArrays source)
    {Z I E W J : Endpoint source} (C : Segment Z I E) {q : ℕ} {L : Layout C 0 q} (j : Fin (Z.d+1))
    (response : C.VisibleResponse j L) {θ : NumericalWidth} (seen : Visible θ (Z.samples j))
    {l : ℕ} (hl : 0 < l) {w : ℕ → ℝ} (hθ : ∀ a, θ.value a = |w a|)
    {nz : ¬ (E.slots (C.outputSlot j response.regular.1.slots)).core.tree.array.IsZero}
    (unbounded : UnboundedRatio C response.regular.1 j l w nz)
    (sect : SectionOf W J) (pick : J.Earlier Z) (tail : List Instruction)
    (steps : Z.instructions = J.instructions ++ tail) (only : ∀ i ∈ tail, i = .select) :
    ∃ (I₂ E₂ : Endpoint source) (C₂ : Segment Z I₂ E₂) (u : ℕ → ℕ) (L₂ : Layout C₂ 0 q),
      StrictMono u ∧ C₂.asThickness.padded.index = C.index ∘ u ∧ C₂.asThickness.padded.index = C₂.index ∧
      HEq L₂.records L.records ∧
      C₂.asThickness.padded.retention.Closed C₂.asThickness.padded.clock ∧
      C₂.asThickness.padded.retention.NoQuietStores ∧
      C₂.asThickness.padded.retention.SectionParents C₂.asThickness.padded.clock ∧
      Instruction.SelectTail I₂.instructions ∧ C₂.asThickness.padded.Hits ∧
      C₂.asThickness.padded.KeepsRoom (fun a => min 1 |Z.samples j (C₂.clock a)|) ∧
      (C.ReferenceAligned → C₂.asThickness.padded.ReferenceAligned) ∧
      ∀ (J₀ : Endpoint source) (p : Retention I₂ J₀) (v : ℕ → ℕ), StrictMono v →
        p.Admitted (I₂.indexAt (E₂.padAfter I₂.path.length) C₂.asThickness.padded.earlier ∘ v) →
        p.ClosedThrough (I₂.indexAt (E₂.padAfter I₂.path.length) C₂.asThickness.padded.earlier ∘ v) true →
        I₂.d = J₀.d → J₀.n + J₀.k = I₂.n + I₂.k + 1 → ∀ cJ : Fin (J₀.n + J₀.k), cJ ∉ Set.range p.position →
        ∀ ω : StageWidth J₀, ω.Regular J₀ →
          ComparableLogs (ω.current J₀ ∘ J₀.anchors.point) (θ.value ∘ (C₂.index ∘ v)) →
          (∀ᶠ c in atTop, ∀ y : Space (J₀.n + J₀.k),
            p.project y = I₂.inputAt (E₂.padAfter I₂.path.length) C₂.asThickness.padded.earlier
              ((E₂.padAfter I₂.path.length).anchors.point (v c)) →
            y cJ = J₀.anchors.point c cJ →
            θ.value (C₂.index (v c)) / 2 ≤ ω.current J₀ y) →
          ∀ order : ℕ, ∃ powers : Powers, ∀ accuracy : ℕ, Reached source fun D =>
            ∃ (M₀ : Segment Z J₀ D) (M : Layout M₀ 1 q),
              MeasuredCenterNear j C₂.asThickness.padded [] L₂.records p
                (I₂.indexAt (E₂.padAfter I₂.path.length) C₂.asThickness.padded.earlier ∘ v) v ω (2*l)
                order accuracy powers M₀ M := by
  obtain ⟨U, K, I₂, E₂, sec, C₂, u, L₂, reg₂, hrec, stores₂, closed₂, quiet₂, parents₂, instrI, _,
    bounds₂, charged₂, unit₂, hu, index₂, room₂, aligned₂⟩ :=
    C.normalized_visible_block j response sect pick tail steps only
  have tailI : Instruction.SelectTail I₂.instructions := by
    rw [instrI]
    exact Instruction.SelectTail.of_section sec (Instruction.select :: tail) (fun i hi => by
      rcases List.mem_cons.mp hi with h | h
      · exact h
      · exact only i h)
  obtain ⟨L', reg', _, _, _, _, _, _, _, _, _, indexB, _, _⟩ :=
    C₂.padded_block reg₂ j stores₂ closed₂ quiet₂ bounds₂ charged₂ unit₂
  have indexBC : C₂.asThickness.padded.index = C.index ∘ u := by
    rw [indexB, index₂]
  refine ⟨I₂, E₂, C₂, u, L₂, hu, indexBC, indexB, hrec, closed₂, quiet₂, parents₂, tailI, reg'.1,
    C₂.asThickness.padded_keepsRoom (C₂.asThickness_keepsRoom room₂),
    fun h => Segment.ReferenceAligned.padded (C := C₂.asThickness) (aligned₂ h), ?_⟩
  intro J₀ p v hv adm through count addedJ cJ hcJ ω ωreg comparable floor order
  have ratio₀ := unboundedRatio_sample_small response.regular.1 hl hθ response.unit unbounded
  have ratio : Tendsto (fun c => |Z.samples j (C₂.index (v c))| / (θ.value (C₂.index (v c)) / 2) ^ (2*l))
      atTop (𝓝 0) := by
    have comp := ratio₀.comp (hu.comp hv).tendsto_atTop
    rw [index₂]
    exact comp
  exact C₂.block_measured_center solved calculus arrays reg₂ j stores₂ closed₂ quiet₂ bounds₂ charged₂ unit₂
    seen hv adm through count addedJ hcJ ω ωreg comparable (e := 2*l)
    (δ := fun c => θ.value (C₂.index (v c)) / 2) (fun c => div_pos (θ.positive _) two_pos) floor ratio order

#print axioms Segment.ReferenceAligned.padded
#print axioms unbounded_visible_block

end Hilbert16.CleanRoom.InductionCases
