import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.FarSequence
import Hilbert16.CleanRoom.Calculus.SheetFamily
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SlowCharts
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Room
import Hilbert16.RequestRooms.AngularRooms
/-! # Families over the trials of a pulled chart

Strip tests may start later. The real backgrounds of a chart with slow backgrounds have bounded jets along the
trials of a family, beyond one common threshold. A family whose real inputs lie in the real room of a chart pulled
back along the graph of the recorded sheets, with the real backgrounds of that chart as references, is served by the
graph.
Source: `04-calculus.tex:36–77,223–241,663–694,795–855`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- An ordinary test from a later start. -/
def OrdinaryTest.restart {n : ℕ} {b : Space n} {N : ℕ} (O : OrdinaryTest n b N) (s : ℝ) (le : O.start ≤ s) :
    OrdinaryTest n b N :=
  { O with
    start := s
    forward_domain := fun z past narrow => O.forward_domain z (le.trans_lt past) narrow }

/-- Strip tests from later starts. -/
def StripTests.restart {n : ℕ} {b : Space n} {ι : Type} (O : StripTests n b ι) (start : ι → ℝ)
    (le : ∀ i, O.start i ≤ start i) : StripTests n b ι where
  width := O.width
  width_positive := O.width_positive
  value := O.value
  reference := O.reference
  start := start
  test N i := OrdinaryTest.restart (O.test N i) (start i) ((O.test_start N i).le.trans (le i))
  test_value N i := O.test_value N i
  test_reference N i := O.test_reference N i
  test_start _ _ := rfl
  test_domain N i := O.test_domain N i
  test_width N i := O.test_width N i
  bound := O.bound
  bound_positive := O.bound_positive
  value_bound := O.value_bound
  slope_bound := O.slope_bound
  jetBound := O.jetBound
  jet_bound := O.jet_bound

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The real backgrounds of a chart with slow backgrounds have bounded jets along the trials of a family beyond one
common threshold. Source: `04-calculus.tex:46–57,663–694`. -/
theorem SlowBackgrounds.trialJets {C : PacketCore Tag F n b} (slow : SlowBackgrounds C) (J : ℕ) :
    ∃ (near : Set (ComplexSpace n)) (jets : ℕ), RealNeighbourhood C near ∧
      ∀ {n₁ : ℕ} {b₁ : Space n₁} {R₁ : PacketRequest m n₁ k b₁} {ι : Type} (A : ControlledPacketTests F b₁ R₁ ι),
        jets ≤ R₁.jetOrder → jets ≤ R₁.taylorOrder → (∀ i, TunedFreeRules (A.test i).path) →
        ∀ {near' : Set (ComplexSpace n)} {order : ℕ} (Y : FrameTrials C near' order A), Y.box ⊆ near →
          ∃ (M : ℝ) (H : RateThreshold m), 0 < M ∧ CommonFar A H ∧
            ∀ i (lower t : ℝ), lower < t → Y.start i ≤ lower → H.Ready (A.test i).path t →
              ∀ l a, a ≤ J → |iteratedDeriv a (fun s : ℝ => C.realBackgroundFunction
                (freePathInput (A.test i).path (Y.tests.reference i) s) l) t| ≤ M := by
  obtain ⟨near, jets, real, bounded⟩ := slow J
  refine ⟨near, jets, real, fun A hj ht tuned near' order Y held => ?_⟩
  obtain ⟨M, H, M0, common, bound⟩ := bounded A hj ht tuned (Y.tests.restart Y.start Y.tests_started) Y.box
    Y.box_compact held Y.range Y.slow
  refine ⟨M, H, M0, common, fun i lower t past late ready l a small => ?_⟩
  refine bound i lower t past ((Y.start_after i).trans late) late (fun s hs => ?_) ready l a small
  have h := ((C.real_domain_product _).mp (Y.real_room i s (late.trans_lt hs))).2
  simpa only [freePathInput, Fin.append_right] using h

variable {q : ℕ} {u : Space q} {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {W : WideChart S.context} {X : WideSquare S W} {L : OrdinaryImplicitLimit P} {weight : ℝ}

namespace SheetGraph

variable (G : SheetGraph X L weight)

/-- A family whose real inputs lie in the real room of a chart pulled back along the graph, with the real
backgrounds of that chart as references, is served by the graph.
Source: `04-calculus.tex:36–57,223–241,795–811`. -/
theorem family_of_pulled {Q : RealPacketField Tag F (n + q) (Fin.append b u)} {Z : PacketCore G.graph.Lift F n b}
    (slot : Stage.PulledSlot G.graph Q Z) {R : PacketRequest m n k b} {κ : Type} (B : ControlledPacketTests F b R κ)
    (tuned : ∀ a, TunedFreeRules (B.test a).path)
    (real : ∀ a (t : ℝ), (B.test a).workingAnchor - R.backstep ≤ t →
      packetRealSourcePath (B.test a) t ∈ Z.realDomain ∧
        (B.test a).path.referenceBackground t = Z.realBackgroundFunction (packetRealSourcePath (B.test a) t))
    (angular : B.InAngularRooms) (taylor : Nonempty (OrdinaryTaylorControl B R.taylorOrder))
    (powers : ∀ a, (B.test a).geometry.sidePower ≤ G.outer) : G.Family B where
  tuned := tuned
  references a t cut _ := by
    rw [(real a t cut).2]
    exact slot.realBackground (real a t cut).1
  free a t cut := by
    have hy := (real a t cut).1
    have source := G.graph.source_room _ (slot.room hy).1 (slot.room hy).2
    rw [G.source] at source
    simp only [productSet, mem_setOf_eq] at source
    exact source.2.1
  angular := angular
  taylor := taylor
  powers := powers

end SheetGraph

end Hilbert16.CleanRoom
