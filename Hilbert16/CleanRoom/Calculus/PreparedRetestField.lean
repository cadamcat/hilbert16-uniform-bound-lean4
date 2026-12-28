import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedRecordedLaterWords
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRebuild
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrictRefl
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestSelection
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The starting field and anchor map of a prepared retest -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint.PreparedTested

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.CleanRoom.Refinement
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {C : RealFlagCoordinates F n b} {flag : Tag = FlagLift F} {e : Presented Tag C}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  (test : PreparedTested (P := P) (A := A) flag e S free)

theorem matched : MatchedRooms S.oldNode test.regime :=
  test.rebuilt.choose_spec.choose_spec.2.2.2.2.2.1

/-- Install the datum of the rebuild at the selected refined regime.
Source: `04-calculus.tex:46–77,110–122,1107–1144`. -/
def field : RealPacketField test.tested.1 S.signature S.ordinaryCount S.flag.ordinaryLimit where
  core := test.tested.2.2.val
  data := test.matched.choose
  path_supply := test.matched.choose.pathSupply
  value := fun x => (test.tested.2.2.val.realFunction x).re
  analytic := fun x hx => (Complex.reCLM.analyticAt _).comp
    (test.tested.2.2.val.realFunction_analytic x hx)
  actual := by
    intro x hx
    rw [test.tested.2.2.val.realFunction_identity x hx,
      (test.tested.2.2.property.2.2.1 x hx).2.2.1, Complex.ofReal_re]

theorem positive : test.field.Positive :=
  test.tested.2.2.property.2.2.2.2.2.1

theorem selected : RetestSelection S.oldNode test.regime test.field.data :=
  test.matched.choose_spec.2

theorem framed : FramedAt test.field.core test.regime := by
  obtain ⟨D, index, strict, reference, frame, inside, reads, _⟩ := test.rebuilt
  exact ⟨D, index, strict, reference, frame, inside, reads⟩

/-- The selected refined field projects to the original scalar on the
full real room and hits the selected old anchors at its recorded clock.
Source: `04-calculus.tex:1107–1144` and `05-elimination.tex:233–262`. -/
def anchorMap : AnchoredPacketMap P A test.field where
  map := project S free
  analytic := by
    intro x _
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.addCases <;>
      simp only [project, Fin.append_left, Fin.append_right] <;>
      exact (ContinuousLinearMap.proj _ : Space (S.ordinaryCount + S.freeCount) →L[ℝ] ℝ).analyticAt x
  admissible x hx := (test.tested.2.2.property.2.2.1 x hx).1
  actual_pullback x hx :=
    (congrArg Complex.re (test.tested.2.2.property.2.2.1 x hx).2.2.1).trans (Complex.ofReal_re _)
  oldNode := S.oldNode
  oldFree := free.toEmbedding
  free_node := test.tested.2.2.property.1
  free_input _ _ i := Fin.append_right _ _ i
  current_scale x hx i := by
    have scale : test.field.scale x (S.oldNode i) = test.field.core.realScaleFunction x (S.oldNode i) := by
      simp only [RealPacketField.scale, dif_pos hx]
      exact (test.field.core.realScale_identity x hx (S.oldNode i)).symm
    exact scale.trans ((test.tested.2.2.property.2.2.1 x hx).2.2.2 i).1
  anchors := test.regime
  subsequence q := S.subsequence (q + test.offset)
  strictMono := S.strictMono.comp (fun _ _ lt => Nat.add_lt_add_right lt _)
  exact_hit := test.hit

/-- The prepared singleton is ready for route formation at its
selected retested field. -/
theorem ready (later : PacketRequest S.scaleCount S.ordinaryCount S.freeCount S.flag.ordinaryLimit →
    PacketRequest S.scaleCount S.ordinaryCount S.freeCount S.flag.ordinaryLimit → Prop) :
    PreparedRawReady later (fun _ : Fin 1 => test.field) :=
  ⟨PreparedRecorded.of_unguarded later test.prepared, test.positive, fun _ => PacketRestriction.refl _, fun _ => rfl⟩

#print axioms field
#print axioms anchorMap
#print axioms framed
#print axioms ready

end Hilbert16.CleanRoom.Joint.PreparedTested
