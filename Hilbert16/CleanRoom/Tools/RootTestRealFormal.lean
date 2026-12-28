import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootFloor
import Hilbert16.CleanRoom.RootInsertion
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.CorrectedPrimitiveTests
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The real and formal parts of a permitted tested root extension

The actual computed primitive test supplies the retained scalar,
scale and background formulas and the signed terminal arrays.
The comparison uses the actual test of an eligible extension.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:593–605`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} (source : RootCertificate P A)
  (pos : P.Positive) (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (S : FlagSaturation (packetOrdinaryFlag P.core A))
  (free : Fin k ↪o Fin S.freeCount)
  (eligible : FloorPlan.eligible S free) (ok : (retest source S free).isSome)

abbrev initial := (StageHistory.start (Origin.expanded (source := source) pos S free eligible ok)).endpoint

/-- The selected root test determines a retention, including its
actual limiting ordinary values. -/
def testedRetention : Retention (FloorPlan.atRoot source pos record) (initial source pos S free eligible ok) where
  node := S.oldNode
  free := free
  ordinary := S.retainedOrdinary
  slot := (OrderIso.refl _).toOrderEmbedding
  zero := rfl
  base j := congrFun (tested source S free ok).2.1 j
  original _ := rfl
  oldFree _ := rfl
  freeNode := eligible.1
  dependent := S.old_dependent
  coefficients := S.old_coefficient
  unused := S.no_new_old_terms

local notation "D" => (initial source pos S free eligible ok)
local notation "g" => (testedRetention source pos record S free eligible ok)
local notation "O" => (FloorPlan.atRoot source pos record)

theorem testedRetention_domain (x : Space ((D).n+(D).k)) (hx : x ∈ (D).field.core.realDomain) :
    (g).project x ∈ (O).field.core.realDomain := (tested source S free ok).2.2.1 x hx |>.1

theorem testedRetention_background (x : Space ((D).n+(D).k)) (hx : x ∈ (D).field.core.realDomain) (i : Fin (O).m) :
    (D).field.core.realBackgroundFunction x ((g).node i) = (O).field.core.realBackgroundFunction ((g).project x) i :=
  ((tested source S free ok).2.2.1 x hx).2.2.2 i |>.2

theorem testedRetention_commonReal : (g).CommonReal := by
  intro x hx _
  obtain ⟨prior,_,actual,scale⟩ := (tested source S free ok).2.2.1 x hx
  refine ⟨rfl,fun i => ?_,fun _ => ?_⟩
  · exact (congrFun (RealPacketField.scale_eq_real (field source S free ok) x hx) (S.oldNode i)).trans (scale i).1
  · exact (congrArg Complex.re actual).trans (Complex.ofReal_re _)

theorem testedRetention_same : (g).SameStage (clock source S free ok) := by
  have test := tested source S free ok
  have scalar := test.2.2.1
  have array := test.2.2.2.1.1
  refine ⟨clock_strict _ _ _ _,Eventually.of_forall (hit _ _ _ _),Eventually.of_forall (fun _ => rfl),?_,fun _ => array⟩
  obtain ⟨r,hr,covered⟩ := FloorPlan.on_product (anchors source S free ok)
  refine ⟨r,hr,?_⟩
  filter_upwards [covered] with a ha
  obtain ⟨ε,pe,inside⟩ := ha
  refine ⟨ε,pe,fun x ord near => ?_⟩
  have hx := inside x ord near
  obtain ⟨prior,_,actual,scale⟩ := scalar x hx
  refine ⟨hx,prior,rfl,fun i => ?_,fun _ => ?_⟩
  · exact (congrFun (RealPacketField.scale_eq_real (field source S free ok) x hx) (S.oldNode i)).trans (scale i).1
  · exact (congrArg Complex.re actual).trans (Complex.ofReal_re _)

#print axioms testedRetention
#print axioms testedRetention_domain
#print axioms testedRetention_background
#print axioms testedRetention_commonReal
#print axioms testedRetention_same

end Hilbert16.CleanRoom.Refinement
