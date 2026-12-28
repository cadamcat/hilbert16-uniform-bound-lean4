import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Bounds
import Hilbert16.OrdinaryPacketPackages.Affine.DifferentiatedData
import Hilbert16.OrdinaryPacketPackages.Affine.Formulas
import Hilbert16.OrdinaryPacketPackages.Passive.Atoms
import Hilbert16.OrdinaryPacketPackages.Passive.Bounds
import Hilbert16.OrdinaryPacketPackages.Passive.Core
import Hilbert16.OrdinaryPacketPackages.Passive.LiftData
import Hilbert16.OrdinaryPacketPackages.Passive.Plans
import Hilbert16.OrdinaryPacketPackages.Passive.PushFacts
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveFormulaFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveLossFacts
import Hilbert16.OrdinaryPacketPackages.Pending.PassiveTransitionFacts
/-!
# Differentiated bounds of a lifted family

The differentiated bounds of an old family carry over to a passive family lift
with the same fixed normalization, join weight, reserve and numerical loss tails. Background
transitions keep the old truncations (`passiveTruncation`), so planned
background truncations are preserved literally; normalizations are the lifted
old normalization evaluations.
Source: 03-separation.tex:187–204; 04-calculus.tex:101–127,141–158,407–489,
1089–1144.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint
open Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n q k : ℕ} {F : FlagSignature m k}
  {b : Space n} {r : Space q} {P : RealPacketField Tag F n b}
  {W : PacketRequest m n k b} {ι : Type} {B : ControlledPacketTests F b W ι}
  {R : PacketRequest m (n + q) k (Fin.append b r)}

/-- A lifted background transition: the old truncation, the lifted evaluations. -/
def passiveLiftBackgroundTransition (L : PassiveFamilyLift r B R)
    (E : ∀ i, PacketEvaluation P.core (B.test i)) {l : Fin m} {sign : Bool} {j : Fin m}
    {M : ℝ} {H : RateThreshold m} {K : ℝ} (T : UniformBackgroundTransition B E l sign j M H K)
    (hK : 0 < K) : UniformBackgroundTransition L.family (L.evaluation E) l sign j M H K where
  truncation := passiveTruncation r T.truncation
  cutoff_positive := T.cutoff_positive
  truncation_terms := T.truncation_terms
  evaluation i := passiveLiftFormulaEvaluation (L.lift i) (E i) _
    (pure_backgroundTransition _ _ _ _)
    (castFormulaEvaluation ((passiveFormulaFacts P q r).backgroundTransition _ _ _ _).symm
      ((T.evaluation i).restrict fun z hz =>
        ⟨hz.1, (sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩))
  estimate := (passiveTransitionFacts L E).background T hK
  zero_child := (passiveTransitionFacts L E).background_zero_child T

/-- A lifted background-label transition: the old truncation, the lifted
evaluations. -/
def passiveLiftBackgroundLabelTransition (L : PassiveFamilyLift r B R)
    (E : ∀ i, PacketEvaluation P.core (B.test i)) {l : Fin m} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} {H : RateThreshold m} {K : ℝ}
    (T : UniformBackgroundLabelTransition B E l sign j α M H K) (hK : 0 < K) :
    UniformBackgroundLabelTransition L.family (L.evaluation E) l sign j α M H K where
  truncation := passiveTruncation r T.truncation
  truncation_terms := T.truncation_terms
  evaluation i := passiveLiftFormulaEvaluation (L.lift i) (E i) _
    (pure_backgroundLabelTransition _ _ _ _ _)
    (castFormulaEvaluation ((passiveFormulaFacts P q r).backgroundLabelTransition _ _ _ _ _).symm
      ((T.evaluation i).restrict fun z hz =>
        ⟨hz.1, (sub_le_sub_right (L.lift i).anchor_eq.le W.backstep).trans hz.2.1, hz.2.2⟩))
  estimate := (passiveTransitionFacts L E).label T hK

/-- The differentiated bounds of an old family, lifted to a passive family
lift with the same constants, sources, numerical loss tails and truncations. -/
def passiveLiftDifferentiatedBounds (L : PassiveFamilyLift r B R)
    (E : ∀ i, PacketEvaluation P.core (B.test i)) (DB : DifferentiatedPacketBounds B E) :
    DifferentiatedPacketBounds L.family (L.evaluation E) :=
  let facts := passiveLossFacts L E DB
  { passiveLiftUniformBounds L E DB.toUniformPacketBounds with
    fixedSourceLossData := passiveLiftFixedSourceLossData L E DB facts.join_precision_room
    sourceLossEvent := facts.sourceLossEvent
    background_transition := fun l sign j t ht matchAt =>
      passiveLiftBackgroundTransition L E (DB.background_transition l sign j t ht matchAt)
        DB.constant_positive
    background_label_transition := fun l sign j α t ht hα hl =>
      passiveLiftBackgroundLabelTransition L E
        (DB.background_label_transition l sign j α t ht hα hl) DB.constant_positive
    differentiated_background_join := facts.differentiated_background_join }

end Hilbert16.OrdinaryPacketPackages
