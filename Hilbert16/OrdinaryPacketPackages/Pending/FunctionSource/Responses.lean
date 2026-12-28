import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.CutRestriction
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.StartRestrictedGeometry
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.ComplexContinuation.FunctionEvaluations
import Hilbert16.OrdinaryPacketPackages.ComplexContinuation.FunctionPreparedEvaluations
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Bounds
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Growth
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Map
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Numerical.BoundsMetadata
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Numerical.ResponseMetadata
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Overlay
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Requests
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Retype
/-! # Planned responses with the retained finite truncations -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.FunctionSource

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Ask the base's actual room predicate on the actual retyped family. -/
def Input.familyRooms (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (I.plan P R).working ι) : Prop :=
  P.data.familyRooms (I.prepare (I.preplan P R).working) ι (retypeFamily A)

private theorem restrictStart_eq_self {path : FreePath F} (G : AngularGeometry path)
    (start : ℝ) (le_start : G.commonStart ≤ start) (at_start : start = G.commonStart) :
    G.restrictStart start le_start = G := by
  subst start
  have rooms : (G.restrictStart G.commonStart le_start).room = G.room := by
    funext sign j
    exact restrictBandRoom_eq_self _ _ (G.common_start sign j).le
      (G.common_start sign j).symm
  cases G
  unfold AngularGeometry.restrictStart restrictAngularGeometry
  congr 1

/-- Transport an old response through the explicit function evaluator.
The response uses the same finite tests, functions, threshold expressions,
primitive lifts and side parameters as its base response. -/
def Input.responseOfBaseNumerical (I : Input n b) (P : RealPacketField Tag F n b)
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (I.plan P R).working ι}
    {E : ∀ i, PacketFlagEvaluation (I.core P) (A.test i)}
    (base : FlagPacketResponse (retypeFamily A) (fun i => flagToCore (E i))) :
    {output : FlagPacketResponse A E // ResponseMetadata I P base output} :=
  let hPO := (I.basePlan P R).refines
  have geometry (i : ι) :
      ((I.overlayFamily hPO base.family).test i).geometry = (base.family.test i).geometry := by
    let T := base.family.test i
    change T.geometry.restrictStart (T.workingAnchor - (I.plan P R).working.backstep) _ =
      T.geometry
    exact restrictStart_eq_self _ _ _ T.geometry_backstep.symm
  let output : FlagPacketResponse A E :=
    { family := I.overlayFamily hPO base.family
      evaluation := fun i => I.overlayEvaluation P hPO (base.evaluation i)
      bounds := (boundsOfBase P I ι _ _ hPO base.family base.evaluation base.bounds).choose
      same_inputs := base.same_inputs
      domain_subset := fun i sign j => by
        rw [geometry i]
        exact base.domain_subset i sign j
      side_weight := base.side_weight
      side_power := base.side_power
      epsilon := base.epsilon
      contours := fun i sign j u => by
        rw [geometry i]
        exact base.contours i sign j u
      side_defining := fun i sign j => by
        rw [geometry i]
        exact base.side_defining i sign j
      cutoff_overlap := base.cutoff_overlap
      threshold := base.threshold
      threshold_expressions := base.threshold_expressions
      seed_coverage := fun i z time => coverAt_preparedOverlayEvaluation
        (ComplexContinuation.functionPreparedEvaluate_coverage I P) hPO (base.evaluation i)
        (base.seed_coverage i z time)
      retained_threshold_expressions := base.retained_threshold_expressions
      family_threshold_expressions := base.family_threshold_expressions
      family_ready := base.family_ready
      family_logarithm := fun i sign j => by
        rw [geometry i]
        exact base.family_logarithm i sign j
      full_forward_ray := fun i u hu hr sign => by
        rw [geometry i]
        exact base.full_forward_ray i u hu hr sign
      lifts := base.lifts }
  ⟨output, {
    bounds := (boundsOfBase P I ι _ _ hPO base.family base.evaluation base.bounds).choose_spec.2.2.2.2
    path := fun _ => rfl
    geometry := fun i => heq_of_eq (geometry i)
    side_weight := fun _ => rfl
    side_power := fun _ => rfl
    epsilon := fun _ _ => rfl
    start := fun i sign j => congrArg (fun G => (G.room sign j).start) (geometry i)
    collarWidth := fun _ _ _ _ => rfl }⟩

/-- The function response uses the bounds selected together with their
numerical certificate. -/
def Input.responseOfBase (I : Input n b) (P : RealPacketField Tag F n b)
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (I.plan P R).working ι}
    {E : ∀ i, PacketFlagEvaluation (I.core P) (A.test i)}
    (base : FlagPacketResponse (retypeFamily A) (fun i => flagToCore (E i))) :
    FlagPacketResponse A E :=
  (I.responseOfBaseNumerical P base).val

theorem Input.responseOfBase_transition (I : Input n b) (P : RealPacketField Tag F n b)
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (I.plan P R).working ι}
    {E : ∀ i, PacketFlagEvaluation (I.core P) (A.test i)}
    (base : FlagPacketResponse (retypeFamily A) (fun i => flagToCore (E i))) (t) (ht) :
    (((I.responseOfBase P base).bounds.transition t ht).truncation) =
      (I.plan P R).truncation t ht :=
  (boundsOfBase P I ι _ _ (I.basePlan P R).refines
    base.family base.evaluation base.bounds).choose_spec.2.2.1 t ht

theorem Input.responseOfBase_background (I : Input n b) (P : RealPacketField Tag F n b)
    {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b (I.plan P R).working ι}
    {E : ∀ i, PacketFlagEvaluation (I.core P) (A.test i)}
    (base : FlagPacketResponse (retypeFamily A) (fun i => flagToCore (E i)))
    (node sign l) (t : TransitionRequest m) (ht) (matchAt : t.Matches sign l 0) :
    (((I.responseOfBase P base).bounds.background_transition node sign l t ht matchAt).truncation) =
      (base.bounds.background_transition node sign l t
        ((I.preplan_refines_base P R).2.2.2.2.2.2.1 t ht) matchAt).truncation :=
  (boundsOfBase P I ι _ _ (I.basePlan P R).refines
    base.family base.evaluation base.bounds).choose_spec.2.2.2.1 node sign l t ht matchAt

/-- The source plan changes finite demands and ordinary rooms, while keeping
the growth controls of its original request. -/
theorem Input.preplan_growthExtension (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) : R.GrowthExtension (I.preplan P R).working :=
  ⟨(I.preplan P R).refines, rfl, Set.Subset.rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def Input.response (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (I.plan P R).working ι)
    (h : A.Covers (I.plan P R).comparisons) (hr : I.familyRooms P R ι A)
    (E : ∀ i, PacketFlagEvaluation (I.core P) (A.test i)) : FlagPacketResponse A E :=
  I.responseOfBase P
    (P.data.planned_response (I.prepare (I.preplan P R).working) ι (retypeFamily A) h hr
      (fun i => flagToCore (E i)))

theorem Input.response_growth (I : Input n b) (P : RealPacketField Tag F n b)
    (R : PacketRequest m n k b) (ι : Type)
    (A : ControlledPacketTests F b (I.plan P R).working ι)
    (h : A.Covers (I.plan P R).comparisons) (hr : I.familyRooms P R ι A)
    (E : ∀ i, PacketFlagEvaluation (I.core P) (A.test i))
    (L : PacketRequest m n k b) (hL : L.GrowthExtension R) :
    PacketLabelGrowth (I.response P R ι A h hr E).family (I.response P R ι A h hr E).evaluation L
      ((I.map P).growthTransport L
        (P.data.uniform_forward_anchors.growthBound (I.prepare L))) := by
  let S := (I.preplan P R).working
  have hLS : L.GrowthExtension S := hL.trans (I.preplan_growthExtension P R)
  have hbase := P.data.planned_growth (I.prepare S) ι (retypeFamily A) h hr
    (fun i => flagToCore (E i)) (I.prepare L) (I.prepare_growthExtension hLS)
  exact I.growthOfBase P ι S (I.basePlan P R).working (I.basePlan P R).refines
    _ _ L _ hLS hbase

end Hilbert16.OrdinaryPacketPackages.FunctionSource
