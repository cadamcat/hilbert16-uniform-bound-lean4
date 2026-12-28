import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteFlagComposition
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RowGerm
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.TargetNormalization
import Hilbert16.EliminationCharts.BackgroundEvaluation
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FlagSequences.FlagOperations
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The inserted background rows of successive prepared roots -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open scoped Topology

variable {T V W : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {D : FlagSaturation S.flag}

/-- A background added at the earlier test is still read by its
ordinary germ after a subsequent insertion. Analytic uniqueness
identifies the independently chosen prepared representatives on their
common ordinary room. Source:
`04-calculus.tex:1121–1137`; `05-elimination.tex:233–239,254–269`. -/
theorem prepared_nested_added_background {K : PacketCore V S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {L : PacketCore W D.signature D.ordinaryCount D.flag.ordinaryLimit}
    (retained : PreparedRetainedFlagChart D)
    (old : Refinement.Added S K) (new : Refinement.Added (prepared_compose_saturation S D) L)
    {i : Fin S.scaleCount} (fresh : i ∉ range S.oldNode) (dependent : i ∉ range S.signature.freeNode) :
    ∀ᶠ u in 𝓝 D.flag.ordinaryLimit, ∀ (x : Space (D.ordinaryCount + D.freeCount))
      (y : Space (S.ordinaryCount + S.freeCount)), x ∈ L.realDomain → y ∈ K.realDomain →
      packetOrdinaryInput x = u → packetOrdinaryInput y = (fun j => u (D.retainedOrdinary j)) →
      L.realBackgroundFunction x (D.oldNode i) = K.realBackgroundFunction y i := by
  have newFresh : D.oldNode i ∉ range (prepared_compose_saturation S D).oldNode := by
    rintro ⟨j, h⟩
    exact fresh ⟨j, D.oldNode.injective h⟩
  let p := coordinateSelector (𝕜 := ℝ) D.retainedOrdinary
  have pLimit : p D.flag.ordinaryLimit = S.flag.ordinaryLimit := prepared_saturation_ordinary_limit S D
  have pTends : Tendsto p (𝓝 D.flag.ordinaryLimit) (𝓝 S.flag.ordinaryLimit) := by
    rw [← pLimit]
    exact p.continuous.continuousAt.tendsto
  obtain ⟨g, hg, U, openU, memU, onOld, oldRead, _⟩ := old i fresh dependent
  obtain ⟨f, hf, V, openV, memV, onNew, newRead, _⟩ :=
    new (D.oldNode i) newFresh (D.old_dependent i dependent)
  have oldAnalytic : AnalyticAt ℝ (g ∘ p) D.flag.ordinaryLimit :=
    (pLimit.symm ▸ hg).comp (p.analyticAt _)
  have germ : f =ᶠ[𝓝 D.flag.ordinaryLimit] g ∘ p := by
    apply FloorPlan.germ_of_flag D.flag hf oldAnalytic
    filter_upwards [openV.mem_nhds memV, pTends.eventually (openU.mem_nhds memU)] with u hu oldU z hz
    have oldRoom := retained.admits _ hz
    rw [coordinatePullback_append] at oldRoom
    have newInput : packetOrdinaryInput (n := D.ordinaryCount) (k := D.scaleCount) (Fin.append u z) = u :=
      funext fun j => Fin.append_left _ _ j
    have oldInput : packetOrdinaryInput (n := S.ordinaryCount) (k := S.scaleCount)
        (Fin.append (p u) (fun j => z (D.oldNode j))) = p u :=
      funext fun j => Fin.append_left _ _ j
    have left := onNew (Fin.append u z) hz (newInput.symm ▸ hu)
    have right := onOld _ oldRoom (oldInput.symm ▸ oldU)
    calc
      f u = D.flag.backgroundValue (D.oldNode i) (Fin.append u z) :=
        (congrArg (fun t : Space D.ordinaryCount => f t) newInput.symm).trans left.symm
      _ = S.flag.backgroundValue i (coordinatePullback D.retainedOrdinary D.oldNode (Fin.append u z)) :=
        retained.background i _
      _ = g (p u) := by
        rw [coordinatePullback_append]
        exact right.trans (congrArg g oldInput)
  filter_upwards [germ] with u hu x y hx hy ordinaryX ordinaryY
  exact (newRead x hx).trans ((congrArg (fun t : Space D.ordinaryCount => f t) ordinaryX).trans
    (hu.trans ((congrArg g ordinaryY).symm.trans (oldRead y hy).symm)))

/-- Projecting the second tested flag to the original coordinates
factors through the earlier flag. Source: `02-flags.tex:94–130`;
`04-calculus.tex:1121–1137`. -/
theorem prepared_nested_retest_project {u : Fin k ↪o Fin S.freeCount} {v : Fin S.freeCount ↪o Fin D.freeCount}
    (x : Space (D.ordinaryCount + D.freeCount)) :
    Refinement.project (prepared_compose_saturation S D) (u.trans v) x =
      Refinement.project S u (coordinatePullback D.retainedOrdinary v x) := by
  rw [← Fin.append_castAdd_natAdd (f := x)]
  rw [coordinatePullback_append]
  funext j
  induction j using Fin.addCases <;> simp [Refinement.project]
  · exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ _

/-- Every retained dependent row of two nested native root tests
has the same background on their common ordinary room.
Source: `04-calculus.tex:1121–1137`; `05-elimination.tex:233–239,254–269`. -/
theorem prepared_nested_retest_backgrounds
    {C : RealFlagCoordinates F n b} {flag : T = FlagLift F} {e : Joint.Presented T C}
    {C' : RealFlagCoordinates F n b} {flag' : T = FlagLift F} {e' : Joint.Presented T C'}
    {u : Fin k ↪o Fin S.freeCount} {v : Fin S.freeCount ↪o Fin D.freeCount}
    (old : Joint.PreparedTested (P := P) (A := A) flag e S u)
    (new : Joint.PreparedTested (P := P) (A := A) flag' e' (prepared_compose_saturation S D) (u.trans v))
    (retained : PreparedRetainedFlagChart D) :
    ∀ᶠ t in 𝓝 D.flag.ordinaryLimit,
      ∀ i, i ∉ range S.signature.freeNode → ∀ (x : Space (D.ordinaryCount + D.freeCount)),
      let y := coordinatePullback D.retainedOrdinary v x
      x ∈ new.field.core.realDomain → y ∈ old.field.core.realDomain → packetOrdinaryInput x = t →
      new.field.core.realBackgroundFunction x (D.oldNode i) = old.field.core.realBackgroundFunction y i := by
  apply eventually_all.mpr
  intro i
  by_cases kept : i ∈ range S.oldNode
  · obtain ⟨j, rfl⟩ := kept
    refine Eventually.of_forall fun _ _ x hx hy _ => ?_
    have newRead := ((new.tested.2.2.property.2.2.1 x hx).2.2.2 j).2
    have oldRead := ((old.tested.2.2.property.2.2.1 _ hy).2.2.2 j).2
    exact newRead.trans ((congrArg (fun y => P.core.realBackgroundFunction y j)
      (prepared_nested_retest_project x)).trans oldRead.symm)
  · by_cases dependent : i ∉ range S.signature.freeNode
    · have oldAdded := old.tested.2.2.property.2.2.2.1.2
      have newAdded := new.tested.2.2.property.2.2.2.1.2
      filter_upwards [prepared_nested_added_background retained oldAdded newAdded kept dependent] with t ht
      intro _ x
      dsimp only
      intro hx hy input
      have ordinary : packetOrdinaryInput (coordinatePullback D.retainedOrdinary v x) =
          fun j => t (D.retainedOrdinary j) := by
        conv_lhs => rw [← Fin.append_castAdd_natAdd (f := x)]
        rw [coordinatePullback_append]
        funext j
        exact (Fin.append_left _ _ _).trans (congrFun input (D.retainedOrdinary j))
      exact ht x _ hx hy input ordinary
    · exact Eventually.of_forall fun _ h => (dependent h).elim

private theorem prepared_nested_retained_row (i : Fin S.scaleCount)
    (dependent : i ∉ range S.signature.freeNode) (z : Space D.scaleCount) :
    ∑ j, D.signature.coefficient (D.oldNode i) j * z j =
      ∑ j, S.signature.coefficient i j * z (D.oldNode j) := by
  classical
  let inserted := Finset.univ.map D.oldNode.toEmbedding
  calc
    _ = ∑ j ∈ inserted, D.signature.coefficient (D.oldNode i) j * z j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ inserted)
      intro j _ outside
      have fresh : j ∉ range D.oldNode := by
        rintro ⟨l, rfl⟩
        exact outside (Finset.mem_map.mpr ⟨l, Finset.mem_univ _, rfl⟩)
      rw [D.no_new_old_terms i dependent j fresh, zero_mul]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro j _
      change D.signature.coefficient (D.oldNode i) (D.oldNode j) * z (D.oldNode j) = _
      rw [D.old_coefficient i dependent j]

/-- In the common room of two nested native root tests, the free
coordinates and the retained background rows identify all of the old
scales by triangular uniqueness.
Source: `02-flags.tex:94–130`; `05-elimination.tex:233–239,254–269`. -/
theorem prepared_nested_retest_scales
    {C : RealFlagCoordinates F n b} {flag : T = FlagLift F} {e : Joint.Presented T C}
    {C' : RealFlagCoordinates F n b} {flag' : T = FlagLift F} {e' : Joint.Presented T C'}
    {u : Fin k ↪o Fin S.freeCount} {v : Fin S.freeCount ↪o Fin D.freeCount}
    (old : Joint.PreparedTested (P := P) (A := A) flag e S u)
    (new : Joint.PreparedTested (P := P) (A := A) flag' e' (prepared_compose_saturation S D) (u.trans v))
    (eligible : FloorPlan.eligible D v) (retained : PreparedRetainedFlagChart D) :
    ∀ᶠ t in 𝓝 D.flag.ordinaryLimit,
      ∀ (x : Space (D.ordinaryCount + D.freeCount)),
      let y := coordinatePullback D.retainedOrdinary v x
      x ∈ new.field.core.realDomain → y ∈ old.field.core.realDomain → packetOrdinaryInput x = t →
      ∀ i, new.field.scale x (D.oldNode i) = old.field.scale y i := by
  filter_upwards [prepared_nested_retest_backgrounds old new retained] with t same
  intro x
  dsimp only
  intro hx hy input
  let y := coordinatePullback D.retainedOrdinary v x
  let Q : RealPacketField new.tested.1 D.signature D.ordinaryCount D.flag.ordinaryLimit := new.field
  have room : x ∈ Q.core.realDomain := hx
  let z : Space S.scaleCount := fun i => Q.core.realScaleFunction x (D.oldNode i)
  let w : Space S.scaleCount := old.field.core.realScaleFunction y
  have eq : z = w := by
    apply triangular_scale_unique z w (old.field.core.realBackgroundFunction y)
    · intro i
      dsimp only [z]
      rw [Q.core.realScale_identity x room]
      exact Real.exp_pos _
    · intro i
      dsimp only [w]
      rw [old.field.core.realScale_identity y hy]
      exact Real.exp_pos _
    · rintro i ⟨j, rfl⟩
      dsimp only [z, w]
      rw [eligible.1 j, Target.independent Q.core x room, Target.independent old.field.core y hy]
      exact (Fin.append_right (fun i : Fin S.ordinaryCount =>
        x (Fin.castAdd D.freeCount (D.retainedOrdinary i)))
        (fun l : Fin S.freeCount => x (Fin.natAdd D.ordinaryCount (v l))) j).symm
    · intro i dep
      exact (Target.dependent Q.core x room _ (D.old_dependent i dep)).trans
        (congrArg₂ (· + ·) (prepared_nested_retained_row (D := D) i dep (Q.core.realScaleFunction x))
          (same i dep x hx hy input))
    · exact Target.dependent old.field.core y hy
  intro i
  exact (congrFun (RealPacketField.scale_eq_real Q x room) (D.oldNode i)).trans
    ((congrFun eq i).trans (congrFun (RealPacketField.scale_eq_real old.field y hy) i).symm)

#print axioms prepared_nested_added_background
#print axioms prepared_nested_retest_project
#print axioms prepared_nested_retest_backgrounds
#print axioms prepared_nested_retest_scales

end Hilbert16.CleanRoom.Route
