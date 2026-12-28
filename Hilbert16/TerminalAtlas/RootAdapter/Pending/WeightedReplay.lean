import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible3
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.PrimitiveRoomSlice
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.MixedForwardRoom
import Hilbert16.LocalElimination.Source.PassiveRooms
import Hilbert16.MixedLayers.FastAdmissibility
import Hilbert16.MixedLayers.FastCentralPassage.Defs
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.MixedClockPrimary
import Hilbert16.MixedLayers.Pending.RetestMixedRegime
import Hilbert16.MixedLayers.Pending.SmallAdmissible
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallCostGeometry
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.TerminalDescent
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.UnbalancedGeometry
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.ColumnSweeps
import Hilbert16.MixedLayers.Weighted.Dispersal
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastConstantsExist
import Hilbert16.MixedLayers.Weighted.Pending.FastPassageExists
import Hilbert16.MixedLayers.Weighted.Pending.SmallConstantsExist
import Hilbert16.MixedLayers.Weighted.Pending.SmallPassageExists
import Hilbert16.MixedLayers.Weighted.Pending.SmallZeroRates
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.WeightedCompatible
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.ChartFrame
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.RawPackets.ChartFrameCohortPlanTrace
import Hilbert16.RawPackets.ConcreteChartDispersalPlanSources
import Hilbert16.RawPackets.MixedForwardCohortSources
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.FastSourceChart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MatchedWeightedPlanUnused
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveCohortSelection
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PassiveTerminalRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PrimitiveReplay
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SmallSourceChart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.WeightedSourceColumns
/-! # The replays of the two weighted mixed charts

The passive relation keeps the mixed regime. On the refined chart the fast
or the small-slope construction is made again at its own constants. The
terminal recipes are invariant, and the constants of the cutoffs do not
enter them. The three distinguished nodes are retained, so an inserted node
contributes an identity transition.
Source: `08-mixed.tex:519–815,918–1225,1366–1423`, `04-calculus.tex:1107–1144`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.RawPackets Hilbert16.MixedLayers

/-- A projected primitive does not use the added free inputs.
Source: `04-calculus.tex:1121–1125`. -/
theorem passive_of_projected {a m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {K : ScalarKernel a} {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
    {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
    {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {A : PrimitiveFlagMap model C} {A' : PrimitiveFlagMap model D}
    (arguments : A'.arguments = A.arguments ∘ project S free) : PrimitiveRooms.passive A' free := by
  refine PrimitiveRooms.passive_of_projection A' free
    (fun t v => A.arguments (Fin.append (ordinary S t) v)) ?_
  intro t _ v _
  simp only [arguments,Function.comp_apply,project,Fin.append_left,Fin.append_right]
  have ord : (fun j => t (S.retainedOrdinary j)) = ordinary S t :=
    (funext (coordinateSelector_apply S.retainedOrdinary t)).symm
  exact congrArg A.arguments (congrArg₂ Fin.append ord rfl)

variable {a m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {K : ScalarKernel a} {spec : MixedSpec} {cert : MixedCertificate K spec}

private theorem weighted_frame {D : RealFlagCoordinates F n b} {A : PrimitiveFlagMap (.mixed spec cert) D}
    {word : List (Fin a)} (X : MixedWeightedChart word A) :
    RootFrame D ((X.jet X.array).toCore X.nodes_pos) :=
  ⟨rfl,X.extension,flagChartRegular X.extension,HEq.rfl,HEq.rfl,fun _ _ => HEq.rfl⟩

/-- The canonical arrays of one mixed recipe on the two charts are compared
by the passive relation. Source: `08-mixed.tex:1366–1423`. -/
theorem mixed_terminal_of_recipe {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
    {S : FlagSaturation (packetOrdinaryFlag P.core B)}
    {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
    {A : PrimitiveFlagMap (.mixed spec cert) C} {A' : PrimitiveFlagMap (.mixed spec cert) D}
    (R : PrimitiveRetest A A') (node : R.oldNode = S.oldNode) (projection : R.ordinary = ordinary S)
    (zero : ∀ j sign ν, ((R.increment j).tree.array sign).coeff ν = 0) (recipe : MixedTerminalRecipe a)
    (first : MixedRecipeAdmissible recipe A) (second : MixedRecipeAdmissible recipe A')
    {T : Type} {old : PacketCore (FlagLift F) F n b}
    {new : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}
    (oldArray : old.tree.array = mixedTerminalArray (fun _ => recipe) A)
    (newArray : new.tree.array = mixedTerminalArray (fun _ => recipe) A') :
    Terminal S old.toPacketAtlas new.toPacketAtlas := by
  refine terminal_of_passive_transport R.toRetestCoordinates node projection zero fun sign => ?_
  rw [oldArray,newArray]
  exact mixedTerminal_retest (fun _ => recipe) R (mixed_clock_primary A) (mixed_clock_primary A') first second sign

/-- At every projected input, the weighted replay carries the sweeps of the
same dispersal as its retained rooms and identities.
Source: `04-calculus.tex:101–127,1107–1137`; `08-mixed.tex:1138–1225`. -/
def SweptWeightedReplay (input : PrimitiveFlagMap (.mixed spec cert) C) (word : List (Fin a)) : Prop :=
  ∀ {P : RealPacketField (FlagLift F) F n b} {B : PacketRegimeWitness P.core}
    {S : FlagSaturation (packetOrdinaryFlag P.core B)} {free : Fin k ↪o Fin S.freeCount},
    FloorPlan.eligible S free →
    ∀ {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit},
      MapsTo (project S free) D.domain C.domain →
      (∀ x ∈ D.domain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j) →
      ∀ sub : ℕ → ℕ, StrictMono sub →
      (∀ q, project S free (D.reference q) = C.reference (sub q)) →
      ∀ replay : PrimitiveFlagMap (.mixed spec cert) D, replay.arguments = input.arguments ∘ project S free →
        ∃ X : MixedWeightedChart word replay, X.ColumnSweeps ∧ DispersalRooms free (X.dispersal X.array rfl) ∧
          PlanSeams S.oldNode (X.dispersal X.array rfl) ∧ RawSeams S.oldNode (X.dispersal X.array rfl)

/-- The selected weighted dispersal is a replay on its own rooms. -/
theorem SweptWeightedReplay.toPrimitiveReplay {input : PrimitiveFlagMap (.mixed spec cert) C} {word : List (Fin a)}
    (swept : SweptWeightedReplay input word) : PrimitiveReplay input word := by
  intro P B S free eligible D maps scales sub strict refs replay args
  obtain ⟨X, _, rooms, seams, raw⟩ := swept eligible maps scales sub strict refs replay args
  exact ⟨X.array, X.extension, X.dispersal X.array rfl, rooms, seams, raw⟩

/-- A primitive with fast damping is replayed by the fast construction.
Source: `08-mixed.tex:771–815,918–1225,1366–1423`, `04-calculus.tex:1107–1144`. -/
theorem fastReplay_withColumns (damped : spec.damped = true) (G : MixedTreeCoefficients spec)
    (Φ : MixedFastChartLibrary spec) (compatible : (mixedDampedSize G Φ).Compatible cert)
    (A : PrimitiveFlagMap (.mixed spec cert) C) (word : List (Fin a)) (order : (mixedRegime A).order = .gt) :
    SweptWeightedReplay A word := by
  intro P B S free eligible D maps scales sub strict references A' arguments
  obtain ⟨R,node,_,_,projection,zero⟩ := exists_passiveRetest_on_chart eligible maps scales sub strict references arguments
  have regime := retest_mixedRegime R (mixed_clock_primary A) (mixed_clock_primary A')
  have order' : (mixedRegime A').order = .gt := (congrArg MixedRegime.order regime).trans order
  obtain ⟨M⟩ := exists_mixedFastPassage damped
  obtain ⟨g⟩ := nonempty_mixedUnbalancedGeometry A 1 _ (by simpa [unbalancedMixedOrder] using order) rfl
  obtain ⟨κ⟩ := exists_mixedFastConstants damped G Φ compatible g
  obtain ⟨g'⟩ := nonempty_mixedUnbalancedGeometry A' 1 _ (by simpa [unbalancedMixedOrder] using order') rfl
  obtain ⟨κ'⟩ := exists_mixedFastConstants damped G Φ compatible g'
  let X := fastSourceChart damped M g Φ κ word
  let X' := fastSourceChart damped M g' Φ κ' word
  have terminal : Terminal S ((X.jet X.array).toCore X.nodes_pos).toPacketAtlas
      ((X'.jet X'.array).toCore X'.nodes_pos).toPacketAtlas :=
    mixed_terminal_of_recipe R node projection zero _
      (mixedFastRecipe_admissible damped G Φ cert compatible word _ order A rfl)
      (mixedFastRecipe_admissible damped G Φ cert compatible word _ order' A' rfl)
      ((X.jet X.array).tree_array) ((X'.jet X'.array).tree_array)
  have sweeps : X'.ColumnSweeps := fastSourceChart_columnSweeps damped M g' Φ κ' word
  exact ⟨X', sweeps,
    ⟨.weighted X' (.fast damped G Φ compatible order') sweeps,fun parent => fastMixed_forwardFreeSet M κ' parent,
      fun parent => PrimitiveRooms.fast_slice M κ' (passive_of_projected arguments) parent,
      weighted_chartFramed_with_cohortPlanTrace X'⟩,
    fun W T Ev => X'.unused_on_retested_plan R node 1 g g' rfl rfl rfl (fastChartData A')
      (.inl ⟨_,fastOmega_pos spec,fun _ _ => rfl⟩) _ terminal (weighted_frame X') W Ev,
    ⟨X'.boxRoom,X'.boxRoom_open,X'.germ_mem_boxRoom,fun j inserted => X'.unusedFamily_on_retest R node 1 g g' rfl rfl rfl
      (fastChartData A') (.inl ⟨_,fastOmega_pos spec,fun _ _ => rfl⟩) _ terminal j inserted⟩⟩

/-- A primitive with small slope is replayed by the small-slope construction.
Source: `08-mixed.tex:519–770,1138–1225,1366–1423`, `04-calculus.tex:1107–1144`. -/
theorem smallReplay_withColumns (G : MixedTreeCoefficients spec) (compatible : (mixedTreeSize G).Compatible cert)
    (A : PrimitiveFlagMap (.mixed spec cert) C) (word : List (Fin a)) (order : (mixedRegime A).order = .lt) :
    SweptWeightedReplay A word := by
  intro P B S free eligible D maps scales sub strict references A' arguments
  obtain ⟨R,node,_,_,projection,zero⟩ := exists_passiveRetest_on_chart eligible maps scales sub strict references arguments
  have regime := retest_mixedRegime R (mixed_clock_primary A) (mixed_clock_primary A')
  have order' : (mixedRegime A').order = .lt := (congrArg MixedRegime.order regime).trans order
  obtain ⟨g⟩ := nonempty_mixedUnbalancedGeometry A 0 _ (by simpa [unbalancedMixedOrder] using order) rfl
  have I := smallSourceInputs (mixedSmall_rateData_of_geometry g) G
  obtain ⟨κ⟩ := exists_mixedSmallConstants G I compatible g
  obtain ⟨M⟩ := exists_mixedSmallPassage G (mixedSmall_zeroRates g)
  obtain ⟨g'⟩ := nonempty_mixedUnbalancedGeometry A' 0 _ (by simpa [unbalancedMixedOrder] using order') rfl
  obtain ⟨κ'⟩ := exists_mixedSmallConstants G I compatible g'
  let X := smallSourceChart M g I κ word compatible
  let X' := smallSourceChart M g' I κ' word compatible
  have terminal : Terminal S ((X.jet X.array).toCore X.nodes_pos).toPacketAtlas
      ((X'.jet X'.array).toCore X'.nodes_pos).toPacketAtlas :=
    mixed_terminal_of_recipe R node projection zero _
      (mixedSmallRecipe_admissible G cert (mixedTreeSize_compatible_bounds compatible) word _ order A rfl)
      (mixedSmallRecipe_admissible G cert (mixedTreeSize_compatible_bounds compatible) word _ order' A' rfl)
      ((X.jet X.array).tree_array) ((X'.jet X'.array).tree_array)
  have sweeps : X'.ColumnSweeps := smallSourceChart_columnSweeps M g' I κ' word compatible
  exact ⟨X', sweeps,
    ⟨.weighted X' (.small G compatible order') sweeps,fun parent => smallMixed_forwardFreeSet M κ' parent,
      fun parent => PrimitiveRooms.small_slice M κ' (passive_of_projected arguments) parent,
      weighted_chartFramed_with_cohortPlanTrace X'⟩,
    fun W T Ev => X'.unused_on_retested_plan R node 0 g g' rfl rfl rfl (fastChartData A')
      (.inr fun _ _ => rfl) _ terminal (weighted_frame X') W Ev,
    ⟨X'.boxRoom,X'.boxRoom_open,X'.germ_mem_boxRoom,fun j inserted => X'.unusedFamily_on_retest R node 0 g g' rfl rfl rfl
      (fastChartData A') (.inr fun _ _ => rfl) _ terminal j inserted⟩⟩

/-- A primitive with fast damping is replayed by its fast chart. -/
theorem fastReplay (damped : spec.damped = true) (G : MixedTreeCoefficients spec)
    (Φ : MixedFastChartLibrary spec) (compatible : (mixedDampedSize G Φ).Compatible cert)
    (A : PrimitiveFlagMap (.mixed spec cert) C) (word : List (Fin a)) (order : (mixedRegime A).order = .gt) :
    PrimitiveReplay A word :=
  SweptWeightedReplay.toPrimitiveReplay (fastReplay_withColumns damped G Φ compatible A word order)

/-- A primitive with small slope is replayed by its small-slope chart. -/
theorem smallReplay (G : MixedTreeCoefficients spec) (compatible : (mixedTreeSize G).Compatible cert)
    (A : PrimitiveFlagMap (.mixed spec cert) C) (word : List (Fin a)) (order : (mixedRegime A).order = .lt) :
    PrimitiveReplay A word :=
  SweptWeightedReplay.toPrimitiveReplay (smallReplay_withColumns G compatible A word order)

#print axioms fastReplay_withColumns
#print axioms smallReplay_withColumns
#print axioms fastReplay
#print axioms smallReplay

end Hilbert16.CleanRoom.Refinement
