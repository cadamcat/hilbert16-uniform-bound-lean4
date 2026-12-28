import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CanonicalList
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptMember
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOperations
import Hilbert16.CleanRoom.Calculus.ScheduledSweptRecut
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ListedNativeRecipe
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativeRecipeReplays
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SweptNativeRecipe
/-! # Evaluate the finite native presentation on the measured chart -/

set_option autoImplicit false
open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.FramePolynomial Hilbert16.PacketCalculus Joint JointGrowth CanonicalList
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {K : RealPacketField (FlagLift F) F n b}
  {V : ServedChart K.core} {near : Set (ComplexSpace n)} {order : ℕ}

/-- The finite root operations preserve measured replies on the same
served chart and its identifying order. -/
theorem measuredNativeRecipeRules (K : RealPacketField (FlagLift F) F n b)
    (V : ServedChart K.core) (near : Set (ComplexSpace n)) (order : ℕ) :
    NativeRecipeListRules K (fun Y => MeasuredSweptList V near order Y) :=
  ⟨fun h => h.listed, fun h => h.coordinate K, fun h => h.monomial,
    fun h => h.ordinaryAnalytic, fun h => h.polynomial⟩

/-- All the primitive occurrences stay in the list. Its assembled scalar
has a scheduled record on the actual resulting core at each of its
anchor regimes. No new realization of that scalar is selected.
Source: `04-calculus.tex:95–127,185–354,407–432,662–673,1107–1144`. -/
theorem measuredNativeRecipe (T : Fin v → FrameAtom K.core) (law : MeasuredSweptList V near order T)
    (scales : ∀ x ∈ K.core.realDomain, K.scale x = C.scale x)
    (f : RootExpression C) (old : PacketCore (FlagLift F) F n b) (w : Occurrences (FlagLift F) f)
    (source : RealizesAt f w old)
    (value : ∀ x ∈ old.realDomain, old.realFunction x = (f.eval x : ℂ))
    (room : K.core.realDomain ⊆ old.realDomain)
    (listed : SelectedNativeMembers T f old w)
    (native : ∀ j : PrimitiveLeaves f, NativeRecipeReplay (primitiveLeaf f old w j).occurrence) :
    ∃ (v' : ℕ) (Y : Fin v' → FrameAtom K.core) (out : Fin v'),
      Extends T Y ∧ MeasuredSweptList V near order Y ∧ NativeRealization K.core f (Y out).core ∧
        ∀ _ : PacketRegimeWitness (Y out).core,
          ScheduledPreparedRecorded (Y out).core (fun _ : Fin 1 => (Y out).core) := by
  obtain ⟨v', Y, out, kept, measured, realization⟩ :=
    extend_nativeRecipeWith (measuredNativeRecipeRules K V near order) T (fun _ h => h.jointLaw)
      scales f old w source value room listed native T (Extends.refl T) law
  refine ⟨v', Y, out, kept, measured, realization, ?_⟩
  obtain ⟨_, _, _, covers, _⟩ := realization
  exact measured.recordedSingleton out covers

#print axioms measuredNativeRecipeRules
#print axioms measuredNativeRecipe

end Hilbert16.CleanRoom.Refinement
