import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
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
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.CanonicalAnalyticRetest
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RecipePrimitiveLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestCoordinateMember
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestMonomialMember
import Hilbert16.TerminalAtlas.RootAdapter.Pending.RetestRecipeList
/-! # The finite leaf requests of the refined recipe

The analytic leaves require one common ordinary domain. The coordinate
and displayed monomial leaves are built directly on the same frame.
Only the addressed primitive occurrences require a selected replay.
Source: `04-calculus.tex:95–109,185–241,315–354,1107–1137`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.EliminationCharts Hilbert16.PacketCalculus
open Joint

variable {m n k N : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b}

/-- Intersect the actual ordinary domains named by the analytic leaves
after pulling them back along the retained ordinary coordinates. -/
def recipeOrdinaryDomain (ord : Fin n ↪ Fin N) : RootExpression C → Set (ComplexSpace N)
  | .analytic _ _ U .. => (fun z => z ∘ ord) ⁻¹' U
  | .polynomial _ fs => ⋂ i, recipeOrdinaryDomain ord (fs i)
  | _ => univ

/-- The pullbacks of the finitely many leaf domains have a common open
neighbourhood of the refined ordinary point. -/
theorem recipeOrdinaryDomain_open_center (ord : Fin n ↪ Fin N) {c : Space N}
    (base : (fun i => c (ord i)) = b) (f : RootExpression C) :
    IsOpen (recipeOrdinaryDomain ord f) ∧ complexify c ∈ recipeOrdinaryDomain ord f := by
  induction f with
  | primitive => exact ⟨isOpen_univ, mem_univ _⟩
  | coordinate => exact ⟨isOpen_univ, mem_univ _⟩
  | monomial => exact ⟨isOpen_univ, mem_univ _⟩
  | analytic g G U hg op center hol germ =>
    let selector : ComplexSpace N →L[ℂ] ComplexSpace n := coordinateSelector ord
    have same : selector (complexify c) = complexify b :=
      funext fun i => congrArg Complex.ofReal (congrFun base i)
    exact ⟨op.preimage selector.continuous, show selector (complexify c) ∈ U by rw [same]; exact center⟩
  | polynomial p fs ih =>
    exact ⟨isOpen_iInter_of_finite (fun i => (ih i).1), mem_iInter.mpr fun i => (ih i).2⟩

variable {P : RealPacketField (FlagLift F) F n b} {A : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)} {free : Fin k ↪o Fin S.freeCount}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {O : Set (ComplexSpace S.ordinaryCount)}

/-- Once the selected primitive replays extend the common list, every
leaf of the given occurrence tree extends that list. -/
theorem recipeRetestLeaves_on_chart
    (Q : RealPacketField (FlagLift S.signature) S.signature S.ordinaryCount S.flag.ordinaryLimit)
    (eligible : FloorPlan.eligible S free)
    (oldFrame : RootFrame C P.core) (newFrame : RootFrame D Q.core)
    (newScales : ∀ x ∈ Q.core.realDomain, Q.scale x = D.scale x)
    (scales : ∀ x ∈ Q.core.realDomain, ∀ j, D.scale x (S.oldNode j) = C.scale (project S free x) j)
    (f : RootExpression C) (K : PacketCore (FlagLift F) F n b)
    (w : Occurrences (FlagLift F) f) (old : RealizesAt f w K)
    (value : ∀ x ∈ K.realDomain, K.realFunction x = (f.eval x : ℂ))
    (maps : MapsTo (project S free) Q.core.realDomain K.realDomain)
    (oldAtlas : K.backgroundAtlas = P.core.backgroundAtlas)
    (roomU : O ⊆ recipeOrdinaryDomain S.retainedOrdinary f)
    (primitives : ∀ address : PrimitiveLeaves f,
      let L := primitiveLeaf f K w address
      ExtendsWith (L := Q.core) (RetestedMember (D := D) free Q.core O
        (.primitive L.model L.input L.word) L.core L.occurrence)) :
    RecipeRetestLeaves (D := D) (free := free) (L := Q.core) (O := O) f K w := by
  induction f generalizing K with
  | primitive => exact primitives ()
  | coordinate i => exact memberExtension_coordinate Q eligible i K w old value maps
  | analytic g G U hg op center hol germ =>
    exact memberExtension_ordinaryAnalytic (D := D) (L := Q.core) eligible g G U hg op center hol germ
      roomU K w old value maps
  | monomial γ =>
    exact extendsWith_retested_monomial Q eligible γ w old value oldFrame newFrame oldAtlas maps newScales scales
  | polynomial p fs ih =>
    intro i
    exact ih i (w.1 i) (w.2 i) (old.2 i).1 (old.2 i).2 (maps.mono_right (old.1.1 i))
      ((old.1.2.2.2.2 i).2.1.trans oldAtlas) (roomU.trans (iInter_subset _ i))
      fun address => primitives ⟨i, address⟩

#print axioms recipeOrdinaryDomain_open_center
#print axioms recipeRetestLeaves_on_chart

end Hilbert16.CleanRoom.Refinement
