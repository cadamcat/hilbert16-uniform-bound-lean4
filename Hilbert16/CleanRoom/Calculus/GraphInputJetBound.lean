import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFieldBounds
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexRootFiniteJets
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.Blueprint.FlagCalculus.ImplicitCoefficientTailsData
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphFunctions
import Hilbert16.Blueprint.FlagCalculus.LiftedGraphPullback
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OwningRoomsData
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagCalculus.PacketComplexTrials.ActualPacketComplexTrial
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.SolveSlotNear
import Hilbert16.ImplicitRoots.ComplexJets
import Hilbert16.ImplicitSymbols.Jets
/-! # Independent jets of the old input on the solved graph -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.ImplicitSymbols
open scoped Topology

/-- Agreement of the two graph germs gives the same independent jets of
the actual original input on the two sheets.
Source: 04-calculus.tex:95–109,223–241,998–1008. -/
theorem graphInput_jet_eq_of_germ {Lift : Type} {n k q : ℕ}
    (G : LiftedVectorFunction Lift (n + k) q) {left right : G.Representative}
    {y : ComplexSpace (n + k)} (same : G.value left =ᶠ[𝓝 y] G.value right)
    (word : List (ComplexDerivativeSlot (n + k))) :
    complexVectorJet word (G.graphInput left) y = complexVectorJet word (G.graphInput right) y := by
  have localEq : G.graphInput left =ᶠ[𝓝 y] G.graphInput right :=
    same.mono fun z equal => congrArg (ordinaryGraphInput z) equal
  funext j
  exact (complexIndependentJet_eventuallyEq (localEq.mono fun _ eq => congrFun eq j) word).self_of_nhds

/-- The old ordinary and free coordinates are unchanged coordinate reads.
Only the solved block needs a finite root-jet estimate.
Source: 04-calculus.tex:943–960,998–1008,1068–1076. -/
theorem graphInput_jet_bound {Lift : Type} {n k q : ℕ}
    (G : LiftedVectorFunction Lift (n + k) q) (rep : G.Representative)
    (word : List (ComplexDerivativeSlot (n + k))) (nonempty : 1 ≤ word.length)
    (y : ComplexSpace (n + k)) {C : ℝ} (paid : ‖complexVectorJet word (G.value rep) y‖ ≤ C) :
    ‖complexVectorJet word (G.graphInput rep) y‖ ≤ max 1 C := by
  have coordinate (j : Fin (n + k)) :
      ‖complexIndependentJet word (fun z : ComplexSpace (n + k) => z j) y‖ ≤ 1 := by
    let projection : ComplexSpace (n + k) →L[ℝ] ℂ := ContinuousLinearMap.proj j
    have bound : ‖projection‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
        simpa [projection] using norm_le_pi_norm z j
    exact (directional_of_iteratedFDeriv projection word projection.contDiff.contDiffOn
      isOpen_univ (mem_univ y)).trans ((norm_iteratedFDeriv_clm_le projection y nonempty).trans bound)
  rw [pi_norm_le_iff_of_nonneg (zero_le_one.trans (le_max_left 1 C))]
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [complexVectorJet, LiftedVectorFunction.graphInput, ordinaryGraphInput, Fin.append_left]
        using (coordinate (Fin.castAdd k j)).trans (le_max_left 1 C)
    · simpa only [complexVectorJet, LiftedVectorFunction.graphInput, ordinaryGraphInput,
        Fin.append_left, Fin.append_right] using
        (norm_le_pi_norm (complexVectorJet word (G.value rep) y) j).trans (paid.trans (le_max_right 1 C))
  · simpa only [complexVectorJet, LiftedVectorFunction.graphInput, ordinaryGraphInput, Fin.append_right]
      using (coordinate (Fin.natAdd n j)).trans (le_max_left 1 C)

/-- At the actual root germ, the positive graph-input orders are paid by
one fixed finite-root constant. The same constant also bounds every
unchanged coordinate with an additional maximum with one.
Source: 04-calculus.tex:943–960,998–1008,1068–1076. -/
theorem graphInput_jet_bound_of_root {Lift : Type} {n k q N order : ℕ}
    (G : LiftedVectorFunction Lift (n + k) q) (rep : G.Representative)
    {P : ComplexTubeEquation (n + k) q} {T : ComplexTubeTrial P N}
    (root : ComplexTubeRoot T) {C : ℝ} (bounds : ComplexRootFiniteJets root order C)
    {y : ComplexSpace (n + k)} (inside : y ∈ P.sourceDomain)
    (same : G.value rep =ᶠ[𝓝 y] root.value)
    (word : List (ComplexDerivativeSlot (n + k))) (positive : 1 ≤ word.length)
    (requested : word.length ≤ order) :
    ‖complexVectorJet word (G.graphInput rep) y‖ ≤ max 1 C := by
  apply graphInput_jet_bound G rep word positive y
  have jets : complexVectorJet word (G.value rep) y = complexVectorJet word root.value y := by
    funext j
    exact (complexIndependentJet_eventuallyEq (same.mono fun _ h => congrFun h j) word).self_of_nhds
  rw [jets]
  exact bounds.bounded word positive requested y inside

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S} {B : RealOrdinaryBranch R.problem}

/-- One constant pays the old input on both actual represented graphs at
each owning sample, including the terminal outer graph. It depends only
on the requested order and the uniform field and inverse bounds.
Source: 04-calculus.tex:943–960,971–1008,1068–1087. -/
theorem exists_actualGraphRoom_graphInput_jetBound (G : LiftedImplicitGraph S R B)
    (r : ℕ) {M L : ℝ} (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {O : PacketRequest m n k b} {U : PacketTest F n b O} {sign : Bool} {band : Fin m}
        {z : ℂ} {budget : ℝ} {selected : FiniteOwningTruncations P sign band budget}
        {N broadOrder : ℕ} {broadConstant seamConstant precision : ℝ}
        {V : ActualFiniteOwningPair S R B U sign band z budget selected N r broadOrder
          M L broadConstant seamConstant precision} (D : ActualGraphRoomRepresentation G V)
        (word : List (ComplexDerivativeSlot (n + k))), 1 ≤ word.length → word.length ≤ r →
        ‖complexVectorJet word ((G.atDepth sign band.castSucc).graphInput D.inner) (U.input z)‖ ≤ C ∧
        ‖complexVectorJet word ((G.atDepth sign (owningTailStart band)).graphInput D.outer) (U.input z)‖ ≤ C := by
  obtain ⟨C, _, estimates⟩ := Packages.complex_implicit_finite_jets_proof (n + k) q r M L hM hL
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro O U sign band z budget selected N broadOrder broadConstant seamConstant precision V D word positive order
  have inner := estimates _ _ _ V.innerRoot V.inner.field
  have outer := estimates _ _ _ V.outer.outerRoot V.outer_fields
  exact ⟨graphInput_jet_bound_of_root _ _ V.innerRoot inner V.inner.source D.inner_germ word positive order,
    graphInput_jet_bound_of_root _ _ V.outer.outerRoot outer (V.same_source ▸ V.inner.source)
      D.outer_germ word positive order⟩

#print axioms graphInput_jet_eq_of_germ
#print axioms graphInput_jet_bound
#print axioms graphInput_jet_bound_of_root
#print axioms exists_actualGraphRoom_graphInput_jetBound

end Hilbert16.CleanRoom
