import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.ChartRoomContinuation.CohortOccurrenceAssembly
import Hilbert16.RawPackets.AtomicConcreteCohortSourcePreparationDomains
import Hilbert16.ChartRoomContinuation.CohortRetainedOperandRecipe
/-! # Continuation from the exact selected cohort recipes -/

noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.PacketCalculus
  Hilbert16.RawPackets Hilbert16.RawPacketCovers Hilbert16.OneRateLayers
  Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates Hilbert16.ExponentialMonomial

section Atomic

variable {a n m extra s : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
  {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}

local notation "Req" => PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point

/-- The selected evaluator carries the raw germ of its literal recipe to the
continued chart mark. Refinements, guards, and payload wrappers retain these
raw families. Source: `04-calculus.tex:95–109,223–241,245–346,623–652,795–817`. -/
theorem literalCohortRecipe_sampleGermCopies {P : AtomicFrameCohort X}
    (sources : AtomicFrameCohortConcretePlanSources P)
    {prepare : Req → Req} {refines : ∀ R : Req, R.Refines (prepare R)}
    {Y : FrameAtom X.packet.core} {ρ : SeedRecipe (atomicFramePayloadSource P) prepare refines Y}
    (recipe : LiteralSeedRecipe (atomicFramePayloadSource P) (PreparedCohortMap P) none ρ)
    (old new : FlagLift H.signature) (x : ComplexSpace (H.ordinaryCount + H.freeCount))
    (inside : x ∈ flagLogDomain X.extension new) :
    ∀ sign (j : Fin H.scaleCount) (α : Space j.val),
      SampleGermCopies (Y.core.raw sign ⟨j.castSucc, α⟩) old new x := by
  apply recipe (fun entry => ∀ sign (j : Fin H.scaleCount) (α : Space j.val),
    SampleGermCopies (entry.atom.core.raw sign ⟨j.castSucc, α⟩) old new x)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro prepare refines i sign j α
    cases i with
    | none => exact cohortNativeOperand_sampleGermCopies sources (Or.inl rfl) sign ⟨j.castSucc, α⟩ old new x
    | some i =>
      exact cohortNativeOperand_sampleGermCopies sources (Or.inr ⟨i, rfl⟩) sign ⟨j.castSucc, α⟩ old new x
  · intro prepare prepare' refines refines' Y ρ hmono source
    exact source
  · intro prepare refines W ρ U hW Y M w prepare' refines' hsrc source actual sign j α
    change SampleGermCopies (Y.core.raw sign ⟨j.castSucc, α⟩) old new x
    rcases actual with ⟨e, atom, map, _, eq, _, certificate, literal⟩ | ⟨B, γ, coeff, rep, _, eq, _, formula⟩
    · rw [eq]
      exact literal.sampleGermCopies sources old new x inside sign j α
    · rw [eq]
      exact (RetainedCohortOperand.monomial B.core B.logarithm_frame B.backgroundAtlas_frame γ coeff rep).sampleGermCopies
        sources old new x inside sign j α
  · intro D prepare refines ι W L s tuple index hindex p prepare' refines' Q hQ paid context source sign j α
    change SampleGermCopies (polyOrdinaryTerminalRaw tuple p sign ⟨j.castSucc, α⟩) old new x
    rw [polyOrdinaryTerminalRaw_nonterminal tuple p sign _ j.isLt.ne]
    apply polyRawFamily_sampleGermCopies tuple p sign j.castSucc α old new x
    intro β _ e
    rw [← hindex e]
    exact source e sign j β
  · intro prepare refines s tuple p ρ source
    exact source
  · intro prepare refines s tuple p Z ρ source
    exact source

variable (P : AtomicFrameCohort X)
  (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
    (X.packet.data.availability.state h).request = (X.packet.data.plan Q).working)
  (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
    PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
  (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
    R.Refines (prepare R))
  {ι : Type} (W : ι → FrameAtom X.packet.core)
  (L : FrameLibraryData X.packet.data (atomicFramePayloadSource P) prepare refines W)
  (prepareWords : PreparationReadsWords prepare)
  (A : PacketTuple X.packet.core s) (index : Fin s → ι)
  (hindex : ∀ e, (W (index e)).core = A.core e)
  (p : PacketPolynomial s) (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point)
  (fit : FramePolyPayloadLaterFit prepare A p Z
    (fun e => L.growthBound (index e)) L.contextGrowthBound)

/-- A fitted polynomial whose indexed evaluators are the prepared cohort
recipes has the chart continuation with its registered histories. Source:
`03-separation.tex:91–112,142–147,1211–1287`, `04-calculus.tex:95–109,223–241,245–313,795–817`. -/
theorem cohortChartRoomLifts_of_preparedRecipes
    (sources : AtomicFrameCohortConcretePlanSources P)
    (restrictions : PlannedResponseStartRestrictions X.packet.data)
    (recipes : PreparedCohortRecipes P L index) :
    ChartRoomLifts
      (atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit)
      X.extension
      (atomicFramePolyPayload_evaluations P hstates prepare refines W L prepareWords A index hindex p Z fit)
      (FramePolyPayloadReady X.packet.data hstates (atomicFramePayloadSource P)
        prepare refines W L prepareWords A index hindex p Z fit) := by
  apply atomicFramePayload_chartLifts_of_occurrenceOperands P hstates prepare refines W L prepareWords A index hindex
    p Z fit sources restrictions
  intro R Q κ B B' old base _ _ points K _ marks i sign j α _ _ inside β _ e
  rw [← hindex e, marks i sign j]
  exact literalCohortRecipe_sampleGermCopies sources (recipes.2 e) ((old i).lift sign j)
    (some (B'.test i).path) ((B.test i).input (points i)) inside sign j β

end Atomic

/-- Combine the initial and frame continuations with the continuation for
the actual prepared cohort evaluators. -/
theorem chartRoomContinuation_of_preparedRecipes
    (initial : ∀ {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C),
      InitialChartRoomLifts C hm E)
    (frame : FrameChartRoomContinuation) : ChartRoomContinuation := by
  refine ⟨initial, frame, ?_⟩
  exact cohortChartRoomLifts_of_preparedRecipes

end Hilbert16.FramePolynomial.ChartRoomAssembly
