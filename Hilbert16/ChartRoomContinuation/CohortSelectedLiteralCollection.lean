import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ChartRoomContinuation.CohortSelectedLiteralAtoms
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.FramePolynomial.RetainedCohortOperand
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameConcretePlanSources
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.AtomicPreparedSourceCertificates
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Simultaneous selection of cohort atoms and their raw recipes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus Hilbert16.RawPackets
  Hilbert16.RawPacketCovers Hilbert16.OneRateLayers Hilbert16.TerminalModels.TerminalRecipe

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} {X : AtomicFrameContext H} {P : AtomicFrameCohort X}

local notation "Field" => RealPacketField (FlagLift H.signature) H.signature H.ordinaryCount H.point

private def OrdinaryFieldRecipe (Q : Field) : Prop :=
  ∃ (U : Set (ComplexSpace H.ordinaryCount)) (Gc : ComplexSpace H.ordinaryCount → ℂ)
    (g : Space H.ordinaryCount → ℝ) (hg : AnalyticAt ℝ g H.point),
    OrdinaryFunctionSourceConstruction X.field U Gc g hg Q

private theorem mappedAtom_fieldRecipe {e : TerminalAtom T.call} {Y : AtomicMapAtom X.toMapContext e}
    (source : AtomicMapPreparation.Source H X.toMapContext e Y) :
    OrdinaryFieldRecipe (X := X) Y.field ∨
    ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field) (p : RealPacketPolynomial s),
      Nonempty (RealPolynomialRecipe X.field (fun j => (leaf j).field) p.complex Y.field) ∧
      ∀ j, OrdinaryFieldRecipe (X := X) (leaf j).field ∨
        ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
          (C : MonomialFieldConstruction X.field γ N), C.field = (leaf j).field := by
  cases source with
  | coordinate data =>
      obtain ⟨s, leaf, p, _, _, _, _, _, _, _, _, _, _, _, recipe, sources⟩ := data
      refine Or.inr ⟨s, leaf, p, recipe, ?_⟩
      intro i
      rcases sources i with ho | hm
      · obtain ⟨_, _, _, f, U, V, _, _, _, _, _, _, hf, ordinary⟩ := ho
        exact Or.inl ⟨U, V, f, hf, ordinary⟩
      · obtain ⟨γ, N, C, _, field, _⟩ := hm
        exact Or.inr ⟨γ, N, C, field⟩
  | affineExponential data =>
      obtain ⟨leaf, _, _, _, _, _, _, _, _, _, _, _, γ, N, C, _, field, recipe,
        _, _, _, U, V, f, _, _, _, _, _, _, hf, ordinary, _⟩ := data
      refine Or.inr ⟨2, leaf, .mul (.input 0) (.input 1), recipe, ?_⟩
      intro i
      fin_cases i
      · exact Or.inr ⟨γ, N, C, field⟩
      · exact Or.inl ⟨U, V, f, hf, ordinary⟩
  | boundedCall _ data =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, g, _, _, _, _, U, V, _, _, _, _, _, hg, ordinary⟩ := data
      exact Or.inl ⟨U, V, g, hg, ordinary⟩
  | ordinaryAnalytic data =>
      obtain ⟨_, _, _, _, _, _, _, _, U, V, _, _, _, _, _, hg, ordinary⟩ := data
      exact Or.inl ⟨U, V, _, hg, ordinary⟩

/-- The selected cohort atoms carry the full original preparation selection
on the same cores as their retained raw recipes. The large atoms keep the
original members carried by the concrete cohort. Source:
`04-calculus.tex:90–109,223–241,245–354,623–652`; `11-counting.tex:838–879`. -/
theorem exists_selectedCohortAtoms_with_recipes (sources : AtomicFrameCohortConcretePlanSources P)
    (native : ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
      ∃ (Y : AtomicFrameCohortAtom P (A.atom i)) (ib : P.Index),
        A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
          Y.field = (sources.original ib).field) :
    ∃ Y : ∀ i, AtomicFrameCohortAtom P (A.atom i),
      AtomicPreparationSelection sources Y ∧ ∀ i, RetainedCohortOperand P (Y i).field.core := by
  classical
  have chooseAtom (i : Fin A.count) : ∃ Y : AtomicFrameCohortAtom P (A.atom i),
      (((∃ ib : P.Index,
          A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
            Y.field = (sources.original ib).field) ∨ OrdinaryFieldRecipe (X := X) Y.field ∨
        ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field) (p : RealPacketPolynomial s),
          Nonempty (RealPolynomialRecipe X.field (fun j => (leaf j).field) p.complex Y.field) ∧
          ∀ j, OrdinaryFieldRecipe (X := X) (leaf j).field ∨
            ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
              (C : MonomialFieldConstruction X.field γ N), C.field = (leaf j).field) ∧
      (∀ j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
        ∃ ib : P.Index, A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
          Y.field = (sources.original ib).field)) ∧
      (((∃ ib : P.Index,
          A.atom i = .primitive (sources.original ib).call (sources.original ib).word ∧
            Y.field = (sources.original ib).field) ∧
        (∃ j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary)) ∨
        ∃ Z : AtomicMapAtom X.toMapContext (A.atom i), Z.toCohortAtom P = Y ∧
          AtomicMapPreparation.Source H X.toMapContext (A.atom i) Z) ∧
      RetainedCohortOperand P Y.field.core := by
    by_cases large : ∃ j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary
    · obtain ⟨j, word, atom, nonordinary⟩ := large
      obtain ⟨Y, ib, call, field⟩ := native i j word atom nonordinary
      have core : Y.field.core = (P.member ib).core := by
        rw [field, P.member_core]
        exact sources.original_core ib
      refine ⟨Y, ⟨Or.inl ⟨ib, call, field⟩, fun _ _ _ _ => ⟨ib, call, field⟩⟩,
        Or.inl ⟨⟨ib, call, field⟩, j, word, atom, nonordinary⟩, ?_⟩
      rw [core]
      exact .original ib
    · have ordinary j word (atom : A.atom i = .primitive j word) : (H.input j).IsOrdinary :=
        Classical.not_not.mp fun nonordinary => large ⟨j, word, atom, nonordinary⟩
      obtain ⟨Y, M, certificate, recipe⟩ := exists_selectedMappedCohortAtom_with_recipe P i ordinary
      obtain ⟨_, Z, rfl, _, source⟩ := certificate
      exact ⟨Z.toCohortAtom P, ⟨Or.inr (mappedAtom_fieldRecipe source),
        fun j word atom nonordinary => (large ⟨j, word, atom, nonordinary⟩).elim⟩,
        Or.inr ⟨Z, rfl, source⟩, recipe⟩
  choose Y receipt source recipe using chooseAtom
  exact ⟨Y, fun i => ⟨receipt i, source i⟩, recipe⟩

#print axioms exists_selectedCohortAtoms_with_recipes

end Hilbert16.FramePolynomial.ChartRoomAssembly
