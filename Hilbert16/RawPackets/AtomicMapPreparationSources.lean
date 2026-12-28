import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.AffineExponentialFinalDomains
import Hilbert16.RawPackets.Pending.BoundedCallAtomFrame
import Hilbert16.RawPackets.Pending.CoordinateAtomFinalDomains
import Hilbert16.RawPackets.Pending.OrdinaryAnalyticAtomFrame
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Complete preparation sources of mapped atomic fields

Source: 03-separation.tex:91–112; 04-calculus.tex:95–158,245–354,623–652;
11-counting.tex:838–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AtomicMapPreparation
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers
open Hilbert16.RawPackets Hilbert16.PacketCalculus

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- The complete chosen construction data, with its actual stored map.
Source: 04-calculus.tex:95–158,245–354,623–652; 11-counting.tex:838–879. -/
def CoordinateData (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (j : Fin ((a + n + extra) + T.added)) (Y : AtomicMapAtom X (.coordinate j)) : Prop :=
      ∃ (s : ℕ) (leaf : Fin s → LiteralPacketOn H.coordinates X.field)
        (p : RealPacketPolynomial s),
      ∃ M : PreparedPacketEvaluationMap X.field.core Y.field.core,
        M = Y.map.val ∧ PreparedScaleLossTransport M ∧
        Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core M.prepare ∧
        let poly := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket (literalPacketTuple leaf)
          (fun i => (leaf i).evalMap.toLoose) p.complex X.field.data
          (fun i R => (leaf i).evalMap.controlsSame R)
          (fun i => (leaf i).evalMap.growthControlInvariant)
        Y.field.core.realDomain = X.field.core.realDomain ∧
        (∀ x ∈ Y.field.core.realDomain,
          Y.field.value x = p.eval (fun i => (leaf i).field.value x)) ∧
        Y.field.core = poly.core ∧ HEq Y.field.data poly.data ∧
        HEq Y.field.path_supply poly.path_supply ∧ HEq M poly.evaluationMap ∧
        M.prepare = poly.evaluationMap.prepare ∧
        Nonempty (Hilbert16.TerminalModels.TerminalRecipe.RealPolynomialRecipe X.field
          (fun i => (leaf i).field) p.complex Y.field) ∧
        ∀ i : Fin s,
          (PreparedScaleLossTransport (leaf i).evalMap ∧
          Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core (leaf i).evalMap.prepare ∧
          ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
            ∀ c r s, ((leaf i).field.core.cutoff c).value r = ((leaf i).field.core.cutoff c).value s) ∧
          ∃ (f : Space H.ordinaryCount → ℝ)
            (U : Set (ComplexSpace H.ordinaryCount))
            (V : ComplexSpace H.ordinaryCount → ℂ),
            AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain ∧ IsOpen U ∧
            (∀ t ∈ Metric.closedBall H.point X.extension.radius,
              (fun j => (t j : ℂ)) ∈ U) ∧
            AnalyticOnNhd ℂ V U ∧
            (∀ t : Space H.ordinaryCount, (fun j => (t j : ℂ)) ∈ U →
              t ∈ H.coordinates.ordinaryDomain ∧ V (fun j => (t j : ℂ)) = (f t : ℂ)) ∧
            (∀ x ∈ X.field.core.realDomain,
              (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U) ∧
            ∃ hf₀ : AnalyticAt ℝ f H.point,
              OrdinaryFunctionSourceConstruction X.field U V f hf₀ (leaf i).field) ∨
          ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
            (C : Hilbert16.TerminalModels.TerminalRecipe.MonomialFieldConstruction X.field γ N),
            N.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit X.field.core γ ∧
            C.field = (leaf i).field ∧
            PreparedScaleLossTransport (leaf i).evalMap ∧
            Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core (leaf i).evalMap.prepare ∧
            ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
              ∀ c r s, ((leaf i).field.core.cutoff c).value r = ((leaf i).field.core.cutoff c).value s) ∧
            HEq (leaf i).evalMap N.evaluationMap ∧
            ∃ (coeff : Bool → (j : Fin H.scaleCount) → LaterRate j → ComplexOrdinaryGerm H.point)
              (rep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (coeff sign j i)),
              N.core = Hilbert16.ExponentialMonomial.displayedCore H.signature X.field.core γ coeff rep ∧
              HEq N.evaluationMap
                (Hilbert16.ExponentialMonomial.displayedPreparedEvaluationMap H.signature X.field.core γ coeff rep) ∧
              (leaf i).evalMap.prepare = Hilbert16.ExponentialMonomial.displayedSourceRequest H.signature X.field.core γ coeff rep

/-- The complete chosen construction data, with its actual stored map.
Source: 04-calculus.tex:95–158,245–354,623–652; 11-counting.tex:838–879. -/
def AffineExponentialData (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (c : ℝ) (v : Space ((a + n + extra) + T.added)) (Y : AtomicMapAtom X (.affineExponential c v)) : Prop :=
      ∃ (leaf : Fin 2 → LiteralPacketOn H.coordinates X.field)
        (M : PreparedPacketEvaluationMap X.field.core Y.field.core),
        M = Y.map.val ∧ PreparedScaleLossTransport M ∧
        Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core M.prepare ∧
        let p : RealPacketPolynomial 2 := .mul (.input 0) (.input 1)
        let poly := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket (literalPacketTuple leaf)
          (fun i => (leaf i).evalMap.toLoose) p.complex X.field.data
          (fun i R => (leaf i).evalMap.controlsSame R)
          (fun i => (leaf i).evalMap.growthControlInvariant)
        Y.field.core.realDomain = X.field.core.realDomain ∧
        (∀ x ∈ Y.field.core.realDomain,
          Y.field.value x = p.eval (fun i => (leaf i).field.value x)) ∧
        Y.field.core = poly.core ∧ HEq Y.field.data poly.data ∧
        HEq Y.field.path_supply poly.path_supply ∧ HEq M poly.evaluationMap ∧
        M.prepare = poly.evaluationMap.prepare ∧
      ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
        (C₁ : Hilbert16.TerminalModels.TerminalRecipe.MonomialFieldConstruction X.field γ N),
        N.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit X.field.core γ ∧
        C₁.field = (leaf 0).field ∧
        Nonempty (Hilbert16.TerminalModels.TerminalRecipe.RealPolynomialRecipe X.field
          (fun i => (leaf i).field)
          ((.mul (.input 0) (.input 1) : RealPacketPolynomial 2).complex) Y.field) ∧
        PreparedScaleLossTransport (leaf 1).evalMap ∧
        Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core (leaf 1).evalMap.prepare ∧
        ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
          ∀ c r s, ((leaf 1).field.core.cutoff c).value r = ((leaf 1).field.core.cutoff c).value s) ∧
        ∃ (U : Set (ComplexSpace H.ordinaryCount)) (V : ComplexSpace H.ordinaryCount → ℂ)
          (f : Space H.ordinaryCount → ℝ),
          AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain ∧ IsOpen U ∧
          (∀ t ∈ Metric.closedBall H.point X.extension.radius,
            (fun j => (t j : ℂ)) ∈ U) ∧
          AnalyticOnNhd ℂ V U ∧
          (∀ t : Space H.ordinaryCount, (fun j => (t j : ℂ)) ∈ U →
            t ∈ H.coordinates.ordinaryDomain ∧ V (fun j => (t j : ℂ)) = (f t : ℂ)) ∧
          (∀ x ∈ X.field.core.realDomain,
            (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U) ∧
          ∃ hf₀ : AnalyticAt ℝ f H.point,
            OrdinaryFunctionSourceConstruction X.field U V f hf₀ (leaf 1).field ∧
            PreparedScaleLossTransport (leaf 0).evalMap ∧
            Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core (leaf 0).evalMap.prepare ∧
            ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
              ∀ c r s, ((leaf 0).field.core.cutoff c).value r = ((leaf 0).field.core.cutoff c).value s) ∧
            HEq (leaf 0).evalMap N.evaluationMap ∧
            ∃ (coeff : Bool → (j : Fin H.scaleCount) → LaterRate j → ComplexOrdinaryGerm H.point)
              (rep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (coeff sign j i)),
              N.core = Hilbert16.ExponentialMonomial.displayedCore H.signature X.field.core γ coeff rep ∧
              HEq N.evaluationMap
                (Hilbert16.ExponentialMonomial.displayedPreparedEvaluationMap H.signature X.field.core γ coeff rep) ∧
              (leaf 0).evalMap.prepare = Hilbert16.ExponentialMonomial.displayedSourceRequest H.signature X.field.core γ coeff rep

/-- The complete chosen construction data, with its actual stored map.
Source: 04-calculus.tex:95–158,245–354,623–652; 11-counting.tex:838–879. -/
def BoundedCallData (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (j : Fin T.callCount) (word : List (Fin (T.call j).argumentCount)) (Y : AtomicMapAtom X (.primitive j word)) : Prop :=
      ∃ M : PreparedPacketEvaluationMap X.field.core Y.field.core,
        M = Y.map.val ∧ PreparedScaleLossTransport M ∧
        Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core M.prepare ∧
      ∃ arguments : Space H.ordinaryCount → Space (T.call j).argumentCount,
        AnalyticOnNhd ℝ arguments H.coordinates.ordinaryDomain ∧
        (∀ x ∈ H.coordinates.domain,
          (T.call j).arguments (H.map x) =
            arguments (fun l => x (Fin.castAdd H.freeCount l))) ∧
        ∃ room : Set (Space (T.call j).argumentCount), IsOpen room ∧
          (∀ t ∈ H.coordinates.ordinaryDomain, arguments t ∈ room) ∧
          ∃ extension : Space (T.call j).argumentCount → ℝ,
            AnalyticOnNhd ℝ extension room ∧
            Set.EqOn extension (T.call j).primitive.kernel.transfer
              (room ∩ (T.call j).primitive.kernel.domain) ∧
            ∃ (D : Set (Space H.ordinaryCount)) (g : Space H.ordinaryCount → ℝ),
              D = H.coordinates.ordinaryDomain ∩ arguments ⁻¹' room ∧
              g = (fun t => independentJet word extension (arguments t)) ∧
              IsOpen D ∧ AnalyticOnNhd ℝ g D ∧
              ∃ (U : Set (ComplexSpace H.ordinaryCount))
                (Gc : ComplexSpace H.ordinaryCount → ℂ), IsOpen U ∧
                (∀ t ∈ D, (fun l => (t l : ℂ)) ∈ U) ∧
                AnalyticOnNhd ℂ Gc U ∧
                (∀ t : Space H.ordinaryCount, (fun l => (t l : ℂ)) ∈ U →
                  t ∈ D ∧ Gc (fun l => (t l : ℂ)) = (g t : ℂ)) ∧
                (∀ x ∈ X.field.core.realDomain,
                  (fun l => (x (Fin.castAdd H.freeCount l) : ℂ)) ∈ U) ∧
                ∃ hf₀ : AnalyticAt ℝ g H.point,
                  OrdinaryFunctionSourceConstruction X.field U Gc g hf₀ Y.field

/-- The complete chosen construction data, with its actual stored map.
Source: 04-calculus.tex:95–158,245–354,623–652; 11-counting.tex:838–879. -/
def OrdinaryAnalyticData (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (ar : ℕ) (op : BoundedAnalyticOperation ar)
    (slot : Fin ar → Fin ((a + n + extra) + T.added)) (Y : AtomicMapAtom X (.ordinaryAnalytic ar op slot)) : Prop :=
      ∃ M : PreparedPacketEvaluationMap X.field.core Y.field.core,
        M = Y.map.val ∧ PreparedScaleLossTransport M ∧
        Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core M.prepare ∧
      ∃ args : Space H.ordinaryCount → Space ar,
        AnalyticOnNhd ℝ args H.coordinates.ordinaryDomain ∧
        (∀ x ∈ H.coordinates.domain, args (fun j => x (Fin.castAdd H.freeCount j)) =
          fun j => H.map x (slot j)) ∧
        (∀ t ∈ H.coordinates.ordinaryDomain, args t ∈ Metric.ball op.center op.radius) ∧
        ∃ (U : Set (ComplexSpace H.ordinaryCount))
          (Gc : ComplexSpace H.ordinaryCount → ℂ), IsOpen U ∧ DifferentiableOn ℂ Gc U ∧
          (∀ t ∈ H.coordinates.ordinaryDomain, (fun j => (t j : ℂ)) ∈ U) ∧
          (∀ t : Space H.ordinaryCount, (fun j => (t j : ℂ)) ∈ U →
            t ∈ H.coordinates.ordinaryDomain ∧
              Gc (fun j => (t j : ℂ)) = (op.value (args t) : ℂ)) ∧
          (∀ x ∈ X.field.core.realDomain,
            (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U) ∧
          ∃ hf₀ : AnalyticAt ℝ (fun t => op.value (args t)) H.point,
            OrdinaryFunctionSourceConstruction X.field U Gc
              (fun t => op.value (args t)) hf₀ Y.field

/-- The four mapped constructions retain their complete source data on one
actual field and its stored evaluation map.
Source: 04-calculus.tex:95–158,245–354,623–652; 11-counting.tex:838–879. -/
inductive Source (H : AtomicFrameChart A) (X : AtomicMapContext H) :
    (e : TerminalAtom T.call) → AtomicMapAtom X e → Prop where
  | coordinate {j} {Y : AtomicMapAtom X (.coordinate j)} :
      CoordinateData H X j Y → Source H X (.coordinate j) Y
  | affineExponential {c v} {Y : AtomicMapAtom X (.affineExponential c v)} :
      AffineExponentialData H X c v Y → Source H X (.affineExponential c v) Y
  | boundedCall {j word} {Y : AtomicMapAtom X (.primitive j word)} :
      (H.input j).IsOrdinary → BoundedCallData H X j word Y → Source H X (.primitive j word) Y
  | ordinaryAnalytic {ar op slot} {Y : AtomicMapAtom X (.ordinaryAnalytic ar op slot)} :
      OrdinaryAnalyticData H X ar op slot Y → Source H X (.ordinaryAnalytic ar op slot) Y

/-- Every retained construction certifies its actual stored preparation map.
Source: 04-calculus.tex:245–354,623–652. -/
theorem Source.domainPullbacks {H : AtomicFrameChart A} {X : AtomicMapContext H}
    {e : TerminalAtom T.call} {Y : AtomicMapAtom X e} (h : Source H X e Y) :
    Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core Y.map.val.prepare := by
  cases h with
  | coordinate h =>
      obtain ⟨s, leaf, p, M, hstored, hscale, hdomains, hrest⟩ := h
      rwa [hstored] at hdomains
  | affineExponential h =>
      obtain ⟨leaf, M, hstored, hscale, hdomains, hrest⟩ := h
      rwa [hstored] at hdomains
  | boundedCall hj h =>
      obtain ⟨M, hstored, hscale, hdomains, hrest⟩ := h
      rwa [hstored] at hdomains
  | ordinaryAnalytic h =>
      obtain ⟨M, hstored, hscale, hdomains, hrest⟩ := h
      rwa [hstored] at hdomains

end Hilbert16.RawPackets.AtomicMapPreparation
