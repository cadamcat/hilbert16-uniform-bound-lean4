import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PlannedPacketEstimates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionPacket
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FrameMaps.LiteralOrdinarySourcePreparation
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Core
import Hilbert16.OrdinaryPacketPackages.Pending.FunctionSource.Input
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicMapPreparationSources
import Hilbert16.RawPackets.AtomicOrdinaryLiteralSources
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.AffineExponentialFinalDomains
import Hilbert16.RawPackets.Pending.CoordinateAtomFinalDomains
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialFieldDomains
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Mapped polynomial atoms with their actual ordinary and monomial cores -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets.AtomicMapPreparation

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.PacketCalculus
  Hilbert16.RawPacketCovers Hilbert16.OneRateLayers Hilbert16.ExponentialMonomial
  Hilbert16.OrdinaryPacketPackages.FunctionSource

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
  {H : AtomicFrameChart A} (X : AtomicMapContext H)

local notation "Leaf" => LiteralPacketOn H.coordinates X.field
local notation "Core" => PacketCore (FlagLift H.signature) H.signature H.ordinaryCount H.point

private def OrdinaryLeaf (Q : Leaf) : Prop :=
  PreparedScaleLossTransport Q.evalMap ∧
  Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core Q.evalMap.prepare ∧
  ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
    ∀ c r s, (Q.field.core.cutoff c).value r = (Q.field.core.cutoff c).value s) ∧
  ∃ (f : Space H.ordinaryCount → ℝ) (U : Set (ComplexSpace H.ordinaryCount))
    (V : ComplexSpace H.ordinaryCount → ℂ),
    AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain ∧ IsOpen U ∧
    (∀ t ∈ Metric.closedBall H.point X.extension.radius, (fun j => (t j : ℂ)) ∈ U) ∧
    AnalyticOnNhd ℂ V U ∧
    (∀ t : Space H.ordinaryCount, (fun j => (t j : ℂ)) ∈ U →
      t ∈ H.coordinates.ordinaryDomain ∧ V (fun j => (t j : ℂ)) = (f t : ℂ)) ∧
    (∀ x ∈ X.field.core.realDomain, (fun j => (x (Fin.castAdd H.freeCount j) : ℂ)) ∈ U) ∧
    ∃ hf : AnalyticAt ℝ f H.point, OrdinaryFunctionSourceConstruction X.field U V f hf Q.field

private def MonomialLeaf (Q : Leaf) : Prop :=
  ∃ (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
    (C : Hilbert16.TerminalModels.TerminalRecipe.MonomialFieldConstruction X.field γ N),
    N.formalUnit = taylorUnit X.field.core γ ∧ C.field = Q.field ∧
    PreparedScaleLossTransport Q.evalMap ∧
    Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core Q.evalMap.prepare ∧
    ((∀ c r s, (X.field.core.cutoff c).value r = (X.field.core.cutoff c).value s) →
      ∀ c r s, (Q.field.core.cutoff c).value r = (Q.field.core.cutoff c).value s) ∧
    HEq Q.evalMap N.evaluationMap ∧
    ∃ (coeff : Bool → (j : Fin H.scaleCount) → LaterRate j → ComplexOrdinaryGerm H.point)
      (rep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (coeff sign j i)),
      N.core = displayedCore H.signature X.field.core γ coeff rep ∧
      HEq N.evaluationMap (displayedPreparedEvaluationMap H.signature X.field.core γ coeff rep) ∧
      Q.evalMap.prepare = displayedSourceRequest H.signature X.field.core γ coeff rep

/-- The nonterminal raw fields of the leaves are the literal ordinary
function or displayed monomial constructions. Source: `04-calculus.tex:95–109,245–354,623–652`. -/
def LiteralPolynomialLeaf (C : Core) : Prop :=
  (∃ I : Input H.ordinaryCount H.point, C = I.core X.field) ∨
    ∃ (γ : Space H.scaleCount)
      (coeff : Bool → (j : Fin H.scaleCount) → LaterRate j → ComplexOrdinaryGerm H.point)
      (rep : ∀ sign j i, OrdinaryCoefficient H.ordinaryCount H.point (coeff sign j i)),
      C = displayedCore H.signature X.field.core γ coeff rep

private theorem ordinaryLeaf_literal (old : Leaf) (ordinary : OrdinaryLeaf X old) :
    ∃ Q : Leaf, OrdinaryLeaf X Q ∧ Q.field.core.realDomain = X.field.core.realDomain ∧
      (∀ x ∈ X.field.core.realDomain, Q.field.value x = old.field.value x) ∧
      ∃ I : Input H.ordinaryCount H.point, Q.field.core = I.core X.field := by
  obtain ⟨_, _, _, f, U, V, analytic, openU, ball, analyticV, real, room, _, source⟩ := ordinary
  obtain ⟨Q, flag, atlas, bg, logs, lift, free, domain, value, M, scale, pullbacks, cutoff,
    hf, receipt, I, core⟩ :=
    Hilbert16.FrameMaps.exists_scaledOrdinaryFunction_with_literalSource X.field H.coordinates X.flag U
      openU V analyticV.differentiableOn f (fun t ht => (real t ht).2) room
  have oldRoom : X.field.core.realDomain ⊆ old.field.core.realDomain := by
    intro x hx
    rw [source.2.2.2.2.1]
    exact ⟨hx, room x hx⟩
  refine ⟨⟨Q, flag, M, atlas, bg, logs, lift, free⟩, ?_, domain, ?_, I, core⟩
  · exact ⟨scale, pullbacks, cutoff, f, U, V, analytic, openU, ball, analyticV, real, room, hf, receipt⟩
  · intro x hx
    exact (value x (domain.symm ▸ hx)).trans (source.1.2.2.1 x (oldRoom hx)).symm

private theorem monomialLeaf_literal (Q : Leaf) (source : MonomialLeaf X Q) :
    Q.field.core.realDomain = X.field.core.realDomain ∧ LiteralPolynomialLeaf X Q.field.core := by
  obtain ⟨γ, M, C, _, field, _, _, _, _, coeff, rep, core, _, _⟩ := source
  have formula : Q.field.core = displayedCore H.signature X.field.core γ coeff rep := by
    rw [← field, C.core, core]
  exact ⟨by rw [formula]; rfl, Or.inr ⟨γ, coeff, rep, formula⟩⟩

private theorem coordinateLeaf_literal (old : Leaf) (source : OrdinaryLeaf X old ∨ MonomialLeaf X old) :
    ∃ Q : Leaf, (OrdinaryLeaf X Q ∨ MonomialLeaf X Q) ∧
      Q.field.core.realDomain = X.field.core.realDomain ∧
      (∀ x ∈ X.field.core.realDomain, Q.field.value x = old.field.value x) ∧ LiteralPolynomialLeaf X Q.field.core := by
  rcases source with ordinary | monomial
  · obtain ⟨Q, hQ, domain, value, I, core⟩ := ordinaryLeaf_literal X old ordinary
    exact ⟨Q, Or.inl hQ, domain, value, Or.inl ⟨I, core⟩⟩
  · obtain ⟨domain, literal⟩ := monomialLeaf_literal X old monomial
    exact ⟨old, Or.inr monomial, domain, fun _ _ => rfl, literal⟩

/-- A coordinate atom built from the same real polynomial has its complete
preparation certificate on the exact literal leaf cores. Source:
`04-calculus.tex:95–109,223–241,245–354,623–652`; `11-counting.tex:838–879`. -/
theorem coordinateAtom_literalSource (j : Fin ((a + n + extra) + T.added)) :
    ∃ Z : AtomicMapAtom X (.coordinate j), Source H X (.coordinate j) Z ∧
      ∃ (s : ℕ) (leaf : Fin s → Leaf) (p : RealPacketPolynomial s),
        Z.field.core = polyOrdinaryTerminalCore (literalPacketTuple leaf) p.complex ∧
          ∀ i, LiteralPolynomialLeaf X (leaf i).field.core := by
  obtain ⟨Y, s, old, p, _, _, _, _, oldDomain, oldValue, _, _, _, _, _, _, oldSource⟩ :=
    coordinateAtom_map_with_domainPullbacks H X j
  change ∀ i, OrdinaryLeaf X (old i) ∨ MonomialLeaf X (old i) at oldSource
  choose leaf source domain same literal using fun i => coordinateLeaf_literal X (old i) (oldSource i)
  have scales (i : Fin s) : PreparedScaleLossTransport (leaf i).evalMap := by
    rcases source i with h | ⟨_, _, _, _, _, h, _⟩
    · exact h.1
    · exact h
  have domains (i : Fin s) : Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core (leaf i).evalMap.prepare := by
    rcases source i with h | ⟨_, _, _, _, _, _, h, _⟩
    · exact h.2.1
    · exact h
  obtain ⟨Q, hQroom, hQscale, hQval, hQcore, hQrecipe, hQdata, hQpath, hQmap, hQprepare,
    hQdomains, hQcutoff⟩ := polynomialFullRoomField_with_domainPullbacks H.coordinates X.field X.flag
      leaf p domain scales domains
  let Z : AtomicMapAtom X (.coordinate j) :=
    { field := Q.field
      flag := Q.flag
      cutoff_values := hQcutoff
      backgroundAtlas := Q.backgroundAtlas
      background := Q.background
      logarithm := Q.logarithm
      lift := Q.lift
      free_domain := Q.free_domain
      input_room := fun _ hx => hQroom.symm ▸ hx
      value := fun x hx selected => by
        rw [hQval x (hQroom.symm ▸ hx), funext (fun i => same i x hx), ← oldValue x (oldDomain.symm ▸ hx)]
        exact Y.value x hx selected
      map := ⟨Q.evalMap, hQscale⟩ }
  exact ⟨Z, .coordinate ⟨s, leaf, p, Q.evalMap, rfl, hQscale, hQdomains, hQroom, hQval,
    hQcore, hQdata, hQpath, hQmap, hQprepare, hQrecipe, source⟩, s, leaf, p, hQcore, literal⟩

/-- The affine exponential retains the displayed monomial and constructs
the ordinary multiplier on its literal representatives. Both are leaves
of its actual product core and preparation map. Source:
`04-calculus.tex:95–109,223–241,245–354,623–652`; `11-counting.tex:838–879`. -/
theorem affineExponentialAtom_literalSource (c : ℝ) (v : Space ((a + n + extra) + T.added)) :
    ∃ Z : AtomicMapAtom X (.affineExponential c v), Source H X (.affineExponential c v) Z ∧
      ∃ (leaf : Fin 2 → Leaf),
        Z.field.core = polyOrdinaryTerminalCore (literalPacketTuple leaf)
          ((.mul (.input 0) (.input 1) : RealPacketPolynomial 2).complex) ∧
          ∀ i, LiteralPolynomialLeaf X (leaf i).field.core := by
  obtain ⟨Y, old, _, _, _, _, oldDomain, oldValue, _, _, _, _, _, γ, N, C, taylor, field, _,
    scale₁, domains₁, cutoff₁, U, V, f, analytic, openU, ball, analyticV, real, room, hf, ordinary,
    scale₀, domains₀, cutoff₀, map₀, coeff, rep, displayed, mapDisplay, prepare⟩ :=
    affineExponentialAtom_map_with_domainPullbacks H X c v
  have ordinary₁ : OrdinaryLeaf X (old 1) :=
    ⟨scale₁, domains₁, cutoff₁, f, U, V, analytic, openU, ball, analyticV, real, room, hf, ordinary⟩
  have monomial₀ : MonomialLeaf X (old 0) :=
    ⟨γ, N, C, taylor, field, scale₀, domains₀, cutoff₀, map₀, coeff, rep, displayed, mapDisplay, prepare⟩
  obtain ⟨leaf₁, source₁, room₁, same₁, I, core₁⟩ := ordinaryLeaf_literal X (old 1) ordinary₁
  obtain ⟨room₀, literal₀⟩ := monomialLeaf_literal X (old 0) monomial₀
  obtain ⟨newScale₁, newDomains₁, newCutoff₁, g, W, Gc, hganalytic, openW, hball, hGc,
    hreal, hroom, hg, newOrdinary⟩ := source₁
  let leaf : Fin 2 → Leaf := ![old 0, leaf₁]
  have domain (i : Fin 2) : (leaf i).field.core.realDomain = X.field.core.realDomain := by
    fin_cases i
    · exact room₀
    · exact room₁
  have scale (i : Fin 2) : PreparedScaleLossTransport (leaf i).evalMap := by
    fin_cases i
    · exact scale₀
    · exact newScale₁
  have domains (i : Fin 2) : Hilbert16.FramePolynomial.PreparationDomainPullbacks X.field.core (leaf i).evalMap.prepare := by
    fin_cases i
    · exact domains₀
    · exact newDomains₁
  have same (x) (hx : x ∈ X.field.core.realDomain) (i : Fin 2) :
      (leaf i).field.value x = (old i).field.value x := by
    fin_cases i
    · rfl
    · exact same₁ x hx
  let p : RealPacketPolynomial 2 := .mul (.input 0) (.input 1)
  obtain ⟨Q, hQroom, hQscale, hQval, hQcore, hQrecipe, hQdata, hQpath, hQmap, hQprepare,
    hQdomains, hQcutoff⟩ := polynomialFullRoomField_with_domainPullbacks H.coordinates X.field X.flag
      leaf p domain scale domains
  let Z : AtomicMapAtom X (.affineExponential c v) :=
    { field := Q.field
      flag := Q.flag
      cutoff_values := hQcutoff
      backgroundAtlas := Q.backgroundAtlas
      background := Q.background
      logarithm := Q.logarithm
      lift := Q.lift
      free_domain := Q.free_domain
      input_room := fun _ hx => hQroom.symm ▸ hx
      value := fun x hx selected => by
        rw [hQval x (hQroom.symm ▸ hx), funext (same x hx)]
        exact (oldValue x (oldDomain.symm ▸ hx)).symm.trans (Y.value x hx selected)
      map := ⟨Q.evalMap, hQscale⟩ }
  refine ⟨Z, .affineExponential ⟨leaf, Q.evalMap, rfl, hQscale, hQdomains, hQroom, hQval, hQcore,
    hQdata, hQpath, hQmap, hQprepare, γ, N, C, taylor, field, hQrecipe, newScale₁, newDomains₁,
    newCutoff₁, W, Gc, g, hganalytic, openW, hball, hGc, hreal, hroom, hg, newOrdinary,
    scale₀, domains₀, cutoff₀, map₀, coeff, rep, displayed, mapDisplay, prepare⟩, leaf, hQcore, ?_⟩
  intro i
  fin_cases i
  · exact literal₀
  · exact Or.inl ⟨I, core₁⟩

#print axioms coordinateAtom_literalSource
#print axioms affineExponentialAtom_literalSource

end Hilbert16.RawPackets.AtomicMapPreparation
