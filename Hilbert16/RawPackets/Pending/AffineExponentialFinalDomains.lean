import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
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
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.AffineExponentialAtomMap
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.MonomialFieldDomains
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.OrdinaryFieldDomains
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialFieldDomains
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-! # Affine exponentials retaining both chosen leaf preparation domains

Source: 11-counting.tex:838–871; 02-flags.tex:109–133;
03-separation.tex:91–112; 04-calculus.tex:95–158,315–354,623–652.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers
open scoped Topology

open Hilbert16.PacketCalculus in
/-- The affine exponential retains its actual final evaluation map,
its preparation domain certificate and its canonical polynomial data and paths.
The complete ordinary and monomial source witnesses belong to the same
chosen leaf fields and maps.
Source: 11-counting.tex:838–871; 02-flags.tex:109–188;
03-separation.tex:91–112; 04-calculus.tex:95–158,245–354,623–652. -/
theorem affineExponentialAtom_map_with_domainPullbacks
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (c : ℝ) (v : Space ((a + n + extra) + T.added)) :
    ∃ Y : AtomicMapAtom X (.affineExponential c v),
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
              (leaf 0).evalMap.prepare = Hilbert16.ExponentialMonomial.displayedSourceRequest H.signature X.field.core γ coeff rep := by
  classical
  have haff := H.affine
  unfold FlagAffine at haff
  choose cc r _hsupport hr hform using haff
  -- The exponent collects into dependent scales and an ordinary remainder.
  let γ : Space H.scaleCount := fun l => -(∑ j, v j * cc j l)
  let f : Space H.ordinaryCount → ℝ := fun t => Real.exp (c + ∑ j, v j * r j t)
  have hform' : ∀ j, ∀ x ∈ H.coordinates.domain, H.map x j =
      ∑ l, cc j l * H.coordinates.scale x l + r j (fun q => x (Fin.castAdd H.freeCount q)) :=
    fun j x hx => hform j x hx
  have hf : AnalyticOnNhd ℝ f H.coordinates.ordinaryDomain := by
    intro t ht
    have hsum : AnalyticAt ℝ (fun t => ∑ j, v j * r j t) t :=
      Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.fun_mul (hr j t ht)
    exact analyticAt_rexp.comp (analyticAt_const.fun_add hsum)
  obtain ⟨Q₁, hQ₁, ha₁, hb₁, hl₁, hLift₁, hFree₁, hDom₁, hv₁, M₁, hM₁, hdomains₁, hcutoff₁,
      N, C₁, hTaylor, hC₁, hmap₁, coeff, rep, hcore₁, hdisplayed₁, hprepare₁⟩ :=
    coordinateMonomialField_map_with_domainPullbacks H X γ
  obtain ⟨Q₂, hQ₂, ha₂, hb₂, hl₂, hLift₂, hFree₂, hDom₂, hv₂, M₂, hM₂, hdomains₂, hcutoff₂, U, V, hU, hKU, hV, hVreal, hroom₂, hf₀, hsource₂⟩ :=
    coordinateOrdinaryField_map_with_domainPullbacks H X f hf
  let leaf₁ : LiteralPacketOn H.coordinates X.field :=
    ⟨Q₁, hQ₁, M₁, ha₁, hb₁, hl₁, hLift₁, hFree₁⟩
  let leaf₂ : LiteralPacketOn H.coordinates X.field :=
    ⟨Q₂, hQ₂, M₂, ha₂, hb₂, hl₂, hLift₂, hFree₂⟩
  let leaf : Fin 2 → LiteralPacketOn H.coordinates X.field := ![leaf₁, leaf₂]
  have hdom : ∀ i, (leaf i).field.core.realDomain = X.field.core.realDomain := by
    intro i
    fin_cases i
    · exact hDom₁
    · exact hDom₂
  have hscaleLeaf : ∀ i, PreparedScaleLossTransport (leaf i).evalMap := by
    intro i
    fin_cases i
    · exact hM₁
    · exact hM₂
  let p : RealPacketPolynomial 2 := .mul (.input 0) (.input 1)
  let tuple := literalPacketTuple leaf
  let poly := Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket tuple
    (fun i => (leaf i).evalMap.toLoose) p.complex X.field.data
    (fun i R => (leaf i).evalMap.controlsSame R)
    (fun i => (leaf i).evalMap.growthControlInvariant)
  have hdomains : ∀ i, Hilbert16.FramePolynomial.PreparationDomainPullbacks
      X.field.core (leaf i).evalMap.prepare := by
    intro i
    fin_cases i
    · exact hdomains₁
    · exact hdomains₂
  obtain ⟨Q, hQroom, hQscale, hQval, hQcore, hQrecipe,
      hQdata, hQpath, hQmap, hQprepare, hQdomains, hQcutoff⟩ :=
    polynomialFullRoomField_with_domainPullbacks H.coordinates X.field X.flag leaf p
      hdom hscaleLeaf hdomains
  refine ⟨{ field := Q.field
            flag := Q.flag
            cutoff_values := hQcutoff
            backgroundAtlas := Q.backgroundAtlas
            background := Q.background
            logarithm := Q.logarithm
            lift := Q.lift
            free_domain := Q.free_domain
            input_room := fun x hx => by rwa [hQroom]
            value := ?_
            map := ⟨Q.evalMap, hQscale⟩ }, leaf, Q.evalMap, rfl, hQscale, hQdomains,
    hQroom, hQval, hQcore, hQdata, hQpath, hQmap, hQprepare,
    γ, N, C₁, hTaylor, hC₁, hQrecipe, hM₂, hdomains₂, hcutoff₂,
    U, V, f, hf, hU, hKU, hV, hVreal, hroom₂, hf₀, hsource₂, hM₁, hdomains₁, hcutoff₁,
    hmap₁, coeff, rep, hcore₁, hdisplayed₁, hprepare₁⟩
  intro x hx _
  rw [hQval x (by rwa [hQroom])]
  change Q₁.value x * Q₂.value x = Real.exp (c + ∑ j, v j * H.map x j)
  rw [hv₁ x (by rwa [hDom₁]), hv₂ x (by rwa [hDom₂])]
  have hxd := X.flag.domain hx
  have hmap : ∀ j, H.map x j = ∑ l, cc j l * H.coordinates.scale x l +
      r j (fun q => x (Fin.castAdd H.freeCount q)) := fun j => hform' j x hxd
  simp only [hmap, γ, f]
  rw [← Real.exp_add]
  congr 1
  have key : ∑ l, (∑ j, v j * cc j l) * H.coordinates.scale x l =
      ∑ j, v j * ∑ l, cc j l * H.coordinates.scale x l := by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  simp only [neg_mul, Finset.sum_neg_distrib, neg_neg, mul_add, Finset.sum_add_distrib]
  rw [key]
  ring


end Hilbert16.RawPackets
