import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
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
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.FrameMaps.Pending.ScaledOrdinaryFunction
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolynomialScaleLossTransport
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.MonomialField
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.OrdinaryField
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialField
import Hilbert16.RawPackets.Pending.CoordinateAtomFrame.PolynomialRoom
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
noncomputable section

namespace Hilbert16.RawPackets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPacketCovers

open Hilbert16.PacketCalculus in
/-- Polynomial maps carry the factor bounds of their input maps at every modulus.
Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,407–429. -/
private theorem polynomialScaleTransport {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (M : ∀ i, PreparedPacketEvaluationMap C (A.core i))
    (hM : ∀ i, PreparedScaleLossTransport (M i)) (p : PacketPolynomial s) :
    PreparedScaleLossTransport
      (Hilbert16.PacketCalculus.polyOrdinaryPreparedMap
        (Hilbert16.PacketCalculus.polySourceTuple A (fun i => (M i).toLoose)) p
        (fun i R => (M i).controlsSame R) (fun i => (M i).growthControlInvariant)) := by
  exact Hilbert16.PacketCalculus.polynomialScaleLossTransport A M hM p

/-- An affine exponential retains the sources of its two literal factors and product.
Source: 11-counting.tex:838–862; 02-flags.tex:109–133; 04-calculus.tex:315–354.
Proof sketch: H.affine expresses each enlarged coordinate as a finite linear
combination of dependent scales and an ordinary analytic remainder. Collect
c + Σ v_i map_i into Σ d_l scale_l + r. Its exponential is the current
monomial at -d times the ordinary analytic factor exp r. Apply the full-room
monomial and ordinary constructors and polynomial product with their scale
transport sidecars. No boundedness claim about a promoted exponential occurs. -/
theorem affineExponentialAtom_map_with_source
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (c : ℝ) (v : Space ((a + n + extra) + T.added)) :
    ∃ Y : AtomicMapAtom X (.affineExponential c v),
      ∃ (leaf : Fin 2 → LiteralPacketOn H.coordinates X.field)
        (γ : Space H.scaleCount) (N : MonomialPacket X.field.core γ)
        (C₁ : Hilbert16.TerminalModels.TerminalRecipe.MonomialFieldConstruction X.field γ N),
        N.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit X.field.core γ ∧
        C₁.field = (leaf 0).field ∧
        Nonempty (Hilbert16.TerminalModels.TerminalRecipe.RealPolynomialRecipe X.field
          (fun i => (leaf i).field)
          ((.mul (.input 0) (.input 1) : RealPacketPolynomial 2).complex) Y.field) ∧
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
            OrdinaryFunctionSourceConstruction X.field U V f hf₀ (leaf 1).field := by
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
  obtain ⟨Q₁, hQ₁, ha₁, hb₁, hl₁, hLift₁, hFree₁, hDom₁, hv₁, M₁, hM₁, N, C₁, hTaylor, hC₁⟩ :=
    coordinateMonomialField_map_with_construction H X γ
  obtain ⟨Q₂, hQ₂, ha₂, hb₂, hl₂, hLift₂, hFree₂, hDom₂, hv₂, M₂, hM₂, hcutoff₂, U, V, hU, hKU, hV, hVreal, hroom₂, hf₀, hsource₂⟩ :=
    coordinateOrdinaryField_map_with_source H X f hf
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
  have hroom : poly.core.realDomain = X.field.core.realDomain :=
    polyOrdinaryTerminalCore_fullRoom tuple
      (fun i x hx => by
        change x ∈ (leaf i).field.core.realDomain
        rw [hdom i]
        exact hx) p.complex
  have hscale : PreparedScaleLossTransport poly.evaluationMap :=
    polynomialScaleTransport tuple (fun i => (leaf i).evalMap) hscaleLeaf p.complex
  obtain ⟨Q, hQroom, hQscale, hQval, hQcore, hQrecipe⟩ :=
    polynomialFullRoomField_with_recipe H.coordinates X.field X.flag leaf p poly hroom hscale
  refine ⟨{ field := Q.field
            flag := Q.flag
            cutoff_values := by
              intro hcutoff
              rw [hQcore]
              exact hcutoff
            backgroundAtlas := Q.backgroundAtlas
            background := Q.background
            logarithm := Q.logarithm
            lift := Q.lift
            free_domain := Q.free_domain
            input_room := fun x hx => by rwa [hQroom]
            value := ?_
            map := ⟨Q.evalMap, hQscale⟩ }, leaf, γ, N, C₁, hTaylor, hC₁, hQrecipe,
    U, V, f, hf, hU, hKU, hV, hVreal, hroom₂, hf₀, hsource₂⟩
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

/-- An affine exponential on the initial affine chart has a full map.
Source: 11-counting.tex:838–862; 02-flags.tex:109–133; 04-calculus.tex:315–354. -/
theorem affineExponentialAtom_map
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A) (X : AtomicMapContext H)
    (c : ℝ) (v : Space ((a + n + extra) + T.added)) :
    Nonempty (AtomicMapAtom X (.affineExponential c v)) := by
  obtain ⟨Y, _⟩ := affineExponentialAtom_map_with_source H X c v
  exact ⟨Y⟩

end Hilbert16.RawPackets
