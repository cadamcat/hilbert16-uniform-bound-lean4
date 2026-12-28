import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTuple
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTupleEvalMap
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.ExponentialMonomial.DisplayedCore
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedPreparedEvaluationMap
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorTree
import Hilbert16.FrameMaps.CanonicalMonomialSourcePreparation
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.DisplayedMapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.PacketCalculus.RealMonomial
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.TerminalAtlas.RootAdapter.Pending.ReplayedMappedLeaves
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedCoreFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedMonomialFamily
import Hilbert16.TerminalAtlas.RootAdapter.Pending.UnusedRawFamily
/-! # Normalizing the replayed residuals on their common chart

Each selected weight is calculated on the actual residual's frame and the
product retains its core and datum. Source: `04-calculus.tex:245–354`,
`11-counting.tex:864–894`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Joint

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected weight on the residual's own real room uses the canonical
Taylor unit of that same residual. -/
def replayedWeight (P : PacketCore Tag F n b) (data : PacketData P) (γ : Space m) :
    MonomialPacket P γ :=
  (Hilbert16.FrameMaps.exists_canonicalMonomialPacket_with_domainPullbacks P data γ).choose

/-- The selected weight is a displayed monomial. Source: `04-calculus.tex:315–354`. -/
theorem replayedWeight_core (P : PacketCore Tag F n b) (data : PacketData P) (γ : Space m) :
    ∃ coeff rep, (replayedWeight P data γ).core =
      Hilbert16.ExponentialMonomial.displayedCore F P γ coeff rep := by
  obtain ⟨_,_,_,_,_,coeff,rep,core,_⟩ :=
    (Hilbert16.FrameMaps.exists_canonicalMonomialPacket_with_domainPullbacks P data γ).choose_spec
  exact ⟨coeff,rep,core⟩

open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial in
/-- The map of the selected weight carries its local samples.
Source: `04-calculus.tex:95–109,223–241,315–354`. -/
theorem replayedWeight_samples (P : PacketCore Tag F n b) (data : PacketData P) (γ : Space m) :
    Nonempty (MapSampleTransport (replayedWeight P data γ).evaluationMap.toLoose) := by
  obtain ⟨_,_,_,_,_,coeff,rep,core,map,_⟩ :=
    (Hilbert16.FrameMaps.exists_canonicalMonomialPacket_with_domainPullbacks P data γ).choose_spec
  exact mapSamples_of_heq core map (displayedMapSamples P γ coeff rep)

/-- The concrete product of a replayed residual and its displayed weight. -/
def replayedNormalizationProduct (P : PacketCore Tag F n b) (data : PacketData P)
    (paths : PacketPathSupply P data) (γ : Space m) :
    PolynomialPacket (monomialPacketTuple P data paths (replayedWeight P data γ))
      (.mul (.input 0) (.input 1)) :=
  let M := replayedWeight P data γ
  let pair := monomialPacketTuple P data paths M
  let maps := monomialPacketTupleEvalMap P data paths M
  Hilbert16.PacketCalculus.polyOrdinaryPolynomialPacket pair (fun i => (maps i).toLoose)
    (.mul (.input 0) (.input 1)) data (fun i R => (maps i).controlsSame R)
    (fun i => (maps i).growthControlInvariant)

/-- Keep the coefficient and central formula of the chosen weight on the
same residual core used by the product. -/
theorem replayedWeight_displayed (P : PacketCore Tag F n b) (data : PacketData P) (γ : Space m) :
    RootExpression.displayed γ (replayedWeight P data γ).core := by
  let M := replayedWeight P data γ
  have taylor : M.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit P γ :=
    (Hilbert16.FrameMaps.exists_canonicalMonomialPacket_with_domainPullbacks P data γ).choose_spec.2.1
  refine ⟨P,⟨M.actual⟩,?_⟩
  funext sign
  apply Hilbert16.Retest.CoefficientArray.toHahnSeries_injective
  rw [Hilbert16.ExponentialMonomial.taylorTree_formal, M.formal, taylor]

private def replayedNormalizedMember {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (i : Fin s) (weight : Option (Space m)) :
    Σ (atom : FrameAtom C) (data : PacketData atom.core), PacketPathSupply atom.core data :=
  match weight with
  | none =>
    ⟨⟨A.core i,A.backgroundAtlas i,A.background i,A.logarithm i,A.lift i,A.free_domain i⟩,
      A.data i,A.path_supply i⟩
  | some γ =>
    let product := replayedNormalizationProduct (A.core i) (A.data i) (A.path_supply i) γ
    let restrict := product.actual.restriction
    ⟨⟨product.core,restrict.backgroundAtlas.trans (A.backgroundAtlas i),
      restrict.background.trans (A.background i),restrict.logarithm.trans (A.logarithm i),
      restrict.lift.trans (A.lift i),product.free_domain.trans (A.free_domain i)⟩,
      product.data,product.path_supply⟩

/-- Normalize the literal residuals on the common chart using one chosen
weight per shifted residual. The absent weight retains the original packet.
Source: `04-calculus.tex:245–354`, `11-counting.tex:864–879`. -/
def replayedNormalizedTuple {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (weights : Fin s → Option (Space m)) : PacketTuple C s :=
  let member := fun i => replayedNormalizedMember A i (weights i)
  { core := fun i => (member i).1.core
    data := fun i => (member i).2.1
    path_supply := fun i => (member i).2.2
    backgroundAtlas := fun i => (member i).1.backgroundAtlas_frame
    background := fun i => (member i).1.background_frame
    logarithm := fun i => (member i).1.logarithm_frame
    lift := fun i => (member i).1.realLift_frame
    free_domain := fun i => (member i).1.freeDomain_frame }

/-- Recover the literal core selected at one normalization operand. -/
theorem replayedNormalizedTuple_core {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (weights : Fin s → Option (Space m)) (i : Fin s) :
    (replayedNormalizedTuple A weights).core i = match weights i with
      | none => A.core i
      | some γ => (replayedNormalizationProduct (A.core i) (A.data i) (A.path_supply i) γ).core := by
  cases h : weights i <;> simp only [replayedNormalizedTuple,replayedNormalizedMember,h]

/-- Normalization by weights which vanish at the inserted nodes keeps the raw
clauses there. Source: `04-calculus.tex:95–109,245–354,1107–1137`. -/
theorem replayedNormalizedTuple_rawUnused {C : PacketCore Tag F n b} {D : RealFlagCoordinates F n b}
    (frame : RootFrame D C) (A : PacketTuple C s) {m₀ : ℕ} {node : Fin m₀ ↪o Fin m} {O : Set (ComplexSpace n)}
    (raw : ∀ i, PacketCalculus.RawUnused node (A.core i).coefficientFamily O) (weights : Fin s → Option (Space m))
    (unused : ∀ i, ∀ γ ∈ weights i, ∀ j, j ∉ Set.range node → γ j = 0) (i : Fin s) :
    PacketCalculus.RawUnused node ((replayedNormalizedTuple A weights).core i).coefficientFamily O := by
  rw [replayedNormalizedTuple_core]
  cases weight : weights i with
  | none => exact raw i
  | some γ =>
    let M := replayedWeight (A.core i) (A.data i) γ
    let pair := monomialPacketTuple (A.core i) (A.data i) (A.path_supply i) M
    have product : PacketCalculus.RawUnused node
        (PacketCalculus.polyOrdinaryTerminalCore pair (.mul (.input 0) (.input 1))).coefficientFamily O := by
      intro j inserted
      refine PacketCalculus.polyOrdinaryTerminalCore_unused pair (fun l => ?_) _
      refine Fin.cases ?_ (fun _ => ?_) l
      · exact raw i j inserted
      · obtain ⟨coeff,rep,core⟩ := replayedWeight_core (A.core i) (A.data i) γ
        change PacketCalculus.UnusedFamily (replayedWeight (A.core i) (A.data i) γ).core.coefficientFamily O j
        rw [core]
        exact Hilbert16.ExponentialMonomial.displayedCore_rawUnused (frame.of_operand A i) γ coeff rep (unused i γ weight) O j inserted
    exact product

/-- The selected weight evaluates at the actual independent chart scales. -/
theorem replayedWeight_value {D : RealFlagCoordinates F n b}
    (P : PacketCore Tag F n b) (data : PacketData P) (γ : Space m)
    (scales : ∀ x ∈ P.realDomain, P.realScaleFunction x = D.scale x)
    (x : Space (n + k)) (hx : x ∈ (replayedWeight P data γ).core.realDomain) :
    (replayedWeight P data γ).core.realFunction x =
      ((RootExpression.monomial (C := D) γ).eval x : ℂ) := by
  let M := replayedWeight P data γ
  rw [← M.core.realFunction_identity x hx, M.real_identity]
  simp only [Hilbert16.PacketCalculus.real_scale_complex,
    scales x (M.actual.restriction.real_subset hx), RootExpression.eval,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Each normalized operand is built from its actual residual and selected
weight. Its real reading is the corresponding shifted chart expression. -/
theorem replayedNormalizedTuple_built {C : PacketCore Tag F n b}
    {D : RealFlagCoordinates F n b} (A : PacketTuple C s)
    (g : Fin s → RootExpression D) (weights : Fin s → Option (Space m))
    (built : ∀ i, (g i).built (A.core i))
    (actual : ∀ i x, x ∈ (A.core i).realDomain → (A.core i).realFunction x = ((g i).eval x : ℂ))
    (scales : ∀ i x, x ∈ (A.core i).realDomain → (A.core i).realScaleFunction x = D.scale x) :
    ∀ i, ((g i).shift (weights i)).built ((replayedNormalizedTuple A weights).core i) ∧
      ∀ x ∈ ((replayedNormalizedTuple A weights).core i).realDomain,
        ((replayedNormalizedTuple A weights).core i).realFunction x = (((g i).shift (weights i)).eval x : ℂ) := by
  intro i
  cases h : weights i with
  | none =>
    simpa only [replayedNormalizedTuple,replayedNormalizedMember,h,RootExpression.shift] using
      And.intro (built i) (actual i)
  | some γ =>
    let M := replayedWeight (A.core i) (A.data i) γ
    let pair := monomialPacketTuple (A.core i) (A.data i) (A.path_supply i) M
    let product := replayedNormalizationProduct (A.core i) (A.data i) (A.path_supply i) γ
    let children : Fin 2 → RootExpression D := ![g i,.monomial γ]
    have joint : RootExpression.joint (.mul (.input 0) (.input 1)) pair.core product.core :=
      polynomial_joint pair _
    have child (j : Fin 2) : (children j).built (pair.core j) ∧
        ∀ x ∈ (pair.core j).realDomain, (pair.core j).realFunction x = ((children j).eval x : ℂ) := by
      fin_cases j
      · exact ⟨built i,actual i⟩
      · exact ⟨replayedWeight_displayed (A.core i) (A.data i) γ,
          replayedWeight_value (A.core i) (A.data i) γ (scales i)⟩
    have core : (replayedNormalizedTuple A weights).core i = product.core := by
      simp only [replayedNormalizedTuple,replayedNormalizedMember,h,product]
    rw [core]
    refine ⟨⟨pair.core,joint,child⟩,?_⟩
    intro x hx
    have read := funext fun j => (child j).2 x (joint.1 j hx)
    rw [joint.2.2.1 x hx, read]
    change ((children 0).eval x : ℂ) * ((children 1).eval x : ℂ) =
      ((((children 0).eval x : ℂ) * ((children 1).eval x : ℂ)).re : ℂ)
    rw [← Complex.ofReal_mul, Complex.ofReal_re]

#print axioms replayedWeight_displayed
#print axioms replayedNormalizedTuple
#print axioms replayedNormalizedTuple_rawUnused
#print axioms replayedNormalizedTuple_built

end Hilbert16.CleanRoom.Joint
