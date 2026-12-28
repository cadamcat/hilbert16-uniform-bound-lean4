import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Atom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.SquaresField
import Hilbert16.RawPackets.ResidualMonomialLibraries
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.ShiftedCentral
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.ShiftedFacts
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.Tuple
/-! # Sourced normalization from jointly selected complete packets

Source: 04-calculus.tex:245–354,407–429; 11-counting.tex:872–879.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.ResidualNormalization
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.TerminalModels.TerminalRecipe

/-- The exact complete data and paths of a finite polynomial family. -/
def polynomialFamilyTuple {Tag : Type} {m n k s r : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {B : PacketTuple C s}
    {p : Fin r → PacketPolynomial s} (Pp : ∀ j, FramePolynomialPacket B (p j)) :
    PacketTuple C r where
  core := fun j => (Pp j).core
  data := fun j => (Pp j).data
  path_supply := fun j => (Pp j).path_supply
  backgroundAtlas := fun j => (Pp j).backgroundAtlas
  background := fun j => (Pp j).background
  logarithm := fun j => (Pp j).logarithm
  lift := fun j => (Pp j).lift
  free_domain := fun j => (Pp j).free_domain

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence}

/-- Keep the chosen normalization products, scalar and all three preceding
libraries together on the same original context. -/
def normalizationSourceFromPackets
    (source : TerminalRawPacketData T)
    (hstates : ∀ h, ∃ R₀ : PacketRequest source.scaleCount source.ordinaryCount
        source.freeCount source.point,
      (source.context.data.availability.state h).request =
        (source.context.data.plan R₀).working)
    {β ι : Type} (Src : β → SeededFrameAtom source.context.core)
    {prepare : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {refines : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prepare R)}
    {W : ι → FrameAtom source.context.core}
    (L : FrameLibraryData source.context.data Src prepare refines W)
    (index : Fin T.equationCount → ι)
    (index_core : ∀ j, (W (index j)).core = (source.raw j).core)
    (δ : Retest.FlagExponent source.scaleCount)
    (hδ : ∀ j sign ν, ν < δ → ((source.raw j).core.tree.array sign).coeff ν = 0)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (hMonUnit : ∀ j, (Mon j).formalUnit = Hilbert16.ExponentialMonomial.taylorUnit
      (source.raw j).core (exponentCoordinates source.scaleCount (-δ)))
    {prep₁ : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {ref₁ : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prep₁ R)}
    (L₁ : FrameLibraryData source.context.data Src prep₁ ref₁
      (Sum.elim W (fun j => residualMonomialAtom source j (Mon j))))
    (hprep₁ : ∀ R, (prepare R).Refines (prep₁ R))
    (Pp : ∀ j : Fin T.equationCount,
      FramePolynomialPacket (frameMonomialTuple source δ Mon) (frameMonomialPoly T.equationCount j))
    {prep₂ : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {ref₂ : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prep₂ R)}
    (L₂ : FrameLibraryData source.context.data Src prep₂ ref₂
      (Sum.elim (Sum.elim W (fun j => residualMonomialAtom source j (Mon j))) (fun j => (Pp j).atom)))
    (hprep₂ : ∀ R, (prep₁ R).Refines (prep₂ R))
    (Q : FramePolynomialPacket (polynomialFamilyTuple Pp) (squaresPolynomial T.equationCount))
    {prep₃ : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {ref₃ : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prep₃ R)}
    (L₃ : FrameLibraryData source.context.data Src prep₃ ref₃
      (Sum.elim (Sum.elim (Sum.elim W (fun j => residualMonomialAtom source j (Mon j)))
        (fun j => (Pp j).atom)) (fun _ : Fin 1 => Q.atom)))
    (hprep₃ : ∀ R, (prep₂ R).Refines (prep₃ R)) :
    ScalarNormalizationSourceData source (.library hstates Src prepare refines W L index index_core) := by
  classical
  let N : Fin T.equationCount → RealPacketField source.Tag source.signature
      source.ordinaryCount source.point := fun j => frameShiftedField source j δ Mon (Pp j)
  have hNorm : ∀ j, (N j).Positive := fun j =>
    frame_shifted_positive source j δ (fun sign ν hν => hδ j sign ν hν) Mon (Pp j)
  have hFlag : ∀ j, FieldFlagIdentity (N j) source.coordinates := fun j =>
    frame_shifted_flag source j δ Mon (Pp j)
  have hRoom : ∀ j, (N j).core.realDomain ⊆ (source.raw j).core.realDomain := fun j =>
    frame_shifted_room source j δ Mon (Pp j)
  have hNormEq : ∀ (j : Fin T.equationCount) (x : Space (source.ordinaryCount + source.freeCount)),
      x ∈ (N j).core.realDomain →
      (source.raw j).value x = (N j).monomial δ x * (N j).value x :=
    fun j x hx => frame_shifted_normalization_eq source j δ Mon (Pp j) hx
  let normTuple := polynomialFamilyTuple Pp
  have htuple : ∀ j, normTuple.core j = (N j).core := fun j => rfl
  let Ssc := squaresField source N normTuple htuple Q
  have hSpos : Ssc.Positive := squaresField_positive source N normTuple htuple Q hNorm
  have hSflag : FieldFlagIdentity Ssc source.coordinates := squaresField_flag source N normTuple htuple Q
  have hSroom : ∀ j, Ssc.core.realDomain ⊆ (N j).core.realDomain := by
    intro j
    have hS : Ssc.core.realDomain = Q.core.realDomain := rfl
    rw [hS]
    exact Q.actual.input_room j
  have hSctx : Ssc.core.realDomain ⊆ source.context.core.realDomain :=
    Q.actual.restriction.real_subset
  have hSsum : ∀ x ∈ Ssc.core.realDomain,
      Ssc.value x = ∑ j, (N j).value x ^ 2 := fun x _ => rfl
  have hStarget : ∀ x ∈ Ssc.core.realDomain, x ∈ source.selected → source.map x ∈ T.domain :=
    fun x hx hs => source.target_room x (Q.actual.restriction.real_subset hx) hs
  let data : ScalarNormalizationData source := {
    normalized := N
    exponent := fun _ => δ
    positive := hNorm
    normalized_flag := hFlag
    raw_room := hRoom
    normalization := fun j x hx => hNormEq j x hx
    scalar := Ssc
    scalar_flag := hSflag
    scalar_positive := hSpos
    scalar_room := hSroom
    sum_squares := hSsum
    scalar_context_subset := hSctx
    scalar_target := hStarget }
  refine {
    normalization := data
    recipe := {
      normalization := fun j => .shifted {
        base := source.context
        arity := T.equationCount + T.equationCount
        tuple := frameMonomialTuple source δ Mon
        rawIndex := finSumFinEquiv (Sum.inl j)
        monomialIndex := finSumFinEquiv (Sum.inr j)
        monomial := Mon j
        taylor_unit := hMonUnit j
        raw_core := frameMonomialTuple_core_inl source δ Mon j
        raw_data := frameMonomialTuple_data_inl source δ Mon j
        monomial_core := frameMonomialTuple_core_inr source δ Mon j
        monomial_data := frameMonomialTuple_data_inr source δ Mon j
        realization := .framed (Pp j) }
      squares := {
        tuple := normTuple
        input_core := htuple
        input_data := fun j => HEq.rfl
        realization := .framed Q } }
    outputSource := .library hstates Src prep₃ ref₃
      (Sum.elim (Sum.elim (Sum.elim W (fun j => residualMonomialAtom source j (Mon j)))
        (fun j => (Pp j).atom)) (fun _ : Fin 1 => Q.atom)) L₃
      (Fin.lastCases (Sum.inr 0) (fun e => Sum.elim
        (fun j => Sum.inl (Sum.inl (Sum.inl (index j))))
        (fun j => Sum.inl (Sum.inr j)) (finSumFinEquiv.symm e))) ?_
    preparationTrace := {
      initialPrepare := prepare
      initialRefines := refines
      InitialIndex := ι
      initialAtoms := W
      initialLibrary := L
      initialIndex := index
      initialCore := index_core
      initialSource := rfl
      monomialPrepare := prep₁
      monomialRefines := ref₁
      MonomialIndex := ι ⊕ Fin T.equationCount
      monomialAtoms := Sum.elim W (fun j => residualMonomialAtom source j (Mon j))
      monomialLibrary := L₁
      productPrepare := prep₂
      productRefines := ref₂
      ProductIndex := (ι ⊕ Fin T.equationCount) ⊕ Fin T.equationCount
      productAtoms := Sum.elim (Sum.elim W (fun j => residualMonomialAtom source j (Mon j))) (fun j => (Pp j).atom)
      productLibrary := L₂
      extendMonomials := hprep₁
      extendProducts := hprep₂
      extendSquares := hprep₃ } }
  intro i
  refine Fin.lastCases ?_ (fun e => ?_) i
  · simp only [normalizationOutputFields, Fin.lastCases_last]
    rfl
  · simp only [normalizationOutputFields, Fin.lastCases_castSucc]
    rcases finSumFinEquiv.symm e with j | j
    · simp only [Sum.elim_inl, Sum.elim_inl]
      exact index_core j
    · simp only [Sum.elim_inr, Sum.elim_inl]
      rfl

/-- Assemble the same chosen source and retain its normalization recipe. -/
theorem normalizationSource_of_packets
    (source : TerminalRawPacketData T)
    (hstates : ∀ h, ∃ R₀ : PacketRequest source.scaleCount source.ordinaryCount
        source.freeCount source.point,
      (source.context.data.availability.state h).request =
        (source.context.data.plan R₀).working)
    {β ι : Type} (Src : β → SeededFrameAtom source.context.core)
    {prepare : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {refines : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prepare R)}
    {W : ι → FrameAtom source.context.core}
    (L : FrameLibraryData source.context.data Src prepare refines W)
    (index : Fin T.equationCount → ι)
    (index_core : ∀ j, (W (index j)).core = (source.raw j).core)
    (δ : Retest.FlagExponent source.scaleCount)
    (hδ : ∀ j sign ν, ν < δ → ((source.raw j).core.tree.array sign).coeff ν = 0)
    (Mon : ∀ j : Fin T.equationCount, MonomialPacket (source.raw j).core
      (exponentCoordinates source.scaleCount (-δ)))
    (hMonUnit : ∀ j, (Mon j).formalUnit = Hilbert16.ExponentialMonomial.taylorUnit
      (source.raw j).core (exponentCoordinates source.scaleCount (-δ)))
    {prep₁ : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {ref₁ : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prep₁ R)}
    (L₁ : FrameLibraryData source.context.data Src prep₁ ref₁
      (Sum.elim W (fun j => residualMonomialAtom source j (Mon j))))
    (hprep₁ : ∀ R, (prepare R).Refines (prep₁ R))
    (Pp : ∀ j : Fin T.equationCount,
      FramePolynomialPacket (frameMonomialTuple source δ Mon) (frameMonomialPoly T.equationCount j))
    {prep₂ : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {ref₂ : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prep₂ R)}
    (L₂ : FrameLibraryData source.context.data Src prep₂ ref₂
      (Sum.elim (Sum.elim W (fun j => residualMonomialAtom source j (Mon j))) (fun j => (Pp j).atom)))
    (hprep₂ : ∀ R, (prep₁ R).Refines (prep₂ R))
    (Q : FramePolynomialPacket (polynomialFamilyTuple Pp) (squaresPolynomial T.equationCount))
    {prep₃ : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point →
      PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point}
    {ref₃ : ∀ R : PacketRequest source.scaleCount source.ordinaryCount source.freeCount source.point,
      R.Refines (prep₃ R)}
    (L₃ : FrameLibraryData source.context.data Src prep₃ ref₃
      (Sum.elim (Sum.elim (Sum.elim W (fun j => residualMonomialAtom source j (Mon j)))
        (fun j => (Pp j).atom)) (fun _ : Fin 1 => Q.atom)))
    (hprep₃ : ∀ R, (prep₂ R).Refines (prep₃ R)) :
    Nonempty (ScalarNormalizationSourceData source
      (.library hstates Src prepare refines W L index index_core)) :=
  ⟨normalizationSourceFromPackets source hstates Src L index index_core δ hδ Mon hMonUnit
    L₁ hprep₁ Pp L₂ hprep₂ Q L₃ hprep₃⟩

end Hilbert16.RawPackets.ResidualNormalization
