import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketAtlases.ImplicitGraphPacketAtlases
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
/-!
# Original scalar sources in an implicit tail library

An original scalar retains its whole raw tree, including negative
prefix exponents. Its basis entry records the actual old tail and the
original primitive and cutoff dictionaries before graph substitution.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {S : RealSquarePacketSystem P} {R : PacketRealImplicitRoom S}
  {B : RealOrdinaryBranch R.problem}

/-- Exact original scalar input on the common old chart. The old real
graph room, actual raw basis entry and primitive map are explicit source data.
The supplied data use the cutoffs of each selected test.
Source: 04-calculus.tex:90–127,141–158,1068–1105. -/
structure OldScalarGraphPresentation (S : RealSquarePacketSystem P)
    (R : PacketRealImplicitRoom S) (B : RealOrdinaryBranch R.problem)
    (basis : OldImplicitTailBasis S)
    (Q : PacketCore Tag F (n + q) (Fin.append b root)) where
  data : PacketData Q
  planned : PlannedPacketEstimates data
  complex : PacketComplexPathSupply Q data
  index : basis.Index
  start : basis.start index = 0
  tree : (basis.atlas index).tree = Q.tree
  raw : (basis.atlas index).raw = Q.raw
  backgroundAtlas : Q.backgroundAtlas = S.context.backgroundAtlas
  background : Q.background = S.context.background
  logarithm : Q.logarithm = S.context.logarithm
  lift : Q.realLift = S.context.realLift
  primitive : basis.PrimitiveLift index → Q.PrimitiveLift
  primitive_lift : ∀ lift, primitive (basis.primitiveLift index lift) = Q.primitiveLift lift
  real_room : ∀ y ∈ R.problem.sourceDomain,
    realOrdinaryGraphInput y (B.value y) ∈ Q.realDomain

namespace OldScalarGraphPresentation

variable {basis : OldImplicitTailBasis S} {Q : PacketCore Tag F (n + q) (Fin.append b root)}
  (I : OldScalarGraphPresentation S R B basis Q)
  {tails : AmbientCoefficientTails S} (L : OldImplicitTailLibrary S tails basis)

end OldScalarGraphPresentation

/-- The real independent graph map is analytic wherever its original
real branch is analytic, with every retained free input unchanged. -/
theorem analyticAt_realOrdinaryGraphInput {f : Space (n + k) → Space q}
    {y : Space (n + k)} (hf : AnalyticAt ℝ f y) :
    AnalyticAt ℝ (fun z => realOrdinaryGraphInput z (f z)) y := by
  apply analyticAt_pi_iff.mpr
  intro j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [realOrdinaryGraphInput, Fin.append_left, packetOrdinaryInput]
      exact (ContinuousLinearMap.proj (Fin.castAdd k i) : Space (n + k) →L[ℝ] ℝ).analyticAt y
    · simp only [realOrdinaryGraphInput, Fin.append_left, Fin.append_right]
      exact ((ContinuousLinearMap.proj i : Space q →L[ℝ] ℝ).analyticAt (f y)).comp hf
  · simp only [realOrdinaryGraphInput, Fin.append_right, packetFreeInput]
    exact (ContinuousLinearMap.proj (Fin.natAdd n l) : Space (n + k) →L[ℝ] ℝ).analyticAt y

end Hilbert16.Blueprint
