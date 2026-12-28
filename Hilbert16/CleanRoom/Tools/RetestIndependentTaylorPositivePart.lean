import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestIndependentMonomialPrefixes
import Hilbert16.CleanRoom.Tools.RetestIndependentSlices
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorBackgroundFold
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorRateCompare
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorBackgroundFold
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorDependentFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPositivePart
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.CleanRoom.Tools.RetestTaylorRateCompare
import Hilbert16.CleanRoom.Tools.RetestTaylorRowsPerm
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient displayed monomial coefficient comparison -/

set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences
open TaylorSeries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}
  (i : Fin E.m) (sign : Bool)
  (τ : TaylorTerm E.m i.val)
  (K K' Q Q' M : ℝ)

local notation "live" => BackgroundPrefixLive C sign (i.val+1) i.isLt
local notation "live'" => BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt
local notation "ret" => p.retainedTerm (p.node i).isLt.le τ
local notation "child" => coreChildren C sign i.val i.isLt K
local notation "child'" => coreChildren C' sign (p.node i).val (p.node i).isLt K'

/-- The selected positive background power product uses the original
node list, with inserted rows having exponent power zero. -/
theorem independentBackgroundFold_retained
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base))
    (dep : TaylorTerm.DependentFactors E.F τ)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (oldK : M ≤ K) (newK : M ≤ K') (oldQ : M ≤ Q) (newQ : M ≤ Q') :
    PermBelow M
      (p.retainedTaylor (p.node i).isLt (prune live
        (foldFactors Q (List.finRange E.m) (BandExpansion.backgroundFactor child Q τ))))
      (prune live' (foldFactors Q' (List.finRange D.m) (BandExpansion.backgroundFactor child' Q' ret))) := by
  let f := fun l => p.retainedTaylor (p.node i).isLt (prune live (BandExpansion.backgroundFactor child Q τ l))
  let g := fun l => prune live' (BandExpansion.backgroundFactor child' Q' ret l)
  rw [foldFactors_prune,foldFactors_prune,p.retainedTaylor_foldFactors]
  change PermBelow M (foldFactors Q (List.finRange E.m) f) (foldFactors Q' (List.finRange D.m) g)
  have fBound (l : Fin E.m) : LowerBound 0 (f l) := p.retainedTaylor_lower _
    (prune_lower _ (BandExpansion.backgroundFactor_lowerBound child Q τ l))
  have gBound (l : Fin D.m) : LowerBound 0 (g l) :=
    prune_lower _ (BandExpansion.backgroundFactor_lowerBound child' Q' ret l)
  have compare := foldFactors_compare M Q Q' oldQ newQ (List.finRange E.m) f (g ∘ p.node)
    (fun l _ => fBound l) (fun l _ => gBound (p.node l))
    (fun l _ => p.independentBackgroundFactor_retained (π := π) (base := base) (injective := injective) i l sign τ dep retained K K' Q Q' M oldK newK oldQ newQ)
  have read : foldFactors Q' (List.finRange E.m) (g ∘ p.node) = foldFactors Q' ((List.finRange E.m).map p.node) g := by
    unfold foldFactors
    rw [List.foldr_map]
    rfl
  rw [read,← p.finRange_filter_retained] at compare
  have remove := foldFactors_filter_one M Q' newQ (List.finRange D.m) (fun l => decide (l ∈ range p.node)) g
    (fun l _ => gBound l) (by
      intro l _ fresh
      have hn : l ∉ range p.node := by simpa using fresh
      have z : (ret).background l = 0 := p.retainedPowers_new τ.background hn
      simp [g,BandExpansion.backgroundFactor,z,prune_one])
  exact compare.trans remove.symm

/-- The rate argument of the displayed band expansion. -/
def independentOldRateArgument : TaylorSeries E.m (i.val+1) :=
  (List.finRange E.m).flatMap (fun l => if i.val < l.val then
    smul (-(τ.rate l : ℂ)) (BandExpansion.rateDifference E.F child Q l) else [])

def independentNewRateArgument : TaylorSeries D.m ((p.node i).val+1) :=
  (List.finRange D.m).flatMap (fun l => if (p.node i).val < l.val then
    smul (-((ret).rate l : ℂ)) (BandExpansion.rateDifference D.F child' Q' l) else [])

/-- The actual weighted triangular rate sum compares below the common
cutoff; each inserted scale has zero rate in a retained term. -/
theorem independentRateArgument_retained
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base))
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (oldK : M ≤ K) (newK : M ≤ K') (oldQ : M ≤ Q) (newQ : M ≤ Q') :
    PermBelow M (p.retainedTaylor (p.node i).isLt (prune live (independentOldRateArgument (C := C) i sign τ K Q)))
      (prune live' (p.independentNewRateArgument (C' := C') i sign τ K' Q')) := by
  unfold independentOldRateArgument independentNewRateArgument
  rw [prune_flatMap,prune_flatMap,p.retainedTaylor_flatMap]
  apply PermBelow.flatMap_retained p.node.toEmbedding _ _ (List.nodup_finRange _) (List.nodup_finRange _)
    List.mem_finRange List.mem_finRange
  · intro l
    change PermBelow M (p.retainedTaylor (p.node i).isLt (prune live (if i.val < l.val then
      smul (-(τ.rate l : ℂ)) (BandExpansion.rateDifference E.F child Q l) else [])))
      (prune live' (if (p.node i).val < (p.node l).val then smul (-((ret).rate (p.node l) : ℂ))
        (BandExpansion.rateDifference D.F child' Q' (p.node l)) else []))
    have read : (ret).rate (p.node l) = τ.rate l := extendScaleCoefficient_old _ _ _
    by_cases h : i.val < l.val
    · have h' : (p.node i).val < (p.node l).val := p.node.lt_iff_lt.mpr h
      rw [if_pos h,if_pos h',read]
      by_cases z : -(τ.rate l : ℂ) = 0
      · rw [z,prune_smul_zero,prune_smul_zero]
        exact List.Perm.refl _
      · rw [prune_smul _ _ _ z,prune_smul _ _ _ z,p.retainedTaylor_smul]
        exact (p.independentRateDifference_retained (π := π) (base := base) (injective := injective) i sign retained K K' Q Q' M oldK newK oldQ newQ l).smul _
    · have h' : ¬ (p.node i).val < (p.node l).val := fun ht => h (p.node.lt_iff_lt.mp ht)
      rw [if_neg h,if_neg h']
      exact List.Perm.refl _
  · intro l fresh
    have zero : (ret).rate l = 0 := extendScaleCoefficient_new _ _ _ fresh
    by_cases h : (p.node i).val < l.val
    · rw [if_pos h,zero,Complex.ofReal_zero,neg_zero,prune_smul_zero]
      rfl
    · rw [if_neg h]
      rfl

/-- The entire positive finite Taylor factor is retained, independently
of how much extra truncation is needed for the negative raw factors. -/
theorem independentPositivePart_retained
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base))
    (dep : TaylorTerm.DependentFactors E.F τ)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (oldK : M ≤ K) (newK : M ≤ K') (oldQ : M ≤ Q) (newQ : M ≤ Q') :
    PermBelow M
      (p.retainedTaylor (p.node i).isLt (prune live (mulTrunc Q
        (foldFactors Q (List.finRange E.m) (BandExpansion.backgroundFactor child Q τ))
        (expTrunc Q (independentOldRateArgument (C := C) i sign τ K Q)))))
      (prune live' (mulTrunc Q'
        (foldFactors Q' (List.finRange D.m) (BandExpansion.backgroundFactor child' Q' ret))
        (expTrunc Q' (p.independentNewRateArgument (C' := C') i sign τ K' Q')))) := by
  have rows : Positive (independentOldRateArgument (C := C) i sign τ K Q) := by
    apply positive_flatMap
    intro l _
    split_ifs
    · exact positive_smul _ (BandExpansion.rateDifference_positive E.F child Q l)
    · exact positive_nil
  have rows' : Positive (p.independentNewRateArgument (C' := C') i sign τ K' Q') := by
    apply positive_flatMap
    intro l _
    split_ifs
    · exact positive_smul _ (BandExpansion.rateDifference_positive D.F child' Q' l)
    · exact positive_nil
  rw [prune_mulTrunc,prune_mulTrunc,prune_expTrunc live Q _ rows,prune_expTrunc live' Q' _ rows',
    p.retainedTaylor_mulTrunc,p.retainedTaylor_expTrunc]
  apply PermBelow.mulTrunc oldQ newQ
  · exact p.retainedTaylor_lower _ (prune_lower _ (foldFactors_lower Q _ _ (fun l _ => BandExpansion.backgroundFactor_lowerBound child Q τ l)))
  · exact prune_lower _ (foldFactors_lower Q' _ _ (fun l _ => BandExpansion.backgroundFactor_lowerBound child' Q' ret l))
  · exact lowerBound_expTrunc (fun a ha => (p.retainedTaylor_positive _ (prune_positive live rows) a ha).le)
  · exact lowerBound_expTrunc (fun a ha => (prune_positive live' rows' a ha).le)
  · exact p.independentBackgroundFold_retained (π := π) (base := base) (injective := injective) i sign τ K K' Q Q' M dep retained oldK newK oldQ newQ
  · exact (p.independentRateArgument_retained (π := π) (base := base) (injective := injective) i sign τ K K' Q Q' M retained oldK newK oldQ newQ).expTrunc oldQ newQ
      (p.retainedTaylor_positive _ (prune_positive live rows)) (prune_positive live' rows')


#print axioms independentBackgroundFold_retained
#print axioms independentRateArgument_retained
#print axioms independentPositivePart_retained

end Hilbert16.CleanRoom.Retention
