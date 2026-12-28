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
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorIncrement
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorRateCompare
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorBackgroundFold
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorDependentFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient displayed monomial coefficient comparison -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial
open TaylorSeries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}

/-- The positive contribution of one retained background exponential
power compares on the two actual finite band cutoffs. -/
theorem independentBackgroundFactor_retained
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (i l : Fin E.m) (sign : Bool) (τ : TaylorTerm E.m i.val)
    (dep : TaylorTerm.DependentFactors E.F τ)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (K K' Q Q' M : ℝ) (oldK : M ≤ K) (newK : M ≤ K') (oldQ : M ≤ Q) (newQ : M ≤ Q') :
    PermBelow M
      (p.retainedTaylor (p.node i).isLt (prune (BackgroundPrefixLive C sign (i.val+1) i.isLt)
        (BandExpansion.backgroundFactor (coreChildren C sign i.val i.isLt K) Q τ l)))
      (prune (BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt)
        (BandExpansion.backgroundFactor (coreChildren C' sign (p.node i).val (p.node i).isLt K') Q'
          (p.retainedTerm (p.node i).isLt.le τ) (p.node l))) := by
  let live := BackgroundPrefixLive C sign (i.val+1) i.isLt
  let live' := BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt
  unfold BandExpansion.backgroundFactor
  have pow : (p.retainedTerm (p.node i).isLt.le τ).background (p.node l) = τ.background l := p.retainedPowers_old _ _
  rw [pow]
  by_cases z : τ.background l = 0
  · rw [if_pos z,if_pos z,prune_one,prune_one,p.retainedTaylor_one]
    exact List.Perm.refl _
  · rw [if_neg z,if_neg z]
    have nz : (τ.background l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr z
    let X := BandExpansion.backgroundIncrement (coreChildren C sign i.val i.isLt K) l
    let Y := BandExpansion.backgroundIncrement (coreChildren C' sign (p.node i).val (p.node i).isLt K') (p.node l)
    have same := (p.independentBackgroundIncrement_retained (π := π) (base := base) (injective := injective) i l sign (retained l (dep.2 l z)) K K' M oldK newK).smul (τ.background l : ℂ)
    have posX : Positive (smul (τ.background l : ℂ) X) := positive_smul _ (BandExpansion.backgroundIncrement_positive (coreChildren C sign i.val i.isLt K) l)
    have posY : Positive (smul (τ.background l : ℂ) Y) := positive_smul _ (BandExpansion.backgroundIncrement_positive (coreChildren C' sign (p.node i).val (p.node i).isLt K') (p.node l))
    rw [prune_expTrunc live Q _ posX,prune_expTrunc live' Q' _ posY,prune_smul _ _ _ nz,prune_smul _ _ _ nz,
      p.retainedTaylor_expTrunc,p.retainedTaylor_smul]
    exact same.expTrunc oldQ newQ
      (positive_smul _ (p.retainedTaylor_positive _ (prune_positive live (BandExpansion.backgroundIncrement_positive _ l))))
      (positive_smul _ (prune_positive live' (BandExpansion.backgroundIncrement_positive _ (p.node l))))


#print axioms independentBackgroundFactor_retained

end Hilbert16.CleanRoom.Retention
