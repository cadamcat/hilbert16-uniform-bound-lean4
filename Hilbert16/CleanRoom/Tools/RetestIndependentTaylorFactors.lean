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
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialPrefixes
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient displayed monomial coefficient comparison -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {r : ℕ} {u : Space r} {TU TW : Type}
  (π : Space (D.n+r) →L[ℝ] Space (E.n+r)) (base : π (Fin.append D.b u) = Fin.append E.b u)
  {C : PacketCore TU E.F (E.n+r) (Fin.append E.b u)}
  {C' : PacketCore TW D.F (D.n+r) (Fin.append D.b u)}

/-- Each actual factor list has the same live extracted children below
any common requested cutoff, regardless of the ordering or any extra
zero terminal subtrees in the syntactic child sets. -/
theorem independentFactorSeries_retained
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (i l : Fin E.m) (α : Space i.val) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (K K' M : ℝ) (old : M ≤ K) (new : M ≤ K') :
    TaylorSeries.PermBelow M
      (p.retainedTaylor (p.node i).isLt (TaylorSeries.prune (BackgroundPrefixLive C sign (i.val+1) i.isLt)
        (BandExpansion.factorSeries (coreChildren C sign i.val i.isLt K) l α)))
      (TaylorSeries.prune (BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt)
        (BandExpansion.factorSeries (coreChildren C' sign (p.node i).val (p.node i).isLt K')
          (p.node l) (p.retainedPrefix (p.node i).isLt.le α))) := by
  unfold TaylorSeries.PermBelow
  rw [← p.retainedTaylor_truncate,truncate_prune_factorSeries,truncate_prune_factorSeries]
  let U := liveChildren C sign i.isLt l α K M
  let V := liveChildren C' sign (p.node i).isLt (p.node l) (p.retainedPrefix (p.node i).isLt.le α) K' M
  have same : U.Perm V := by
    apply (List.perm_ext_iff_of_nodup (liveChildren_nodup C sign i.isLt l α K M)
      (liveChildren_nodup C' sign (p.node i).isLt (p.node l) (p.retainedPrefix (p.node i).isLt.le α) K' M)).mpr
    intro a
    rw [liveChildren_mem C sign i.isLt l α old,liveChildren_mem C' sign (p.node i).isLt _ _ new]
    rw [← p.retainedPrefix_snoc i α a]
    have aligned (q : Fin E.m) : q.val < i.val+1 ↔ (p.node q).val < (p.node i).val+1 := by
      rw [Nat.lt_succ_iff,Nat.lt_succ_iff]
      exact p.node.le_iff_le.symm
    exact and_congr_right (fun _ => (p.independentBackgroundPrefixLive_prefix (π := π) (base := base) (injective := injective) l sign retained i.isLt (p.node i).isLt aligned (Fin.snoc α a)).symm)
  unfold retainedTaylor
  rw [List.map_map]
  have mapped := same.map (fun a => (a,TaylorTerm.factor (p.node l) (Fin.snoc (p.retainedPrefix (p.node i).isLt.le α) a)))
  convert mapped using 1
  congr 1
  funext a
  simp [Function.comp_def,retainedTerm,TaylorTerm.factor,p.retainedPrefix_snoc]
  constructor
  · funext j
    by_cases kept : j ∈ range p.node
    · obtain ⟨q,rfl⟩ := kept
      simp [retainedPowers_old]
    · simp [retainedPowers_new _ _ kept]
  · funext j
    by_cases kept : j ∈ range p.node
    · obtain ⟨q,rfl⟩ := kept
      exact extendScaleCoefficient_old _ _ _
    · exact extendScaleCoefficient_new _ _ _ kept


#print axioms independentFactorSeries_retained

end Hilbert16.CleanRoom.Retention
