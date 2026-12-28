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
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorFactors
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialPrefixes
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorIncrement
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorTerms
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

/-- Positive background increments of retained dependent rows compare
below the common requested cutoff, with semantic zero factors removed. -/
theorem independentBackgroundIncrement_retained
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (i l : Fin E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (K K' M : ℝ) (old : M ≤ K) (new : M ≤ K') :
    TaylorSeries.PermBelow M
      (p.retainedTaylor (p.node i).isLt (TaylorSeries.prune (BackgroundPrefixLive C sign (i.val+1) i.isLt)
        (BandExpansion.backgroundIncrement (coreChildren C sign i.val i.isLt K) l)))
      (TaylorSeries.prune (BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt)
        (BandExpansion.backgroundIncrement (coreChildren C' sign (p.node i).val (p.node i).isLt K') (p.node l))) := by
  have same := p.independentFactorSeries_retained (π := π) (base := base) (injective := injective) i l (0 : Space i.val) sign retained K K' M old new
  rw [p.retainedPrefix_zero] at same
  have result := same.positiveFilter
  simpa only [BandExpansion.backgroundIncrement_factorSeries,TaylorSeries.prune_positiveFilter,p.retainedTaylor_positiveFilter] using result

/-- A new unused band has no live positive background increment at
any retained dependent row. This is a semantic property of the full
signed arrays and does not assume equality of syntactic child sets. -/
theorem independentBackgroundIncrement_inserted_nil (j : Fin D.m) (fresh : j ∉ range p.node) (l : Fin E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) (K : ℝ) :
    TaylorSeries.prune (BackgroundPrefixLive C' sign (j.val+1) j.isLt)
      (BandExpansion.backgroundIncrement (coreChildren C' sign j.val j.isLt K) (p.node l)) = [] := by
  unfold TaylorSeries.prune
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  have pos : 0 < v := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hv).2
  have dead : TaylorTerm.Dead (BackgroundPrefixLive C' sign (j.val+1) j.isLt)
      (TaylorTerm.factor (p.node l) (Fin.snoc (0 : Space j.val) v)) := by
    right
    refine ⟨(p.node l,Fin.snoc 0 v),List.mem_singleton_self _,?_⟩
    intro live
    have zero := p.independentBackgroundPrefixLive_inserted_zero (π := π) (base := base) l sign retained j.isLt _ (Fin.last j.val) fresh live
    change (Fin.snoc (0 : Space j.val) v : Space (j.val+1)) (Fin.last j.val) = 0 at zero
    rw [Fin.snoc_last] at zero
    exact pos.ne' zero
  simp [dead]


#print axioms independentBackgroundIncrement_retained
#print axioms independentBackgroundIncrement_inserted_nil

end Hilbert16.CleanRoom.Retention
