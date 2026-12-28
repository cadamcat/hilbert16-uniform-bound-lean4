import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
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
/-! # The retained positive background increments of the displayed monomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial.TaylorSeries
open Classical Hilbert16.Blueprint

variable {m d : ℕ}

/-- Selecting positive band exponents commutes with the finite truncation. -/
theorem truncate_positiveFilter (M : ℝ) (X : TaylorSeries m d) :
    truncate M (X.filter (fun a => decide (0 < a.1))) = (truncate M X).filter (fun a => decide (0 < a.1)) := by
  unfold truncate
  rw [List.filter_filter,List.filter_filter]
  congr 1
  funext a
  simp [Bool.and_comm]

theorem PermBelow.positiveFilter {M : ℝ} {X Y : TaylorSeries m d} (h : PermBelow M X Y) :
    PermBelow M (X.filter (fun a => decide (0 < a.1))) (Y.filter (fun a => decide (0 < a.1))) := by
  unfold PermBelow at *
  rw [truncate_positiveFilter,truncate_positiveFilter]
  exact h.filter _

theorem prune_positiveFilter (live : Fin m → Space d → Prop) (X : TaylorSeries m d) :
    prune live (X.filter (fun a => decide (0 < a.1))) = (prune live X).filter (fun a => decide (0 < a.1)) := by
  unfold prune
  rw [List.filter_filter,List.filter_filter]
  congr 1
  funext a
  simp [Bool.and_comm]

end Hilbert16.ExponentialMonomial.TaylorSeries

namespace Hilbert16.ExponentialMonomial.BandExpansion
open Classical Hilbert16.Blueprint

variable {m d : ℕ}

/-- A background increment is the positive part of the zero-prefix
factor expansion, including its actual finite background children. -/
theorem backgroundIncrement_factorSeries (K : BandChildren m d) (l : Fin m) :
    backgroundIncrement K l = (factorSeries K l 0).filter (fun a => decide (0 < a.1)) := by
  unfold backgroundIncrement factorSeries
  rw [List.filter_map]
  rfl

end Hilbert16.ExponentialMonomial.BandExpansion

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}

/-- Inserting unused exponent positions preserves the all-zero prefix. -/
theorem retainedPrefix_zero {d e : ℕ} (he : e ≤ D.m) :
    p.retainedPrefix he (0 : Space d) = 0 := by
  funext j
  change extendScaleCoefficient p.node (prefixExtend (m := E.m) (0 : Space d)) ⟨j.val,lt_of_lt_of_le j.isLt he⟩ = 0
  have zero : prefixExtend (m := E.m) (0 : Space d) = 0 := by
    funext l
    unfold prefixExtend
    split_ifs <;> rfl
  rw [zero]
  let q : Fin D.m := ⟨j.val,lt_of_lt_of_le j.isLt he⟩
  change extendScaleCoefficient p.node 0 q = 0
  by_cases kept : q ∈ range p.node
  · obtain ⟨l,hl⟩ := kept
    rw [← hl,extendScaleCoefficient_old]
    rfl
  · exact extendScaleCoefficient_new _ _ _ kept

theorem retainedTaylor_positiveFilter {d e : ℕ} (he : e ≤ D.m) (X : TaylorSeries E.m d) :
    p.retainedTaylor he (X.filter (fun a => decide (0 < a.1))) =
      (p.retainedTaylor he X).filter (fun a => decide (0 < a.1)) := by
  unfold retainedTaylor
  rw [List.filter_map]
  rfl

/-- Positive background increments of retained dependent rows compare
below the common requested cutoff, with semantic zero factors removed. -/
theorem backgroundIncrement_retained (i l : Fin E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (K K' M : ℝ) (old : M ≤ K) (new : M ≤ K') :
    TaylorSeries.PermBelow M
      (p.retainedTaylor (p.node i).isLt (TaylorSeries.prune (BackgroundPrefixLive C sign (i.val+1) i.isLt)
        (BandExpansion.backgroundIncrement (coreChildren C sign i.val i.isLt K) l)))
      (TaylorSeries.prune (BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt)
        (BandExpansion.backgroundIncrement (coreChildren C' sign (p.node i).val (p.node i).isLt K') (p.node l))) := by
  have same := p.factorSeries_retained i l (0 : Space i.val) sign retained K K' M old new
  rw [p.retainedPrefix_zero] at same
  have result := same.positiveFilter
  simpa only [BandExpansion.backgroundIncrement_factorSeries,TaylorSeries.prune_positiveFilter,p.retainedTaylor_positiveFilter] using result

/-- A new unused band has no live positive background increment at
any retained dependent row. This is a semantic property of the full
signed arrays and does not assume equality of syntactic child sets. -/
theorem backgroundIncrement_inserted_nil (j : Fin D.m) (fresh : j ∉ range p.node) (l : Fin E.m) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries) (K : ℝ) :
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
    have zero := p.backgroundPrefixLive_inserted_zero l sign retained j.isLt _ (Fin.last j.val) fresh live
    change (Fin.snoc (0 : Space j.val) v : Space (j.val+1)) (Fin.last j.val) = 0 at zero
    rw [Fin.snoc_last] at zero
    exact pos.ne' zero
  simp [dead]

#print axioms backgroundIncrement_retained
#print axioms backgroundIncrement_inserted_nil

end Hilbert16.CleanRoom.Retention
