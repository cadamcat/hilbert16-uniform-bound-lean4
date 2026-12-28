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
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The finite live background children at an aligned owning band -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial
open Set Classical Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore Tag F n b) (sign : Bool) {d : ℕ} (hd : d < m)

/-- The selected finite list of semantically nonzero children, below a
requested cutoff and the actual child extraction's own cutoff. -/
def liveChildren (l : Fin m) (α : Space d) (K M : ℝ) : List ℝ :=
  ((coreChildren C sign d hd K).kids l α).toList.filter
    fun a => decide (a < M ∧ BackgroundPrefixLive C sign (d+1) hd l (Fin.snoc α a))

theorem liveChildren_mem (l : Fin m) (α : Space d) {K M : ℝ} (le : M ≤ K) (a : ℝ) :
    a ∈ liveChildren C sign hd l α K M ↔
      a < M ∧ BackgroundPrefixLive C sign (d+1) hd l (Fin.snoc α a) := by
  unfold liveChildren
  rw [List.mem_filter]
  simp only [decide_eq_true_eq]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_,h⟩
    rw [Finset.mem_toList]
    change a ∈ ((C.backgroundAtlas l).tree.children_left_finite sign ⟨d,hd⟩ α K).toFinset.filter (fun a => decide (a < K))
    rw [Finset.mem_filter,Set.Finite.mem_toFinset,decide_eq_true_eq]
    have child := h.2.mem_children C sign
    rw [Fin.snoc_last,Fin.init_snoc] at child
    exact ⟨⟨child,h.1.le.trans le⟩,lt_of_lt_of_le h.1 le⟩

theorem liveChildren_nodup (l : Fin m) (α : Space d) (K M : ℝ) :
    (liveChildren C sign hd l α K M).Nodup :=
  (Finset.nodup_toList _).filter _

/-- Pruning a factor removes just the semantically zero child prefixes,
and truncating its actual list then selects the requested finite part. -/
theorem truncate_prune_factorSeries (l : Fin m) (α : Space d) (K M : ℝ) :
    TaylorSeries.truncate M (TaylorSeries.prune (BackgroundPrefixLive C sign (d+1) hd)
      (BandExpansion.factorSeries (coreChildren C sign d hd K) l α)) =
    (liveChildren C sign hd l α K M).map (fun a => (a,TaylorTerm.factor l (Fin.snoc α a))) := by
  unfold TaylorSeries.truncate TaylorSeries.prune BandExpansion.factorSeries liveChildren
  rw [List.filter_map,List.filter_map,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  have live : ¬ TaylorTerm.Dead (BackgroundPrefixLive C sign (d+1) hd) (TaylorTerm.factor l (Fin.snoc α a)) ↔
      BackgroundPrefixLive C sign (d+1) hd l (Fin.snoc α a) := by
    constructor
    · intro h
      by_contra no
      exact h (Or.inr ⟨(l,Fin.snoc α a),List.mem_singleton_self _,no⟩)
    · intro h dead
      rcases dead with hz | ⟨f,hf,hn⟩
      · exact one_ne_zero hz
      · have eq : f = (l,Fin.snoc α a) := List.mem_singleton.mp hf
        rw [eq] at hn
        exact hn h
  change (decide (a < M) && decide (¬ TaylorTerm.Dead (BackgroundPrefixLive C sign (d+1) hd)
    (TaylorTerm.factor l (Fin.snoc α a)))) = _
  by_cases hx : a < M <;> by_cases hy : BackgroundPrefixLive C sign (d+1) hd l (Fin.snoc α a) <;> simp [hx,hy,live]

end Hilbert16.ExponentialMonomial

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial Hilbert16.FlagSequences

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}

/-- Each actual factor list has the same live extracted children below
any common requested cutoff, regardless of the ordering or any extra
zero terminal subtrees in the syntactic child sets. -/
theorem factorSeries_retained (i l : Fin E.m) (α : Space i.val) (sign : Bool)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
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
    exact and_congr_right (fun _ => (p.backgroundPrefixLive_prefix l sign retained i.isLt (p.node i).isLt aligned (Fin.snoc α a)).symm)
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

#print axioms factorSeries_retained

end Hilbert16.CleanRoom.Retention
