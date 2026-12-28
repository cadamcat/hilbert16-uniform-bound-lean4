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
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorExpandTerm
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialPrefixes
import Hilbert16.CleanRoom.Tools.RetestTaylorFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorInsertedFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Independent ambient displayed monomial coefficient comparison -/

set_option autoImplicit false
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
  {d : ℕ} (hd : d ≤ E.m) (j : Fin D.m) (fresh : j ∉ range p.node)
  (aligned : ∀ q : Fin E.m, q.val < d ↔ (p.node q).val < j.val) (sign : Bool)

include fresh aligned

/-- The selected live child at a new band has extracted exponent zero;
if that exponent is within the actual cutoff, it occurs exactly once. -/
theorem independentFactorSeries_inserted
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (l : Fin E.m) (α : Space d) (K : ℝ)
    (retained : ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
      p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (live : BackgroundPrefixLive C sign d hd l α) :
    prune (BackgroundPrefixLive C' sign (j.val+1) j.isLt)
      (BandExpansion.factorSeries (coreChildren C' sign j.val j.isLt K) (p.node l) (p.retainedPrefix j.isLt.le α)) =
      if 0 < K then [(0,TaylorTerm.factor (p.node l) (p.retainedPrefix j.isLt α))] else [] := by
  let X := prune (BackgroundPrefixLive C' sign (j.val+1) j.isLt)
    (BandExpansion.factorSeries (coreChildren C' sign j.val j.isLt K) (p.node l) (p.retainedPrefix j.isLt.le α))
  have cutoff : truncate K X = X := by
    unfold truncate
    apply List.filter_eq_self.mpr
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_of_mem_filter ha)
    have kid := Finset.mem_toList.mp hv
    change v ∈ ((C'.backgroundAtlas (p.node l)).tree.children_left_finite sign j (p.retainedPrefix j.isLt.le α) K).toFinset.filter
        (fun a => decide (a < K)) at kid
    exact (Finset.mem_filter.mp kid).2
  have aligned' (q : Fin E.m) : q.val < d ↔ (p.node q).val < j.val+1 := by
    have ne : (p.node q).val ≠ j.val := fun h => fresh ⟨q,Fin.ext h⟩
    rw [aligned q]
    omega
  have zeroLive : BackgroundPrefixLive C' sign (j.val+1) j.isLt (p.node l)
      (Fin.snoc (p.retainedPrefix j.isLt.le α) 0) := by
    rw [← p.retainedPrefix_inserted j fresh α]
    exact (p.independentBackgroundPrefixLive_prefix (π := π) (base := base) (injective := injective) l sign retained hd j.isLt aligned' α).mpr live
  let A := liveChildren C' sign j.isLt (p.node l) (p.retainedPrefix j.isLt.le α) K K
  have mem (a : ℝ) : a ∈ A ↔ a = 0 ∧ 0 < K := by
    rw [liveChildren_mem C' sign j.isLt _ _ le_rfl]
    constructor
    · rintro ⟨lt,h⟩
      have zero := p.independentBackgroundPrefixLive_inserted_zero (π := π) (base := base) l sign retained j.isLt _ (Fin.last j.val) fresh h
      have az : a = 0 := (Fin.snoc_last _ _).symm.trans zero
      exact ⟨az,az ▸ lt⟩
    · rintro ⟨rfl,lt⟩
      exact ⟨lt,zeroLive⟩
  have listEq : A = if 0 < K then [0] else [] := by
    by_cases h : 0 < K
    · rw [if_pos h]
      have perm := (List.perm_ext_iff_of_nodup (liveChildren_nodup C' sign j.isLt (p.node l) (p.retainedPrefix j.isLt.le α) K K)
        (List.nodup_singleton 0)).mpr (fun a => by rw [mem,List.mem_singleton]; simp [h])
      exact List.perm_singleton.mp perm
    · rw [if_neg h]
      exact List.eq_nil_iff_forall_not_mem.mpr fun a ha => h ((mem a).mp ha).2
  change X = _
  rw [← cutoff,truncate_prune_factorSeries]
  change A.map (fun a => (a,TaylorTerm.factor (p.node l) (Fin.snoc (p.retainedPrefix j.isLt.le α) a))) = _
  rw [listEq]
  split_ifs
  · rw [List.map_singleton,p.retainedPrefix_inserted j fresh α]
  · rfl


#print axioms independentFactorSeries_inserted

end Hilbert16.CleanRoom.Retention
