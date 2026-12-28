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
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorChildren
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # Common lower bounds for the actual retained background factor products -/

set_option autoImplicit false
set_option quotPrecheck false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial
open TaylorSeries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  (C : PacketCore E.Tag E.F E.n E.b) (C' : PacketCore D.Tag D.F D.n D.b)
  (i : Fin E.m) (sign : Bool)

/-- A common lower bound for corresponding nonzero background factors.
Taking the larger bound is valid because each live prefix occurs in both
actual background trees. Each individual bound is at most zero. -/
def pairedFactorLower (f : Fin E.m × Space i.val) : ℝ :=
  max (atlasChildLower C sign i.val i.isLt f.1 f.2)
    (atlasChildLower C' sign (p.node i).val (p.node i).isLt (p.node f.1) (p.retainedPrefix (p.node i).isLt.le f.2))

private theorem atlasChildLower_nonpos {T : Type} {M N K : ℕ} {G : FlagSignature M K} {c : Space N}
    (X : PacketCore T G N c) (sign : Bool) (j : Fin M) (l : Fin M) (α : Space j.val) :
    atlasChildLower X sign j.val j.isLt l α ≤ 0 := by
  unfold atlasChildLower
  rw [Finset.fold_min_le]
  exact Or.inl le_rfl

theorem pairedFactorLower_nonpos (f : Fin E.m × Space i.val) : p.pairedFactorLower C C' i sign f ≤ 0 :=
  max_le (atlasChildLower_nonpos C sign i f.1 f.2)
    (atlasChildLower_nonpos C' sign (p.node i) (p.node f.1) (p.retainedPrefix (p.node i).isLt.le f.2))

local notation "live" => BackgroundPrefixLive C sign (i.val+1) i.isLt
local notation "live'" => BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt
local notation "prefix'" => p.retainedPrefix (p.node i).isLt.le

/-- The nonzero factor lists on the two sides admit the same lower
bound, regardless of earlier syntactic zero children. -/
theorem factor_lower_of_retained (f : Fin E.m × Space i.val) (K K' : ℝ)
    (retained : ((C'.backgroundAtlas (p.node f.1)).tree.array sign).toHahnSeries =
      p.reindexSeries ((C.backgroundAtlas f.1).tree.array sign).toHahnSeries) :
    LowerBound (p.pairedFactorLower C C' i sign f) (prune live
      (BandExpansion.factorSeries (coreChildren C sign i.val i.isLt K) f.1 f.2)) ∧
    LowerBound (p.pairedFactorLower C C' i sign f) (prune live'
      (BandExpansion.factorSeries (coreChildren C' sign (p.node i).val (p.node i).isLt K') (p.node f.1) (prefix' f.2))) := by
  have aligned (q : Fin E.m) : q.val < i.val+1 ↔ (p.node q).val < (p.node i).val+1 := by
    rw [Nat.lt_succ_iff,Nat.lt_succ_iff]
    exact p.node.le_iff_le.symm
  have liveEq (a : ℝ) : live' (p.node f.1) (Fin.snoc (prefix' f.2) a) ↔ live f.1 (Fin.snoc f.2 a) := by
    rw [← p.retainedPrefix_snoc i f.2 a]
    exact p.backgroundPrefixLive_prefix f.1 sign retained i.isLt (p.node i).isLt aligned _
  have both (a : ℝ) (h : live f.1 (Fin.snoc f.2 a)) : p.pairedFactorLower C C' i sign f ≤ a := by
    have old := h.mem_children C sign
    have new := ((liveEq a).mpr h).mem_children C' sign
    rw [Fin.snoc_last,Fin.init_snoc] at old new
    exact max_le (atlasChildLower_le C sign i.val i.isLt f.1 f.2 old)
      (atlasChildLower_le C' sign (p.node i).val (p.node i).isLt (p.node f.1) (prefix' f.2) new)
  constructor
  · intro a ha
    obtain ⟨mem,nonzero⟩ := List.mem_filter.mp ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    simp only [decide_eq_true_eq] at nonzero
    apply both x
    by_contra no
    exact nonzero (Or.inr ⟨(f.1,Fin.snoc f.2 x),List.mem_singleton_self _,no⟩)
  · intro a ha
    obtain ⟨mem,nonzero⟩ := List.mem_filter.mp ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    simp only [decide_eq_true_eq] at nonzero
    apply both x
    apply (liveEq x).mp
    by_contra no
    exact nonzero (Or.inr ⟨(p.node f.1,Fin.snoc (prefix' f.2) x),List.mem_singleton_self _,no⟩)

/-- The common lower bound for the product of a finite list of live
background factors. -/
def pairedProductLower (fs : List (Fin E.m × Space i.val)) : ℝ :=
  (fs.map (p.pairedFactorLower C C' i sign)).sum

theorem pairedProductLower_nonpos (fs : List (Fin E.m × Space i.val)) :
    p.pairedProductLower C C' i sign fs ≤ 0 := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    change p.pairedFactorLower C C' i sign f + p.pairedProductLower C C' i sign fs ≤ 0
    linarith [p.pairedFactorLower_nonpos C C' i sign f]

/-- The selected factor product of a Taylor term. -/
def oldFactorProduct (K : ℝ) (fs : List (Fin E.m × Space i.val)) : TaylorSeries E.m (i.val+1) :=
  fs.foldr (fun f acc => mul (BandExpansion.factorSeries (coreChildren C sign i.val i.isLt K) f.1 f.2) acc) one

def newFactorProduct (K' : ℝ) (fs : List (Fin E.m × Space i.val)) : TaylorSeries D.m ((p.node i).val+1) :=
  fs.foldr (fun f acc => mul (BandExpansion.factorSeries (coreChildren C' sign (p.node i).val (p.node i).isLt K')
    (p.node f.1) (prefix' f.2)) acc) one

/-- Compare the two actual factor products below a requested cutoff by
allowing for the common lower bounds of every other factor. -/
theorem factorProduct_retained (K K' : ℝ)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (fs : List (Fin E.m × Space i.val)) (dep : ∀ f ∈ fs, f.1 ∉ range E.F.freeNode) :
    LowerBound (p.pairedProductLower C C' i sign fs) (prune live (oldFactorProduct C i sign K fs)) ∧
    LowerBound (p.pairedProductLower C C' i sign fs) (prune live' (p.newFactorProduct C' i sign K' fs)) ∧
    ∀ M, M-p.pairedProductLower C C' i sign fs ≤ K → M-p.pairedProductLower C C' i sign fs ≤ K' →
      PermBelow M (p.retainedTaylor (p.node i).isLt (prune live (oldFactorProduct C i sign K fs)))
        (prune live' (p.newFactorProduct C' i sign K' fs)) := by
  induction fs with
  | nil =>
    change LowerBound 0 (prune live one) ∧ LowerBound 0 (prune live' one) ∧ _
    simp only [oldFactorProduct,newFactorProduct,pairedProductLower,List.foldr_nil,List.map_nil,List.sum_nil,
      prune_one,p.retainedTaylor_one]
    refine ⟨lowerBound_one,lowerBound_one,?_⟩
    intro M _ _
    exact List.Perm.refl _
  | cons f fs ih =>
    obtain ⟨lo,ln,compare⟩ := ih (fun g hg => dep g (List.mem_cons_of_mem _ hg))
    obtain ⟨lf,lf'⟩ := p.factor_lower_of_retained C C' i sign f K K' (retained f.1 (dep f (List.mem_cons_self ..)))
    let L := p.pairedFactorLower C C' i sign f
    let R := p.pairedProductLower C C' i sign fs
    let X := BandExpansion.factorSeries (coreChildren C sign i.val i.isLt K) f.1 f.2
    let X' := BandExpansion.factorSeries (coreChildren C' sign (p.node i).val (p.node i).isLt K') (p.node f.1) (prefix' f.2)
    let Y := oldFactorProduct C i sign K fs
    let Y' := p.newFactorProduct C' i sign K' fs
    change LowerBound (L+R) (prune live (mul X Y)) ∧ LowerBound (L+R) (prune live' (mul X' Y')) ∧ _
    rw [prune_mul,prune_mul]
    refine ⟨lowerBound_mul lf lo,lowerBound_mul lf' ln,?_⟩
    intro M hK hK'
    change M-(L+R) ≤ K at hK
    change M-(L+R) ≤ K' at hK'
    change PermBelow M (p.retainedTaylor (p.node i).isLt (prune live (mul X Y))) (prune live' (mul X' Y'))
    rw [prune_mul,prune_mul,p.retainedTaylor_mul]
    have left := p.factorSeries_retained i f.1 f.2 sign (retained f.1 (dep f (List.mem_cons_self ..))) K K' (M-R)
        (by linarith [p.pairedFactorLower_nonpos C C' i sign f]) (by linarith [p.pairedFactorLower_nonpos C C' i sign f])
    have right := compare (M-L) (by linarith) (by linarith)
    exact PermBelow.mul (p.retainedTaylor_lower _ lf) lf' (p.retainedTaylor_lower _ lo) ln left right

#print axioms factor_lower_of_retained
#print axioms factorProduct_retained

end Hilbert16.CleanRoom.Retention
