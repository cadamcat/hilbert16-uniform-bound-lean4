import Mathlib.Data.List.Sort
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
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorDependentFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorIncrement
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.CleanRoom.Tools.RetestTaylorRateCompare
import Hilbert16.ExponentialMonomial.TaylorBounds
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.ExponentialMonomial.TaylorOnPath
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained product of positive background factors -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial.TaylorSeries
open Set Classical Hilbert16.Blueprint
variable {m d : ℕ}

theorem one_mul (X : TaylorSeries m d) : mul one X = X := by
  unfold mul one
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have ident : (fun q : ℝ × TaylorTerm m d => (0+q.1,TaylorTerm.one.mul q.2)) = id := by
    funext q
    cases q with
    | mk a τ => cases τ; simp [TaylorTerm.one,TaylorTerm.mul,id]
  rw [ident,List.map_id]

/-- The extra truncation of a product with the constant one is invisible
below the smaller requested cutoff. -/
theorem one_mulTrunc_perm {M Q : ℝ} (le : M ≤ Q) (X : TaylorSeries m d) :
    PermBelow M (mulTrunc Q one X) X := by
  unfold PermBelow mulTrunc
  rw [one_mul,truncate_twice le]

def foldFactors {α : Type} (Q : ℝ) (xs : List α) (f : α → TaylorSeries m d) : TaylorSeries m d :=
  xs.foldr (fun a acc => mulTrunc Q (f a) acc) one

theorem foldFactors_lower {α : Type} (Q : ℝ) (xs : List α) (f : α → TaylorSeries m d)
    (bound : ∀ a ∈ xs, LowerBound 0 (f a)) : LowerBound 0 (foldFactors Q xs f) := by
  induction xs with
  | nil => exact lowerBound_one
  | cons a xs ih =>
    change LowerBound 0 (mulTrunc Q (f a) (foldFactors Q xs f))
    simpa only [zero_add] using lowerBound_mulTrunc (bound a (List.mem_cons_self ..))
      (ih (fun b hb => bound b (List.mem_cons_of_mem _ hb)))

theorem foldFactors_compare {α : Type} (M Q R : ℝ) (leQ : M ≤ Q) (leR : M ≤ R)
    (xs : List α) (f g : α → TaylorSeries m d)
    (fBound : ∀ a ∈ xs, LowerBound 0 (f a)) (gBound : ∀ a ∈ xs, LowerBound 0 (g a))
    (same : ∀ a ∈ xs, PermBelow M (f a) (g a)) : PermBelow M (foldFactors Q xs f) (foldFactors R xs g) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a xs ih =>
    have fTail : ∀ b ∈ xs, LowerBound 0 (f b) := fun b hb => fBound b (List.mem_cons_of_mem _ hb)
    have gTail : ∀ b ∈ xs, LowerBound 0 (g b) := fun b hb => gBound b (List.mem_cons_of_mem _ hb)
    exact PermBelow.mulTrunc leQ leR (fBound a (List.mem_cons_self ..)) (gBound a (List.mem_cons_self ..))
      (foldFactors_lower Q xs f fTail) (foldFactors_lower R xs g gTail) (same a (List.mem_cons_self ..))
      (ih fTail gTail (fun b hb => same b (List.mem_cons_of_mem _ hb)))

theorem foldFactors_prune {α : Type} (live : Fin m → Space d → Prop) (Q : ℝ) (xs : List α) (f : α → TaylorSeries m d) :
    prune live (foldFactors Q xs f) = foldFactors Q xs (fun a => prune live (f a)) := by
  induction xs with
  | nil => exact prune_one live
  | cons a xs ih =>
    change prune live (mulTrunc Q (f a) (foldFactors Q xs f)) = _
    rw [prune_mulTrunc,ih]
    rfl

/-- Inserting a constant-one factor has no effect on a common cutoff
of the positive finite product. -/
theorem foldFactors_filter_one {α : Type} (M Q : ℝ) (leQ : M ≤ Q)
    (xs : List α) (pred : α → Bool) (f : α → TaylorSeries m d)
    (bound : ∀ a ∈ xs, LowerBound 0 (f a)) (unit : ∀ a ∈ xs, pred a = false → f a = one) :
    PermBelow M (foldFactors Q xs f) (foldFactors Q (xs.filter pred) f) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons a xs ih =>
    have tailBound : ∀ b ∈ xs, LowerBound 0 (f b) := fun b hb => bound b (List.mem_cons_of_mem _ hb)
    have perm := ih tailBound (fun b hb => unit b (List.mem_cons_of_mem _ hb))
    cases h : pred a
    · have hOne := unit a (List.mem_cons_self ..) h
      have tail : (a::xs).filter pred = xs.filter pred := by simp [h]
      rw [tail]
      change PermBelow M (mulTrunc Q (f a) (foldFactors Q xs f)) _
      rw [hOne]
      exact (one_mulTrunc_perm leQ _).trans perm
    · have head : (a::xs).filter pred = a::xs.filter pred := by simp [h]
      rw [head]
      exact PermBelow.mulTrunc leQ leQ (bound a (List.mem_cons_self ..)) (bound a (List.mem_cons_self ..))
        (foldFactors_lower Q xs f tailBound) (foldFactors_lower Q (xs.filter pred) f (fun b hb => tailBound b (List.mem_of_mem_filter hb)))
        (List.Perm.refl _) perm

end Hilbert16.ExponentialMonomial.TaylorSeries

namespace Hilbert16.CleanRoom.Retention
open Set Classical Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ExponentialMonomial
open TaylorSeries

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} (p : Retention E D)
  {C : PacketCore E.Tag E.F E.n E.b} {C' : PacketCore D.Tag D.F D.n D.b}

/-- The retained finite node list appears in exactly its original order. -/
theorem finRange_filter_retained : (List.finRange D.m).filter (fun j => decide (j ∈ range p.node)) =
    (List.finRange E.m).map p.node := by
  have old : ((List.finRange E.m).map p.node).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.sortedLT_finRange E.m).pairwise.imp (fun h => p.node.strictMono h)
  have new : ((List.finRange D.m).filter (fun j => decide (j ∈ range p.node))).Pairwise (· < ·) :=
    (List.sortedLT_finRange D.m).pairwise.filter _
  apply new.eq_of_mem_iff old
  intro j
  simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,List.mem_map,true_and,Set.mem_range]

theorem retainedTaylor_foldFactors {d e : ℕ} (he : e ≤ D.m) {α : Type} (Q : ℝ)
    (xs : List α) (f : α → TaylorSeries E.m d) :
    p.retainedTaylor he (foldFactors Q xs f) = foldFactors Q xs (fun a => p.retainedTaylor he (f a)) := by
  induction xs with
  | nil => exact p.retainedTaylor_one he
  | cons a xs ih =>
    change p.retainedTaylor he (mulTrunc Q (f a) (foldFactors Q xs f)) = _
    rw [p.retainedTaylor_mulTrunc,ih]
    rfl

/-- The positive contribution of one retained background exponential
power compares on the two actual finite band cutoffs. -/
theorem backgroundFactor_retained (i l : Fin E.m) (sign : Bool) (τ : TaylorTerm E.m i.val)
    (dep : TaylorTerm.DependentFactors E.F τ)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.reindexSeries ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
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
    have same := (p.backgroundIncrement_retained i l sign (retained l (dep.2 l z)) K K' M oldK newK).smul (τ.background l : ℂ)
    have posX : Positive (smul (τ.background l : ℂ) X) := positive_smul _ (BandExpansion.backgroundIncrement_positive (coreChildren C sign i.val i.isLt K) l)
    have posY : Positive (smul (τ.background l : ℂ) Y) := positive_smul _ (BandExpansion.backgroundIncrement_positive (coreChildren C' sign (p.node i).val (p.node i).isLt K') (p.node l))
    rw [prune_expTrunc live Q _ posX,prune_expTrunc live' Q' _ posY,prune_smul _ _ _ nz,prune_smul _ _ _ nz,
      p.retainedTaylor_expTrunc,p.retainedTaylor_smul]
    exact same.expTrunc oldQ newQ
      (positive_smul _ (p.retainedTaylor_positive _ (prune_positive live (BandExpansion.backgroundIncrement_positive _ l))))
      (positive_smul _ (prune_positive live' (BandExpansion.backgroundIncrement_positive _ (p.node l))))

#print axioms finRange_filter_retained
#print axioms backgroundFactor_retained

end Hilbert16.CleanRoom.Retention
