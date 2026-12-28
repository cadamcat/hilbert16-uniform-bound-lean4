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
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorInsertedFactors
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorInsertedRates
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialPrefixes
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorBackgroundFold
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorDependentFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorEarlierRates
import Hilbert16.CleanRoom.Tools.RetestTaylorFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorInsertedExpand
import Hilbert16.CleanRoom.Tools.RetestTaylorInsertedFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorInsertedRates
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.TerminalPositiveSupport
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
  {d : ℕ} (hd : d ≤ E.m) (j : Fin D.m) (fresh : j ∉ range p.node)
  (aligned : ∀ q : Fin E.m, q.val < d ↔ (p.node q).val < j.val) (sign : Bool)

local notation "live" => BackgroundPrefixLive C sign d hd
local notation "live'" => BackgroundPrefixLive C' sign (j.val+1) j.isLt

include fresh aligned in
/-- After pruning, an inserted band has only the zero-exponent factor
product, provided zero lies below its selected finite cutoff. -/
theorem independentInsertedFactorFold
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (K : ℝ) (fs : List (Fin E.m × Space d))
    (dep : ∀ f ∈ fs, f.1 ∉ range E.F.freeNode)
    (nonzero : ∀ f ∈ fs, live f.1 f.2)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    prune live' (fs.foldr (fun f acc => mul (BandExpansion.factorSeries (coreChildren C' sign j.val j.isLt K)
      (p.node f.1) (p.retainedPrefix j.isLt.le f.2)) acc) one) =
      if 0 < K ∨ fs = [] then [(0,p.insertedFactorTerm j fs)] else [] := by
  induction fs with
  | nil =>
    rw [if_pos (Or.inr rfl)]
    exact prune_one live'
  | cons f fs ih =>
    change prune live' (mul (BandExpansion.factorSeries (coreChildren C' sign j.val j.isLt K)
      (p.node f.1) (p.retainedPrefix j.isLt.le f.2)) _) = _
    rw [prune_mul,p.independentFactorSeries_inserted (π := π) (base := base) (injective := injective) hd j fresh aligned sign f.1 f.2 K
      (retained f.1 (dep f (List.mem_cons_self ..))) (nonzero f (List.mem_cons_self ..)),
      ih (fun g hg => dep g (List.mem_cons_of_mem _ hg)) (fun g hg => nonzero g (List.mem_cons_of_mem _ hg))]
    by_cases h : 0 < K
    · simp [h,mul,insertedFactorTerm,TaylorTerm.factor,TaylorTerm.mul]
    · simp [h,mul]

include fresh in
/-- The positive background power factor is the constant unit at an
inserted band of a retained term. -/
theorem independentInsertedBackgroundFactor
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (K Q : ℝ) (τ : TaylorTerm E.m d)
    (dep : TaylorTerm.DependentFactors E.F τ)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries)
    (q : Fin D.m) :
    prune live' (BandExpansion.backgroundFactor (coreChildren C' sign j.val j.isLt K) Q
        (p.retainedTerm j.isLt.le τ) q) = one := by
  by_cases kept : q ∈ range p.node
  · obtain ⟨l,rfl⟩ := kept
    unfold BandExpansion.backgroundFactor
    have read : (p.retainedTerm j.isLt.le τ).background (p.node l) = τ.background l := p.retainedPowers_old _ _
    rw [read]
    by_cases h : τ.background l = 0
    · rw [if_pos h,prune_one]
    · rw [if_neg h]
      have empty := p.independentBackgroundIncrement_inserted_nil (π := π) (base := base) j fresh l sign (retained l (dep.2 l h)) K
      have positive := positive_smul (τ.background l : ℂ) (BandExpansion.backgroundIncrement_positive (coreChildren C' sign j.val j.isLt K) (p.node l))
      rw [prune_expTrunc _ _ _ positive,prune_smul_nil _ empty,expTrunc_nil]
  · unfold BandExpansion.backgroundFactor
    have zero : (p.retainedTerm j.isLt.le τ).background q = 0 := p.retainedPowers_new τ.background kept
    rw [if_pos zero,prune_one]

include fresh in
/-- Since the weighted rates at fresh nodes vanish, and every retained
scale difference is semantically zero, so is the full rate argument
at an inserted band. -/
theorem independentInsertedRateArgument
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (K Q : ℝ) (τ : TaylorTerm E.m d)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    prune live' ((List.finRange D.m).flatMap (fun q => if j.val < q.val then
      smul (-((p.retainedTerm j.isLt.le τ).rate q : ℂ))
        (BandExpansion.rateDifference D.F (coreChildren C' sign j.val j.isLt K) Q q) else [])) = [] := by
  apply prune_flatMap_nil
  intro q hq
  split_ifs
  · by_cases kept : q ∈ range p.node
    · obtain ⟨l,rfl⟩ := kept
      exact prune_smul_nil _ (p.independentRateDifference_inserted_nil (π := π) (base := base) j fresh sign retained K Q l) _
    · have zero : (p.retainedTerm j.isLt.le τ).rate q = 0 := extendScaleCoefficient_new _ _ _ kept
      rw [zero,Complex.ofReal_zero,neg_zero,prune_smul_zero]
  · rfl

/-- The positive product of finitely many constant units is the unit
when its actual finite cutoff includes zero. -/
private theorem independentFoldFactors_one {m d : ℕ} (Q : ℝ) (positive : 0 < Q) {β : Type} (xs : List β) :
    foldFactors Q xs (fun _ => (one : TaylorSeries m d)) = one := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change mulTrunc Q one (foldFactors Q xs (fun _ => one)) = one
    rw [ih,mulTrunc,one_mul]
    simp [truncate,one,positive]

include fresh in
/-- At a positive cutoff the entire positive contribution of an
inserted owning band reduces to the constant unit after pruning. -/
theorem independentInsertedPositivePart
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (K Q : ℝ) (positive : 0 < Q) (τ : TaylorTerm E.m d)
    (dep : TaylorTerm.DependentFactors E.F τ)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    prune live' (mulTrunc Q
      (foldFactors Q (List.finRange D.m) (BandExpansion.backgroundFactor (coreChildren C' sign j.val j.isLt K) Q (p.retainedTerm j.isLt.le τ)))
      (expTrunc Q ((List.finRange D.m).flatMap fun q => if j.val < q.val then
        smul (-((p.retainedTerm j.isLt.le τ).rate q : ℂ))
          (BandExpansion.rateDifference D.F (coreChildren C' sign j.val j.isLt K) Q q) else []))) = one := by
  let row := fun q : Fin D.m => if j.val < q.val then
    smul (-((p.retainedTerm j.isLt.le τ).rate q : ℂ))
      (BandExpansion.rateDifference D.F (coreChildren C' sign j.val j.isLt K) Q q) else []
  have rowsPos : Positive ((List.finRange D.m).flatMap row) := by
    apply positive_flatMap
    intro q _
    unfold row
    split_ifs
    · exact positive_smul _ (BandExpansion.rateDifference_positive _ _ _ _)
    · exact positive_nil
  rw [prune_mulTrunc,foldFactors_prune,prune_expTrunc live' Q _ rowsPos,
    p.independentInsertedRateArgument (π := π) (base := base) (injective := injective) j fresh sign K Q τ retained,expTrunc_nil]
  have unit : (fun q : Fin D.m => prune live' (BandExpansion.backgroundFactor (coreChildren C' sign j.val j.isLt K) Q
      (p.retainedTerm j.isLt.le τ) q)) = (fun _ => one) :=
    funext fun q => p.independentInsertedBackgroundFactor (π := π) (base := base) (injective := injective) j fresh sign K Q τ dep retained q
  rw [unit,independentFoldFactors_one Q positive,mulTrunc,one_mul]
  simp [truncate,one,positive]

private theorem independentTruncate_nil_of_nonpositive {m d : ℕ} (M : ℝ) (nonpos : M ≤ 0)
    (X : TaylorSeries m d) (low : LowerBound 0 X) : truncate M X = [] := by
  unfold truncate
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  have hn : ¬ a.1 < M := not_lt_of_ge (nonpos.trans (low a ha))
  simp [hn]

include fresh aligned in
/-- The full actual expansion across an inserted zero band is the
unchanged retained term at exponent zero, whenever zero lies below
the requested cutoff. If it does not, the pruned expansion is empty. -/
theorem independentInsertedExpandTerm
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (τ : TaylorTerm E.m d) (M : ℝ)
    (dep : TaylorTerm.DependentFactors E.F τ) (nonzero : ¬ TaylorTerm.Dead live τ)
    (rate : TaylorTerm.EarlierRatesZero d τ)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    prune live' (BandExpansion.expandTerm D.F (coreChildren C' sign j.val j.isLt
      (M+coreKidShift C' sign j.val j.isLt (p.retainedTerm j.isLt.le τ))) j.isLt M
      (p.retainedTerm j.isLt.le τ)) = if 0 < M then [(0,p.retainedTerm j.isLt τ)] else [] := by
  let ret := p.retainedTerm j.isLt.le τ
  let K := M+coreKidShift C' sign j.val j.isLt ret
  let A := τ.factors.foldr (fun f acc => mul (BandExpansion.factorSeries (coreChildren C' sign j.val j.isLt K)
    (p.node f.1) (p.retainedPrefix j.isLt.le f.2)) acc) one
  let Q := M - min 0 (minExponent A)
  let row := fun q : Fin D.m => if j.val < q.val then
    smul (-(ret.rate q : ℂ)) (BandExpansion.rateDifference D.F (coreChildren C' sign j.val j.isLt K) Q q) else []
  let B := mulTrunc Q
    (foldFactors Q (List.finRange D.m) (BandExpansion.backgroundFactor (coreChildren C' sign j.val j.isLt K) Q ret))
    (expTrunc Q ((List.finRange D.m).flatMap row))
  have zero : ret.rate j = 0 := extendScaleCoefficient_new _ _ _ fresh
  have expanded : BandExpansion.expandTerm D.F (coreChildren C' sign j.val j.isLt K) j.isLt M ret =
      truncate M (shift 0 (mul [(0,BandExpansion.baseTerm ret)] (mul A B))) := by
    unfold BandExpansion.expandTerm
    simp only [zero,sub_zero]
    unfold A
    rw [show ret.factors = τ.factors.map (fun f => (p.node f.1,p.retainedPrefix j.isLt.le f.2)) from rfl, List.foldr_map]
    rfl
  have coeff : τ.coeff ≠ 0 := fun h => nonzero (Or.inl h)
  have factorLive : ∀ f ∈ τ.factors, live f.1 f.2 := by
    intro f hf
    by_contra no
    exact nonzero (Or.inr ⟨f,hf,no⟩)
  have readA : prune live' A = if 0 < K ∨ τ.factors = [] then [(0,p.insertedFactorTerm j τ.factors)] else [] :=
    p.independentInsertedFactorFold (π := π) (base := base) (injective := injective) hd j fresh aligned sign K τ.factors dep.1 factorLive retained
  have baseTermRead : prune live' [(0,BandExpansion.baseTerm ret)] = [(0,BandExpansion.baseTerm ret)] := by
    simp [prune,TaylorTerm.Dead,BandExpansion.baseTerm,ret,retainedTerm,coeff]
  have shift0 (X : TaylorSeries D.m (j.val+1)) : shift 0 X = X := by simp [shift]
  change prune live' (BandExpansion.expandTerm D.F (coreChildren C' sign j.val j.isLt K) j.isLt M ret) = _
  rw [expanded,prune_truncate,prune_shift,shift0,prune_mul,prune_mul,baseTermRead,readA]
  by_cases positive : 0 < M
  · have Kpos : 0 < K := by
      change 0 < M + -min 0 (termLower C' sign j.val j.isLt ret)
      linarith [min_le_left 0 (termLower C' sign j.val j.isLt ret)]
    have Qpos : 0 < Q := by dsimp [Q]; linarith [min_le_left 0 (minExponent A)]
    have readB : prune live' B = one := p.independentInsertedPositivePart (π := π) (base := base) (injective := injective) j fresh sign K Q Qpos τ dep retained
    rw [if_pos (Or.inl Kpos),readB,if_pos positive]
    have term : (BandExpansion.baseTerm ret).mul (p.insertedFactorTerm j τ.factors) = p.retainedTerm j.isLt τ := by
      unfold BandExpansion.baseTerm insertedFactorTerm TaylorTerm.mul
      refine ?_
      have r := p.retainedTerm_inserted_rate j fresh aligned τ rate
      change BandExpansion.laterRate j.val ret.rate = (p.retainedTerm j.isLt τ).rate at r
      rw [show ret.coeff*1 = (p.retainedTerm j.isLt τ).coeff from mul_one τ.coeff]
      simp only [List.nil_append,add_zero,r]
      rfl
    simp [mul,one,truncate,positive,TaylorTerm.mul_one,term]
  · rw [if_neg positive]
    apply independentTruncate_nil_of_nonpositive M (le_of_not_gt positive)
    apply LowerBound.mono (L := (0 : ℝ)+0) (by simp)
    apply lowerBound_mul
    · intro a ha; rw [List.mem_singleton] at ha; subst a; exact le_rfl
    · apply LowerBound.mono (L := (0 : ℝ)+0) (by simp)
      apply lowerBound_mul
      · split_ifs
        · intro a ha; rw [List.mem_singleton] at ha; subst a; exact le_rfl
        · exact lowerBound_nil _
      · apply prune_lower
        unfold B
        apply LowerBound.mono (L := (0 : ℝ)+0) (by simp)
        apply lowerBound_mulTrunc
        · exact foldFactors_lower _ _ _ (fun l _ => BandExpansion.backgroundFactor_lowerBound _ _ _ _)
        · apply lowerBound_expTrunc
          apply lowerBound_flatMap
          intro q _
          unfold row
          split_ifs
          · exact lowerBound_smul _ (BandExpansion.rateDifference_lowerBound _ _ _ q)
          · exact lowerBound_nil _


#print axioms independentInsertedFactorFold
#print axioms independentInsertedBackgroundFactor
#print axioms independentInsertedRateArgument
#print axioms independentInsertedPositivePart
#print axioms independentInsertedExpandTerm

end Hilbert16.CleanRoom.Retention
