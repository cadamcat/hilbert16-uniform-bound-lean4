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
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorFactorProducts
import Hilbert16.CleanRoom.Tools.RetestIndependentTaylorPositivePart
import Hilbert16.CleanRoom.Tools.RetestMonomialDead
import Hilbert16.CleanRoom.Tools.RetestMonomialLive
import Hilbert16.CleanRoom.Tools.RetestMonomialPrefixes
import Hilbert16.CleanRoom.Tools.RetestMonomialTermMap
import Hilbert16.CleanRoom.Tools.RetestTaylorBackgroundFold
import Hilbert16.CleanRoom.Tools.RetestTaylorCutoffPerm
import Hilbert16.CleanRoom.Tools.RetestTaylorDependentFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorExpandTerm
import Hilbert16.CleanRoom.Tools.RetestTaylorExpansionCutoff
import Hilbert16.CleanRoom.Tools.RetestTaylorFactors
import Hilbert16.CleanRoom.Tools.RetestTaylorMapped
import Hilbert16.CleanRoom.Tools.RetestTaylorPruneAlgebra
import Hilbert16.ExponentialMonomial.TaylorBounds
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

/-- The selected child cutoff covers the required common negative-factor
allowance on the original band. -/
theorem independentPairedProductLower_old (fs : List (Fin E.m × Space i.val)) :
    (fs.map (fun f => atlasChildLower C sign i.val i.isLt f.1 f.2)).sum ≤
      p.independentPairedProductLower C C' i sign fs := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    change atlasChildLower C sign i.val i.isLt f.1 f.2 + _ ≤ p.independentPairedFactorLower C C' i sign f + _
    exact add_le_add (le_max_left _ _) ih

theorem independentPairedProductLower_new (fs : List (Fin E.m × Space i.val)) :
    (fs.map (fun f => atlasChildLower C' sign (p.node i).val (p.node i).isLt
      (p.node f.1) (p.retainedPrefix (p.node i).isLt.le f.2))).sum ≤
      p.independentPairedProductLower C C' i sign fs := by
  induction fs with
  | nil => exact le_rfl
  | cons f fs ih =>
    change atlasChildLower C' sign (p.node i).val (p.node i).isLt (p.node f.1)
      (p.retainedPrefix (p.node i).isLt.le f.2) + _ ≤ p.independentPairedFactorLower C C' i sign f + _
    exact add_le_add (le_max_right _ _) ih

/-- The full actual band expansion of a retained live term commutes
with insertion below its requested cutoff. Its two locally chosen
positive cutoffs both cover all potentially contributing live factors. -/
theorem independentExpandTerm_retained
    (injective : Function.Injective (ComplexOrdinaryGerm.pullback π (π.analyticAt _) base)) (τ : TaylorTerm E.m i.val) (M : ℝ)
    (dep : TaylorTerm.DependentFactors E.F τ) (nonzero : τ.coeff ≠ 0)
    (retained : ∀ l ∉ range E.F.freeNode,
      ((C'.backgroundAtlas (p.node l)).tree.array sign).toHahnSeries =
        p.independentReindexSeries π base ((C.backgroundAtlas l).tree.array sign).toHahnSeries) :
    PermBelow M
      (p.retainedTaylor (p.node i).isLt
        (prune (BackgroundPrefixLive C sign (i.val+1) i.isLt)
          (BandExpansion.expandTerm E.F (coreChildren C sign i.val i.isLt
            (M+coreKidShift C sign i.val i.isLt τ)) i.isLt M τ)))
      (prune (BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt)
        (BandExpansion.expandTerm D.F (coreChildren C' sign (p.node i).val (p.node i).isLt
          (M+coreKidShift C' sign (p.node i).val (p.node i).isLt (p.retainedTerm (p.node i).isLt.le τ)))
          (p.node i).isLt M (p.retainedTerm (p.node i).isLt.le τ))) := by
  let live := BackgroundPrefixLive C sign (i.val+1) i.isLt
  let live' := BackgroundPrefixLive C' sign ((p.node i).val+1) (p.node i).isLt
  let ret := p.retainedTerm (p.node i).isLt.le τ
  let e := τ.rate i
  have rate : ret.rate (p.node i) = e := extendScaleCoefficient_old _ _ _
  let T := M-e
  let S := p.independentPairedProductLower C C' i sign τ.factors
  let K := M+coreKidShift C sign i.val i.isLt τ
  let K' := M+coreKidShift C' sign (p.node i).val (p.node i).isLt ret
  have oldK : T-S ≤ K := by
    change M-e-S ≤ M + -min 0 (termLower C sign i.val i.isLt τ)
    unfold termLower
    have bound := p.independentPairedProductLower_old (C := C) (C' := C') i sign τ.factors
    change _ ≤ S at bound
    linarith [min_le_right 0 ((τ.factors.map (fun f => atlasChildLower C sign i.val i.isLt f.1 f.2)).sum+e)]
  have newK : T-S ≤ K' := by
    change M-e-S ≤ M + -min 0 (termLower C' sign (p.node i).val (p.node i).isLt ret)
    unfold termLower
    change _ ≤ M + -min 0 ((ret.factors.map _).sum + ret.rate (p.node i))
    rw [rate]
    change _ ≤ M + -min 0 (((τ.factors.map (fun f => (p.node f.1,p.retainedPrefix (p.node i).isLt.le f.2))).map _).sum + e)
    simp only [List.map_map,Function.comp_def]
    have bound := p.independentPairedProductLower_new (C := C) (C' := C') i sign τ.factors
    change _ ≤ S at bound
    linarith [min_le_right 0 ((τ.factors.map (fun f => atlasChildLower C' sign (p.node i).val (p.node i).isLt (p.node f.1)
      (p.retainedPrefix (p.node i).isLt.le f.2))).sum + e)]
  let F₀ := independentOldFactorProduct C i sign K τ.factors
  let F₁ := p.independentNewFactorProduct C' i sign K' τ.factors
  let X := p.retainedTaylor (p.node i).isLt (prune live F₀)
  let Y := prune live' F₁
  obtain ⟨low,low',compare⟩ := p.independentFactorProduct_retained (π := π) (base := base) (injective := injective) C C' i sign K K' retained τ.factors dep.1
  have matched : PermBelow T X Y := compare T oldK newK
  let L := minZero (truncate T X)
  let H := T-L
  let Q := T-minZero F₀
  let Q' := T-minZero F₁
  have Lbound : S ≤ L := le_minZero (p.independentPairedProductLower_nonpos C C' i sign τ.factors)
    (lowerBound_truncate (p.retainedTaylor_lower _ low))
  have H_K : H ≤ K := by dsimp [H]; linarith
  have H_K' : H ≤ K' := by dsimp [H]; linarith
  have Lold : minZero F₀ ≤ L := by
    change minZero F₀ ≤ minZero (truncate T (p.retainedTaylor (p.node i).isLt (prune live F₀)))
    rw [← p.retainedTaylor_truncate]
    unfold minZero
    rw [p.retainedTaylor_minExponent]
    exact minZero_truncate_prune_lower live T F₀
  have Lnew : minZero F₁ ≤ L := by
    change minZero F₁ ≤ minZero (truncate T X)
    rw [minZero_perm matched]
    exact minZero_truncate_prune_lower live' T F₁
  have H_Q : H ≤ Q := by dsimp [H,Q]; linarith
  have H_Q' : H ≤ Q' := by dsimp [H,Q']; linarith
  let B₀ := mulTrunc Q
    (foldFactors Q (List.finRange E.m) (BandExpansion.backgroundFactor (coreChildren C sign i.val i.isLt K) Q τ))
    (expTrunc Q (independentOldRateArgument (C := C) i sign τ K Q))
  let B₁ := mulTrunc Q'
    (foldFactors Q' (List.finRange D.m) (BandExpansion.backgroundFactor (coreChildren C' sign (p.node i).val (p.node i).isLt K') Q' ret))
    (expTrunc Q' (p.independentNewRateArgument (C' := C') i sign τ K' Q'))
  have positive : PermBelow H (p.retainedTaylor (p.node i).isLt (prune live B₀)) (prune live' B₁) :=
    p.independentPositivePart_retained (π := π) (base := base) (injective := injective) i sign τ K K' Q Q' H dep retained H_K H_K' H_Q H_Q'
  have pos₀ : LowerBound 0 B₀ := by
    unfold B₀
    apply LowerBound.mono (L := (0 : ℝ)+0) (by simp)
    apply lowerBound_mulTrunc
    · exact foldFactors_lower _ _ _ (fun l _ => BandExpansion.backgroundFactor_lowerBound _ _ _ _)
    · apply lowerBound_expTrunc
      apply lowerBound_flatMap
      intro l _
      split_ifs
      · exact lowerBound_smul _ (BandExpansion.rateDifference_lowerBound _ _ _ l)
      · intro a ha; exact False.elim (List.not_mem_nil ha)
  have pos₁ : LowerBound 0 B₁ := by
    unfold B₁
    apply LowerBound.mono (L := (0 : ℝ)+0) (by simp)
    apply lowerBound_mulTrunc
    · exact foldFactors_lower _ _ _ (fun l _ => BandExpansion.backgroundFactor_lowerBound _ _ _ _)
    · apply lowerBound_expTrunc
      apply lowerBound_flatMap
      intro l _
      split_ifs
      · exact lowerBound_smul _ (BandExpansion.rateDifference_lowerBound _ _ _ l)
      · intro a ha; exact False.elim (List.not_mem_nil ha)
  have product := matched.mul_positive_tail (p.retainedTaylor_lower _ (prune_lower live pos₀)) (prune_lower live' pos₁) positive
  have base₀ : prune live [(0,BandExpansion.baseTerm τ)] = [(0,BandExpansion.baseTerm τ)] := by
    simp [prune,TaylorTerm.Dead,BandExpansion.baseTerm,nonzero]
  have base₁ : prune live' [(0,BandExpansion.baseTerm ret)] = [(0,BandExpansion.baseTerm ret)] := by
    simp [prune,TaylorTerm.Dead,BandExpansion.baseTerm,ret,retainedTerm,nonzero]
  have mappedBase : p.retainedTaylor (p.node i).isLt [(0,BandExpansion.baseTerm τ)] = [(0,BandExpansion.baseTerm ret)] := by
    simp only [retainedTaylor,List.map_singleton,p.retainedTerm_baseTerm]
    rfl
  have oldExpand : BandExpansion.expandTerm E.F (coreChildren C sign i.val i.isLt K) i.isLt M τ =
      truncate M (shift e (mul [(0,BandExpansion.baseTerm τ)] (mul F₀ B₀))) := by
    rfl
  have newExpand : BandExpansion.expandTerm D.F (coreChildren C' sign (p.node i).val (p.node i).isLt K') (p.node i).isLt M ret =
      truncate M (shift e (mul [(0,BandExpansion.baseTerm ret)] (mul F₁ B₁))) := by
    unfold BandExpansion.expandTerm
    rw [rate]
    unfold F₁ independentNewFactorProduct
    rw [show ret.factors = τ.factors.map (fun f => (p.node f.1,p.retainedPrefix (p.node i).isLt.le f.2)) from rfl, List.foldr_map]
    rfl
  change PermBelow M (p.retainedTaylor (p.node i).isLt (prune live
    (BandExpansion.expandTerm E.F (coreChildren C sign i.val i.isLt K) i.isLt M τ))) (prune live'
    (BandExpansion.expandTerm D.F (coreChildren C' sign (p.node i).val (p.node i).isLt K') (p.node i).isLt M ret))
  rw [oldExpand,newExpand,prune_truncate,prune_truncate,prune_shift,prune_shift,prune_mul,prune_mul,
    prune_mul,prune_mul,base₀,base₁,p.retainedTaylor_truncate,p.retainedTaylor_shift,p.retainedTaylor_mul,
    p.retainedTaylor_mul,mappedBase]
  unfold PermBelow
  rw [truncate_twice le_rfl,truncate_twice le_rfl]
  exact (product.base (BandExpansion.baseTerm ret)).shift


#print axioms independentExpandTerm_retained

end Hilbert16.CleanRoom.Retention
