import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinCover
import Hilbert16.MixedLayers.Weighted.Pending.BinPartition
import Hilbert16.MixedLayers.Weighted.Pending.BinRangeContainment
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSmooth
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightSupport
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
/-!
# The weighted raw functions are smooth on open domains
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedWeightedChart

variable (X : MixedWeightedChart word A)

private theorem continuous_weighted_complexOrdinaryPart :
    Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

private theorem continuous_weighted_complexFreePart :
    Continuous (complexFreePart : ComplexSpace (n + k) → ComplexSpace k) :=
  continuous_pi fun j => continuous_apply (Fin.natAdd n j)

private theorem continuous_weighted_flagScaleStep (F : FlagSignature m k) :
    Continuous (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      flagScaleStep F q.1.1 q.1.2 q.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ Set.range F.freeNode
  · have heq : (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        flagScaleStep F q.1.1 q.1.2 q.2 i) = (fun q => q.1.2 (Classical.choose hi)) := by
      funext q
      simp [flagScaleStep, hi]
    rw [heq]
    exact (continuous_apply (Classical.choose hi)).comp (continuous_snd.comp continuous_fst)
  · have heq : (fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
        flagScaleStep F q.1.1 q.1.2 q.2 i) =
        (fun q => Complex.exp ((∑ j : Fin m, (F.coefficient i j : ℂ) * q.2 j) + q.1.1 i)) := by
      funext q
      simp [flagScaleStep, hi]
    rw [heq]
    refine Continuous.cexp ?_
    refine Continuous.add ?_ ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
    exact continuous_finsetSum Finset.univ (fun j _ =>
      continuous_const.mul ((continuous_apply j).comp continuous_snd))

private theorem weightedFlagScaleTransition_iter_fst (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).1 = p := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).1 = p
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      simp [T, ih]

private theorem weightedFlagScaleTransition_iter_snd (F : FlagSignature m k) (r : ℕ)
    (p : ComplexSpace m × ComplexSpace k) :
    ((fun q : (ComplexSpace m × ComplexSpace k) × ComplexSpace m =>
      (q.1, flagScaleStep F q.1.1 q.1.2 q.2))^[r] (p, (0 : ComplexSpace m))).2 =
      (flagScaleStep F p.1 p.2)^[r] 0 := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  change (T^[r] (p, (0 : ComplexSpace m))).2 = (flagScaleStep F p.1 p.2)^[r] 0
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [T]
      rw [weightedFlagScaleTransition_iter_fst F r p, ih]

private theorem continuous_weighted_flagScaleVector (F : FlagSignature m k) :
    Continuous (fun p : ComplexSpace m × ComplexSpace k => flagScaleVector F p.1 p.2) := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  have hT : Continuous T := continuous_fst.prodMk (continuous_weighted_flagScaleStep F)
  have hTiter : Continuous (T^[m]) := hT.iterate m
  have hembed : Continuous (fun p : ComplexSpace m × ComplexSpace k => (p, (0 : ComplexSpace m))) :=
    continuous_id.prodMk continuous_const
  have hcomp : Continuous (fun p => (T^[m] (p, (0 : ComplexSpace m))).2) :=
    continuous_snd.comp (hTiter.comp hembed)
  have heq : (fun p : ComplexSpace m × ComplexSpace k =>
      (T^[m] (p, (0 : ComplexSpace m))).2) =
      (fun p => flagScaleVector F p.1 p.2) := by
    funext p
    exact weightedFlagScaleTransition_iter_snd F m p
  rwa [heq] at hcomp

private theorem continuousOn_weightedFlagScales (E : FlagChartExtension D) :
    ContinuousOn (fun x : ComplexSpace (n + k) => flagScales E x)
      (complexOrdinaryPart ⁻¹' E.domain) := by
  have hbackOn : ContinuousOn E.background E.domain := by
    rw [continuousOn_pi]
    intro l
    exact (E.background_analytic l).continuousOn
  have hback : ContinuousOn
      (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x))
      (complexOrdinaryPart ⁻¹' E.domain) := by
    refine ContinuousOn.comp' hbackOn
      continuous_weighted_complexOrdinaryPart.continuousOn (fun x hx => hx)
  have hfree : ContinuousOn (fun x : ComplexSpace (n + k) => complexFreePart x)
      (complexOrdinaryPart ⁻¹' E.domain) :=
    continuous_weighted_complexFreePart.continuousOn
  have hpair : ContinuousOn (fun x : ComplexSpace (n + k) =>
      (E.background (complexOrdinaryPart x), complexFreePart x))
      (complexOrdinaryPart ⁻¹' E.domain) := hback.prodMk hfree
  have hscale := (continuous_weighted_flagScaleVector F).comp_continuousOn' hpair
  exact hscale

/- Proof sketch. `x ↦ complexOrdinaryPart x` is continuous linear, `X.extension.domain` open; on the open preimage the
backgrounds are analytic (`background_analytic`), so `x ↦ flagScales X.extension x X.binNode` (a finite composition of
`exp`, sums and products of backgrounds and free coordinates, `flagScaleVector`) is continuous there; its norm is continuous and
`binOpen p` is open (`isOpen_Ioo`): `ContinuousOn.isOpen_inter_preimage`. The weighted domain is a union of finite intersections
with extraction domains, open by `FlagPresentation.isOpen_extractDomain` (OneRateLayers/Pending/ExtractDomainOpen.lean). -/
/-- Source: `08-mixed.tex:1138–1225`; smooth partitions: `:1216–1222`. -/
theorem isOpen_weightedDomain (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (j : ℕ) :
    IsOpen (X.weightedDomain ν hν s j) := by
  have hAnnulus : ∀ p : ℤ, IsOpen (X.binAnnulus p) := by
    intro p
    let U : Set (ComplexSpace (n + k)) := complexOrdinaryPart ⁻¹' X.extension.domain
    have hU : IsOpen U := X.extension.domain_open.preimage continuous_weighted_complexOrdinaryPart
    have hmod : ContinuousOn (binModulus X.extension X.binNode) U := by
      have hscales : ContinuousOn (fun x => flagScales X.extension x) U :=
        continuousOn_weightedFlagScales X.extension
      have hnode : ContinuousOn (fun x => flagScales X.extension x X.binNode) U :=
        (continuous_apply X.binNode).comp_continuousOn hscales
      exact continuous_norm.comp_continuousOn hnode
    have hbin : IsOpen (binOpen p) := by
      rw [binOpen]
      exact isOpen_Ioo
    have hopen : IsOpen (U ∩ (binModulus X.extension X.binNode) ⁻¹' binOpen p) :=
      hmod.isOpen_inter_preimage hU hbin
    have heq : U ∩ (binModulus X.extension X.binNode) ⁻¹' binOpen p = X.binAnnulus p := by
      ext x
      rfl
    exact heq ▸ hopen
  unfold weightedDomain
  apply isOpen_iUnion
  intro p
  exact (((hAnnulus p).inter ((X.rawPres ν hν s (p - 1)).isOpen_extractDomain j)).inter
      ((X.rawPres ν hν s p).isOpen_extractDomain j)).inter
      ((X.rawPres ν hν s (p + 1)).isOpen_extractDomain j)


end MixedWeightedChart

end Hilbert16.MixedLayers
