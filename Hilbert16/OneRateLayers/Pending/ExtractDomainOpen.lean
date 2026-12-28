import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# The extraction domains of a flag presentation are open
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}
  {E : FlagChartExtension C}

/- Proof sketch. Let `U = {x | complexOrdinaryPart x ∈ P.ordinaryDomain}`, open (preimage of an open set
under the continuous linear `complexOrdinaryPart`). On `U` the map `x ↦ P.pointAt j x` is continuous:
its second component is `complexOrdinaryPart`; each first component is `0` or
`flagShiftFrom E 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x)`, where `P.factor t` is analytic
(hence continuous) on `P.ordinaryDomain` and `flagShiftFrom` is `Complex.exp` of a finite sum of constants
times `flagScales E x l`; `flagScales E x = flagScaleVector F (E.background (complexOrdinaryPart x))
(complexFreePart x)` is continuous where `E.background` is continuous, i.e. on
`P.ordinaryDomain ⊆ E.domain` (`E.background_analytic`, `P.ordinaryDomain_chart`): `flagScaleVector` is a
finite iterate of `flagScaleStep`, continuous jointly in `(B, X, Z)` (`Function.iterate` induction).
Then `extractDomain = U ∩ pointAt ⁻¹' P.room` is open by `ContinuousOn.isOpen_inter_preimage`
with `P.room_open`. -/

private theorem continuous_complexOrdinaryPart :
    Continuous (complexOrdinaryPart : ComplexSpace (n + k) → ComplexSpace n) :=
  continuous_pi fun j => continuous_apply (Fin.castAdd k j)

private theorem continuous_complexFreePart :
    Continuous (complexFreePart : ComplexSpace (n + k) → ComplexSpace k) :=
  continuous_pi fun j => continuous_apply (Fin.natAdd n j)

private theorem continuous_flagScaleStep (F : FlagSignature m k) :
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

private theorem layerFlagScaleTransition_iter_fst (F : FlagSignature m k) (r : ℕ)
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

private theorem layerFlagScaleTransition_iter_snd (F : FlagSignature m k) (r : ℕ)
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
      rw [layerFlagScaleTransition_iter_fst F r p, ih]

private theorem continuous_flagScaleVector (F : FlagSignature m k) :
    Continuous (fun p : ComplexSpace m × ComplexSpace k => flagScaleVector F p.1 p.2) := by
  let T : ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) →
      ((ComplexSpace m × ComplexSpace k) × ComplexSpace m) := fun q =>
    (q.1, flagScaleStep F q.1.1 q.1.2 q.2)
  have hT : Continuous T := continuous_fst.prodMk (continuous_flagScaleStep F)
  have hTiter : Continuous (T^[m]) := hT.iterate m
  have hembed : Continuous (fun p : ComplexSpace m × ComplexSpace k => (p, (0 : ComplexSpace m))) :=
    continuous_id.prodMk continuous_const
  have hcomp : Continuous (fun p => (T^[m] (p, (0 : ComplexSpace m))).2) :=
    continuous_snd.comp (hTiter.comp hembed)
  have heq : (fun p : ComplexSpace m × ComplexSpace k => (T^[m] (p, (0 : ComplexSpace m))).2) =
      (fun p => flagScaleVector F p.1 p.2) := by
    funext p
    exact layerFlagScaleTransition_iter_snd F m p
  rwa [heq] at hcomp

private theorem continuousOn_flagScales (P : FlagPresentation E) :
    ContinuousOn (fun x : ComplexSpace (n + k) => flagScales E x)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
  have hbackOn : ContinuousOn E.background E.domain := by
    rw [continuousOn_pi]
    intro l
    exact (E.background_analytic l).continuousOn
  have hback : ContinuousOn (fun x : ComplexSpace (n + k) => E.background (complexOrdinaryPart x))
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    refine ContinuousOn.comp' (hbackOn.mono P.ordinaryDomain_chart)
      continuous_complexOrdinaryPart.continuousOn (fun x hx => hx)
  have hfree : ContinuousOn (fun x : ComplexSpace (n + k) => complexFreePart x)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} :=
    continuous_complexFreePart.continuousOn
  have hpair : ContinuousOn (fun x : ComplexSpace (n + k) =>
      (E.background (complexOrdinaryPart x), complexFreePart x))
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} :=
    hback.prodMk hfree
  have hscale := (continuous_flagScaleVector F).comp_continuousOn' hpair
  exact hscale

private theorem continuousOn_flagShiftFrom (P : FlagPresentation E) (j : ℕ) (ν : Space m) :
    ContinuousOn (fun x : ComplexSpace (n + k) => flagShiftFrom E j ν x)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
  have hscales : ∀ l : Fin m, ContinuousOn (fun x : ComplexSpace (n + k) => flagScales E x l)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    intro l
    exact (continuous_apply l).comp_continuousOn' (continuousOn_flagScales P)
  have hsum : ContinuousOn (fun x : ComplexSpace (n + k) =>
      ∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    refine continuousOn_finsetSum Finset.univ (fun l _ => ?_)
    by_cases hj : j ≤ l.val
    · have heq : (fun x => if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
          (fun x => (ν l : ℂ) * flagScales E x l) := by
        funext x
        simp [hj]
      rw [heq]
      exact continuousOn_const.mul (hscales l)
    · have heq : (fun x => if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0) =
          (fun _ => 0) := by
        funext x
        simp [hj]
      rw [heq]
      exact continuousOn_const
  have hneg : ContinuousOn (fun x : ComplexSpace (n + k) =>
      -∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := hsum.neg
  change ContinuousOn (fun x => Complex.exp
    (-∑ l : Fin m, if j ≤ l.val then (ν l : ℂ) * flagScales E x l else 0))
    {x | complexOrdinaryPart x ∈ P.ordinaryDomain}
  exact hneg.cexp

private theorem continuousOn_argument (P : FlagPresentation E) (t : Fin P.count) :
    ContinuousOn (fun x : ComplexSpace (n + k) => P.argument t x)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
  have hshift := continuousOn_flagShiftFrom P 0 (P.exponent t)
  have hfactor : ContinuousOn (fun x : ComplexSpace (n + k) => P.factor t (complexOrdinaryPart x))
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    refine ContinuousOn.comp' (P.factor_analytic t).continuousOn
      continuous_complexOrdinaryPart.continuousOn (fun x hx => hx)
  change ContinuousOn (fun x => flagShiftFrom E 0 (P.exponent t) x * P.factor t (complexOrdinaryPart x))
    {x | complexOrdinaryPart x ∈ P.ordinaryDomain}
  exact hshift.mul hfactor

private theorem continuousOn_pointAt (P : FlagPresentation E) (j : ℕ) :
    ContinuousOn (fun x : ComplexSpace (n + k) => P.pointAt j x)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
  have hargs : ContinuousOn (fun x : ComplexSpace (n + k) =>
      (P.pointAt j x).1) {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    rw [continuousOn_pi]
    intro t
    by_cases hj : P.Early j t
    · have heq : (fun x : ComplexSpace (n + k) => (P.pointAt j x).1 t) = (fun _ => 0) := by
        funext x
        simp [FlagPresentation.pointAt, hj]
      rw [heq]
      exact continuousOn_const
    · have heq : (fun x : ComplexSpace (n + k) => (P.pointAt j x).1 t) =
          (fun x => P.argument t x) := by
        funext x
        simp [FlagPresentation.pointAt, hj]
      rw [heq]
      exact continuousOn_argument P t
  have hord : ContinuousOn (fun x : ComplexSpace (n + k) => (P.pointAt j x).2)
      {x | complexOrdinaryPart x ∈ P.ordinaryDomain} := by
    have heq : (fun x : ComplexSpace (n + k) => (P.pointAt j x).2) = complexOrdinaryPart := by
      funext x
      simp only [FlagPresentation.pointAt]
    rw [heq]
    exact continuous_complexOrdinaryPart.continuousOn
  have hprod : ContinuousOn (fun x : ComplexSpace (n + k) =>
      ((P.pointAt j x).1, (P.pointAt j x).2)) {x | complexOrdinaryPart x ∈ P.ordinaryDomain} :=
    hargs.prodMk hord
  have heq : (fun x : ComplexSpace (n + k) =>
      ((P.pointAt j x).1, (P.pointAt j x).2)) = (fun x => P.pointAt j x) := by
    funext x
    exact Prod.ext rfl rfl
  rwa [heq] at hprod

/-- The extraction domain of a flag presentation at every band is open. -/
theorem FlagPresentation.isOpen_extractDomain (P : FlagPresentation E) (j : ℕ) :
    IsOpen (P.extractDomain (k := k) j) := by
  let U : Set (ComplexSpace (n + k)) := {x | complexOrdinaryPart x ∈ P.ordinaryDomain}
  have hU_open : IsOpen U := P.ordinaryDomain_open.preimage continuous_complexOrdinaryPart
  have hpt : ContinuousOn (P.pointAt j) U := continuousOn_pointAt P j
  have hpre : IsOpen (U ∩ (P.pointAt j) ⁻¹' P.room) :=
    hpt.isOpen_inter_preimage hU_open P.room_open
  have heq : (U ∩ (P.pointAt j) ⁻¹' P.room) = P.extractDomain (k := k) j := rfl
  rwa [heq] at hpre

end Hilbert16.OneRateLayers
