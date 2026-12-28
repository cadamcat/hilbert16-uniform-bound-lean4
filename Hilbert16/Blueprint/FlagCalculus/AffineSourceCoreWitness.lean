import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.AffineSourceCoreGoal
import Hilbert16.Blueprint.FlagCalculus.ImplicitTailLibrary
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.PathEstimateWitness
import Hilbert16.Blueprint.FlagCalculus.TailAtlasWitness
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-! # A literal affine source on a single free scale -/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

private abbrev affineOrdinaryIndex : Fin 2 := Fin.castAdd 1 (0 : Fin 1)

private abbrev affineFreeIndex : Fin 2 := Fin.natAdd 1 (0 : Fin 1)

private def affineRawFunction (α : PacketLabel 1) : LiftedFunction Unit 2 where
  Representative := Unit
  tag := fun _ => ()
  domain := fun _ => univ
  domain_open := fun _ => isOpen_univ
  value := fun _ x => if α.2 = 0 then x affineOrdinaryIndex else 0
  smooth := by
    intro _
    by_cases h : α.2 = 0
    · simpa only [if_pos h] using
        (contDiff_apply ℝ ℂ affineOrdinaryIndex).contDiffOn
    · simp only [h, if_false]
      exact contDiffOn_const
  overlap := by
    intro r s h x hx
    rfl

private def affineLogarithm : LiftedFunction Unit 2 where
  Representative := Unit
  tag := fun _ => ()
  domain := fun _ => {x | x affineFreeIndex ∈ Complex.slitPlane}
  domain_open := fun _ => Complex.isOpen_slitPlane.preimage (continuous_apply affineFreeIndex)
  value := fun _ x => Complex.log (x affineFreeIndex)
  smooth := by
    intro _
    let p : ComplexSpace 2 →L[ℂ] ℂ := ContinuousLinearMap.proj affineFreeIndex
    have hp : AnalyticOnNhd ℂ (fun x : ComplexSpace 2 => x affineFreeIndex)
        {x | x affineFreeIndex ∈ Complex.slitPlane} := by
      intro x hx
      exact p.analyticAt x
    have hlog : AnalyticOnNhd ℂ (fun x : ComplexSpace 2 => Complex.log (x affineFreeIndex))
        {x | x affineFreeIndex ∈ Complex.slitPlane} :=
      hp.clog (by intro x hx; exact hx)
    exact (hlog.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  overlap := by
    intro r s h x hx
    rfl

private def zeroLiftedFunction : LiftedFunction Unit 2 where
  Representative := Unit
  tag := fun _ => ()
  domain := fun _ => univ
  domain_open := fun _ => isOpen_univ
  value := fun _ _ => 0
  smooth := fun _ => contDiffOn_const
  overlap := by
    intro r s h x hx
    rfl

private def affineCoefficientGerm : ComplexOrdinaryGerm (0 : Space 1) :=
  ComplexOrdinaryGerm.ofFun (fun t : Space 1 => (t 0 : ℂ))
    (((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp
      ((ContinuousLinearMap.proj (0 : Fin 1) : Space 1 →L[ℝ] ℝ).analyticAt _))

private def affineCoefficientArray : Retest.CoefficientArray 1
    (ComplexOrdinaryGerm (0 : Space 1)) := by
  classical
  exact {
    coeff := fun ν => if ν = 0 then affineCoefficientGerm else 0
    prefixLeftFinite := by
      apply Retest.PrefixLeftFinite.of_finite
      refine (Set.finite_singleton (0 : Retest.FlagExponent 1)).subset ?_
      intro ν hν
      change ν = 0
      by_contra hn
      change (if ν = 0 then affineCoefficientGerm else 0) ≠ 0 at hν
      exact hν (by simp only [hn, ite_false]) }

private theorem affineExponentCoordinates_zero :
    exponentCoordinates 1 (0 : Retest.FlagExponent 1) = 0 := by
  simpa only [exponentOfCoordinates_zero] using
    exponentCoordinates_ofCoordinates 1 (0 : Space 1)

private theorem affineExponentOfCoordinates_eq_zero (ν : Space 1) :
    exponentOfCoordinates 1 ν = 0 ↔ ν = 0 := by
  constructor
  · intro h
    have hcoords := congrArg (exponentCoordinates 1) h
    simpa only [exponentCoordinates_ofCoordinates, affineExponentCoordinates_zero] using hcoords
  · rintro rfl
    exact exponentOfCoordinates_zero 1

private def affinePacketTree : PacketTree 1 1 (0 : Space 1) where
  children := fun _ _ _ => {0}
  children_left_finite := by
    intro sign j α M
    exact (Set.finite_singleton 0).subset (Set.inter_subset_left)
  array := fun _ => affineCoefficientArray
  absent_leaf := by
    intro sign ν j hnot
    have hνj : ν j ≠ 0 := by
      simpa only [Set.mem_singleton_iff] using hnot
    have hν : ν ≠ 0 := by
      intro h
      apply hνj
      simpa [h]
    have hcoord : exponentOfCoordinates 1 ν ≠ 0 :=
      fun h => hν ((affineExponentOfCoordinates_eq_zero ν).mp h)
    change (if exponentOfCoordinates 1 ν = 0 then affineCoefficientGerm else 0) = 0
    simp only [hcoord, ite_false]

private def zeroPacketTree : PacketTree 1 1 (0 : Space 1) where
  children := fun _ _ _ => ∅
  children_left_finite := by intros; exact Set.finite_empty.subset Set.inter_subset_left
  array := fun _ => {
    coeff := fun _ => 0
    prefixLeftFinite := by
      apply Retest.PrefixLeftFinite.of_finite
      simpa [Function.support] using
        (Set.finite_empty : (∅ : Set (Retest.FlagExponent 1)).Finite) }
  absent_leaf := by intros; rfl

private def zeroCoefficient (_sign : Bool) (_ν : Space 1) :
    OrdinaryCoefficient 1 (0 : Space 1) 0 where
  domain := univ
  domain_open := isOpen_univ
  contains_germ := mem_univ _
  value := fun _ => 0
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

private def zeroPacketAtlas : PacketAtlas Unit singleFreeSignature 1 (0 : Space 1) where
  tree := zeroPacketTree
  raw := fun _ _ => zeroLiftedFunction
  raw_independent := by
    intro sign α r x y hx hy hordinary hfree
    rfl
  central := zeroLiftedFunction
  central_holomorphic := by intros; exact analyticOnNhd_const
  root_coverage := by
    intro sign r x hx
    exact ⟨⟨(), mem_univ _, rfl⟩⟩
  root_identity := by intros; rfl
  coefficient := fun _ _ => zeroCoefficient true 0
  terminal_identity := by intros; rfl
  absent_raw := by intros; rfl

private theorem zeroPacketAtlas_asLaterTail :
    zeroPacketAtlas.asLaterTail =
      zeroLaterTailAtlas Unit singleFreeSignature 1 (0 : Space 1) 0 := by
  rfl

private theorem affineOrdinaryAnalytic :
    AnalyticOnNhd ℝ (fun x : Space 2 => ((x affineOrdinaryIndex : ℝ) : ℂ)) univ := by
  intro x hx
  exact ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ).analyticAt _).comp
    ((ContinuousLinearMap.proj affineOrdinaryIndex : Space 2 →L[ℝ] ℝ).analyticAt _)

private theorem affineScaleAnalytic :
    AnalyticOnNhd ℝ (fun x : Space 2 => fun _ : Fin 1 => x affineFreeIndex) univ := by
  intro x hx
  let L : Space 2 →L[ℝ] Space 1 :=
    ContinuousLinearMap.pi fun _ =>
      (ContinuousLinearMap.proj affineFreeIndex : Space 2 →L[ℝ] ℝ)
  exact L.analyticAt x

private def affinePacketCore : PacketCore Unit singleFreeSignature 1 (0 : Space 1) where
  toPacketAtlas := {
    tree := affinePacketTree
    raw := fun _ α => affineRawFunction α
    raw_independent := by
      intro sign α r x y hx hy hordinary hfree
      dsimp [affineRawFunction]
      by_cases hα : α.2 = 0
      · simp only [hα, if_pos]
        exact hordinary 0
      · simp only [hα, if_false]
    central := affineRawFunction (PacketLabel.root 1)
    central_holomorphic := by
      intro r x hx
      exact ((ContinuousLinearMap.proj affineOrdinaryIndex : ComplexSpace 2 →L[ℂ] ℂ)
        |>.analyticAt x)
    root_coverage := by
      intro sign r x hx
      exact ⟨⟨(), mem_univ _, rfl⟩⟩
    root_identity := by intros; rfl
    coefficient := by
      intro sign ν
      refine {
        domain := univ
        domain_open := isOpen_univ
        contains_germ := mem_univ _
        value := fun t => if ν = 0 then (t 0 : ℂ) else 0
        analytic := by
          intro t ht
          by_cases hν : ν = 0
          · subst ν
            have hcoord : AnalyticAt ℂ (fun y : ComplexSpace 1 => y 0) t := by
              exact ((ContinuousLinearMap.proj (0 : Fin 1) :
                ComplexSpace 1 →L[ℂ] ℂ).analyticAt t)
            have hinst : (RCLike.innerProductSpace.toNormedSpace : NormedSpace ℂ ℂ) =
                NormedField.toNormedSpace := by
              ext a b
              rfl
            rw [hinst] at hcoord
            simpa only [if_pos (show True from trivial)] using hcoord
          · simpa only [if_neg hν] using
              (analyticAt_const : AnalyticAt ℂ (fun _ : ComplexSpace 1 => (0 : ℂ)) t)
        coefficient_germ := by
          by_cases hν : ν = 0
          · subst ν
            simp [affinePacketTree, affineCoefficientArray, exponentOfCoordinates_zero]
            rfl
          · have hexp : exponentOfCoordinates 1 ν ≠ 0 :=
              fun h => hν ((affineExponentOfCoordinates_eq_zero ν).mp h)
            simp [hν, hexp, affinePacketTree, affineCoefficientArray]
            rfl
            }
    terminal_identity := by
      intro sign ν r x hx hordinary
      change (if ν = 0 then x affineOrdinaryIndex else 0) =
        (if ν = 0 then x affineOrdinaryIndex else 0)
      rfl
    absent_raw := by
      intro sign j α a hnot r x hx
      have ha : a ≠ 0 := by simpa only [affinePacketTree, Set.mem_singleton_iff] using hnot
      have hsnoc : (Fin.snoc α a : Space (j.val + 1)) ≠ 0 := by
        intro h
        have hlast := congrFun h (Fin.last j.val)
        apply ha
        simpa using hlast
      simp [affineRawFunction, PacketLabel.child, hsnoc]
  }
  PrimitiveLift := PUnit
  primitiveLift := fun _ => PUnit.unit
  backgroundAtlas := fun _ => zeroPacketAtlas
  background_positive := by
    intro l sign ν hν
    rfl
  background_nonnegative_children := by
    intro l sign j a ha
    simp [zeroPacketAtlas, zeroPacketTree] at ha
  background := fun _ _ _ => zeroLiftedFunction
  background_raw_identity := by intros; rfl
  background_independent := by
    intro sign j l r x y hx hy hordinary hfree
    rfl
  logarithm := fun _ _ _ => affineLogarithm
  flag_identity := by
    intro sign j lift x L B
    constructor
    · intro l
      have hl : l = 0 := Subsingleton.elim _ _
      subst l
      have hmem : x affineFreeIndex ∈ Complex.slitPlane := (L 0).contains
      have hfreeNode : singleFreeSignature.freeNode 0 = 0 := by
        simp [singleFreeSignature]
      rw [hfreeNode]
      change Complex.exp (Complex.log (x affineFreeIndex)) = x affineFreeIndex
      exact Complex.exp_log (Complex.slitPlane_ne_zero hmem)
    · intro i hfree
      exact (hfree ⟨i, by simp [singleFreeSignature]⟩).elim
  firstBand := 0
  firstBand_zero := rfl
  realDomain := {x | 0 < x affineFreeIndex}
  realDomain_open := isOpen_lt continuous_const (continuous_apply affineFreeIndex)
  ordinaryDomain := univ
  ordinaryDomain_open := isOpen_univ
  ordinary_contains := mem_univ _
  freeDomain := {x | 0 < x 0}
  freeDomain_open := isOpen_lt continuous_const (continuous_apply 0)
  real_domain_product := by
    intro x
    simp [affineFreeIndex]
  realLift := fun _ => ()
  realLift_locally_fixed := by
    intro x hx
    exact ⟨{y | 0 < y affineFreeIndex}, isOpen_lt continuous_const
      (continuous_apply affineFreeIndex), hx, fun y hy => ⟨hy, rfl⟩⟩
  realCentral := by
    intro x hx
    exact ⟨(), mem_univ _, rfl⟩
  realRawRoot := by
    intro sign x hx
    exact ⟨⟨(), mem_univ _, rfl⟩⟩
  realFunction := fun x => (x affineOrdinaryIndex : ℂ)
  realFunction_analytic := affineOrdinaryAnalytic.mono (subset_univ _)
  realFunction_identity := by intros; rfl
  realLogarithm := by
    intro x hx i
    refine ⟨(), ?_, rfl⟩
    have hpos : 0 < x affineFreeIndex := hx
    change (x affineFreeIndex : ℂ) ∈ Complex.slitPlane
    rw [Complex.mem_slitPlane_iff]
    simpa using hpos
  realBackground := by
    intro x hx i
    exact ⟨(), mem_univ _, rfl⟩
  realScaleFunction := fun x => fun _ => x affineFreeIndex
  realScale_analytic := affineScaleAnalytic.mono (subset_univ _)
  realScale_identity := by
    intro x hx i
    have hpos : 0 < x affineFreeIndex := hx
    change x affineFreeIndex = Real.exp (Complex.log (x affineFreeIndex : ℂ)).re
    rw [← Complex.ofReal_log hpos.le]
    simp only [Complex.ofReal_re]
    rw [Real.exp_log hpos]
  realBackgroundFunction := fun _ => fun _ => 0
  realBackground_analytic := by
    intro x hx
    exact analyticAt_const
  realBackground_identity := by intros; rfl
  real_logarithm_values := by
    intro x hx i
    have hpos : 0 < x affineFreeIndex := hx
    change (Complex.log (x affineFreeIndex : ℂ)).im = 0
    rw [← Complex.ofReal_log hpos.le]
    simp
  real_background_values := by intros; rfl
  real_background_bounded := by
    refine ⟨1, by norm_num, ?_⟩
    intro x hx i
    change ‖(0 : ℂ)‖ ≤ 1
    norm_num
  Cutoff := PEmpty
  cutoff := PEmpty.elim
  cutoff_real := by intro c; cases c

theorem affine_source_core_proof : AffineSourceCoreStatement := by
  let C := affinePacketCore
  let A : PacketRegimeWitness C := {
    point := fun q => Fin.append (0 : Space 1)
      (fun _ : Fin 1 => Real.exp (Real.exp ((q : ℝ) + 3)))
    admissible := by
      intro q
      change 0 < Real.exp (Real.exp ((q : ℝ) + 3))
      positivity
    ordinary_converges := by
      convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Space 1)) atTop
        (𝓝 (0 : Space 1))) using 1
      funext q j
      have hj : j = 0 := Subsingleton.elim _ _
      subst j
      rfl
    flag := singleFreeSequence
    flag_saturated := singleFreeSequence_saturated
    flag_scale := by
      intro q i
      have hpos : 0 < Real.exp (Real.exp ((q : ℝ) + 3)) := by positivity
      change Real.exp (Real.exp ((q : ℝ) + 3)) =
        Real.exp (Complex.log (Real.exp (Real.exp ((q : ℝ) + 3)) : ℂ)).re
      rw [← Complex.ofReal_log hpos.le]
      simp only [Complex.ofReal_re]
      rw [Real.exp_log hpos]
    flag_background := by intros; rfl
  }
  refine ⟨C, A, ?_⟩
  exact ⟨rfl, rfl, rfl, (by change IsEmpty PEmpty; exact inferInstance),
    (fun x => rfl), (fun sign ν => rfl),
    (fun sign ν => ⟨rfl, fun t => rfl⟩),
    (fun sign α x => ⟨⟨(), mem_univ _, rfl⟩⟩),
    (fun sign α r x hx => rfl),
    (fun l => zeroPacketAtlas_asLaterTail),
    (fun sign j l x hx => ⟨⟨(), hx, rfl⟩⟩),
    (fun sign j l r x hx => rfl),
    (fun q => rfl), rfl⟩

#print axioms affine_source_core_proof

end Hilbert16.Blueprint
