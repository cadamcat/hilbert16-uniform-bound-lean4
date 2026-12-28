import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.Tools.RetestChart
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.OneRateLayers.Pending.FlagBackgroundGerm
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # The inserted backgrounds on the refined frame

Each new dependent background is an ordinary germ on the actual
constructed core, supported at exponent zero in both signs.
Source: `02-flags.tex:120–130,159–188`, `04-calculus.tex:1121–1133`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Refinement

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.OneRateLayers Hilbert16.FlagSequences
open scoped Topology

variable {Tag T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
  {S : FlagSaturation (packetOrdinaryFlag P.core A)}
  {D : RealFlagCoordinates S.signature S.ordinaryCount S.flag.ordinaryLimit}
  {K : PacketCore T S.signature S.ordinaryCount S.flag.ordinaryLimit}

private theorem background_analytic_at (i : Fin S.scaleCount) :
    AnalyticAt ℝ (fun t => D.background t i) S.flag.ordinaryLimit :=
  ((ContinuousLinearMap.proj i : Space S.scaleCount →L[ℝ] ℝ).analyticAt _).comp
    (D.background_analytic _ D.ordinary_contains)

private theorem ordinaryGermAt_background (i : Fin S.scaleCount) :
    ordinaryGermAt S.flag.ordinaryLimit (fun t => (D.background t i : ℂ)) =
      realCoefficientGerm (fun t => D.background t i) (background_analytic_at (D := D) i) := by
  have h : AnalyticAt ℝ (fun t => (D.background t i : ℂ)) S.flag.ordinaryLimit :=
    (Complex.ofRealCLM.analyticAt _).comp (background_analytic_at (D := D) i)
  unfold ordinaryGermAt realCoefficientGerm
  rw [dite_eq_left h]

/-- Every added dependent background is read from the same analytic chart
as the scalar. Its terminal array is the frame's constant array. -/
theorem added_of_chart_frame (frame : RootFrame D K)
    (backgrounds : ∀ i, i ∉ range S.oldNode → i ∉ range S.signature.freeNode →
      ∀ t ∈ D.ordinaryDomain, ∀ y ∈ S.flag.chart,
        (fun j => y (Fin.castAdd S.scaleCount j)) = t →
        S.flag.backgroundValue i y = D.background t i)
    (read : ∀ x ∈ K.realDomain,
      K.realBackgroundFunction x = D.background (packetOrdinaryInput x)) :
    Added S K := by
  obtain ⟨tag,E,reg,_,same,_⟩ := frame
  subst T
  have atlas := eq_of_heq same
  intro i inserted dependent
  let g := fun t => D.background t i
  have hg := background_analytic_at (D := D) i
  refine ⟨g,hg,D.ordinaryDomain,D.ordinary_open,D.ordinary_contains,?_,?_,?_⟩
  · intro y hy room
    exact backgrounds i inserted dependent _ room y hy rfl
  · intro x hx
    exact congrFun (read x hx) i
  · intro sign ν
    rw [atlas]
    change (Retest.CoefficientArray.constantHom S.scaleCount _
      (ordinaryGermAt S.flag.ordinaryLimit (fun t => (D.background t i : ℂ)))).coeff ν = _
    rw [ordinaryGermAt_background,Retest.CoefficientArray.coeff_constantHom]

/-- Retained background packets are constant-exponent arrays whose
ordinary coefficients agree after pullback. -/
theorem terminal_background_of_frames {C : RealFlagCoordinates F n b}
    (before : RootFrame C P.core) (after : RootFrame D K)
    (base : ordinary S S.flag.ordinaryLimit = b)
    (backgrounds : ∀ t i, D.background t (S.oldNode i) = C.background (ordinary S t) i)
    (i : Fin m) :
    Terminal S (P.core.backgroundAtlas i) (K.backgroundAtlas (S.oldNode i)) := by
  classical
  obtain ⟨oldTag,E₀,reg₀,_,oldAtlas,_⟩ := before
  obtain ⟨newTag,E₁,reg₁,_,newAtlas,_⟩ := after
  subst Tag
  subst T
  rw [eq_of_heq oldAtlas,eq_of_heq newAtlas]
  let g : Space n → ℂ := fun t => (C.background t i : ℂ)
  let g' : Space S.ordinaryCount → ℂ := fun t => (D.background t (S.oldNode i) : ℂ)
  let c := ordinaryGermAt b g
  let c' := ordinaryGermAt S.flag.ordinaryLimit g'
  have oldCoeff (sign : Bool) (γ : Space m) :
      ((flagFrameBackgroundAtlas E₀ reg₀ i).tree.array sign).coeff (exponentOfCoordinates m γ) =
        if γ = 0 then c else 0 := reg₀.constant_coefficient _ _
  have newCoeff (sign : Bool) (γ : Space S.scaleCount) :
      ((flagFrameBackgroundAtlas E₁ reg₁ (S.oldNode i)).tree.array sign).coeff
        (exponentOfCoordinates S.scaleCount γ) = if γ = 0 then c' else 0 :=
    reg₁.constant_coefficient _ _
  have tend : Tendsto (ordinary S) (𝓝 S.flag.ordinaryLimit) (𝓝 b) := by
    simpa only [base] using (ordinary S).continuous.tendsto S.flag.ordinaryLimit
  have oldAn : AnalyticAt ℝ g b :=
    (Complex.ofRealCLM.analyticAt _).comp
      (((ContinuousLinearMap.proj i : Space m →L[ℝ] ℝ).analyticAt _).comp
        (C.background_analytic _ C.ordinary_contains))
  have newAn : AnalyticAt ℝ g' S.flag.ordinaryLimit :=
    (Complex.ofRealCLM.analyticAt _).comp (background_analytic_at (D := D) (S.oldNode i))
  have kept : (c' : Germ (𝓝 S.flag.ordinaryLimit) ℂ) =
      ((Quotient.out (c : Germ (𝓝 b) ℂ) ∘ ordinary S) : Germ (𝓝 S.flag.ordinaryLimit) ℂ) := by
    have hg : (g : Germ (𝓝 b) ℂ) = (c : Germ (𝓝 b) ℂ) := by
      simp only [c,ordinaryGermAt,dite_eq_left oldAn]
      rfl
    have hg' : (g' : Germ (𝓝 S.flag.ordinaryLimit) ℂ) = (c' : Germ (𝓝 S.flag.ordinaryLimit) ℂ) := by
      simp only [c',ordinaryGermAt,dite_eq_left newAn]
      rfl
    have agree := (Germ.coe_eq.mp (hg.trans (Quotient.out_eq _).symm)).comp_tendsto tend
    rw [← hg']
    apply Germ.coe_eq.mpr
    filter_upwards [agree] with t ht
    simpa only [g,g',Function.comp_apply,backgrounds t i] using ht
  have zeroGerm : (0 : Germ (𝓝 S.flag.ordinaryLimit) ℂ) =
      ((Quotient.out (0 : Germ (𝓝 b) ℂ) ∘ ordinary S) : Germ (𝓝 S.flag.ordinaryLimit) ℂ) := by
    apply Germ.coe_eq.mpr
    exact (Germ.coe_eq.mp (Quotient.out_eq (0 : Germ (𝓝 b) ℂ)).symm).comp_tendsto tend
  constructor
  · intro sign γ
    have extendZero : extendScaleCoefficient S.oldNode γ = 0 ↔ γ = 0 := by
      constructor
      · intro h
        funext j
        simpa only [extendScaleCoefficient_old,Pi.zero_apply] using congrFun h (S.oldNode j)
      · rintro rfl
        funext j
        by_cases hit : j ∈ range S.oldNode
        · obtain ⟨l,rfl⟩ := hit
          simp only [extendScaleCoefficient_old,Pi.zero_apply]
        · rw [extendScaleCoefficient_new _ _ _ hit]
          rfl
    simp only [oldCoeff,newCoeff,extendZero]
    split_ifs
    · exact kept
    · exact zeroGerm
  · intro sign ν j inserted nonzero
    rw [newCoeff,ite_eq_right (fun h => nonzero (congrFun h j))]

#print axioms added_of_chart_frame
#print axioms terminal_background_of_frames

end Hilbert16.CleanRoom.Refinement
