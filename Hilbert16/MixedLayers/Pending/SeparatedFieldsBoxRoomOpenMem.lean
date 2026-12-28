import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

private theorem separated_norm_complexify_real {q : ℕ} (v : Space q) :
    ‖complexify v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm v j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify v))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify v) j

private theorem mixedComplexLayout_complexify (v : Space a) :
    mixedComplexLayout C (complexify v) = mixedDirection (C.layout v) := by
  classical
  have hdecomp : v = ∑ j : Fin a, v j • (Pi.single j 1 : Space a) := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
      (Finset.univ_sum_single v).symm
  have hlayout : C.layout v = ∑ j : Fin a, v j • C.layout (Pi.single j 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  let tail5 : Type := Space S.ordinaryDimension
  let tail4 : Type := ℝ × tail5
  let tail3 : Type := Space S.right.count × tail4
  let tail2 : Type := Space S.left.count × tail3
  let tail1 : Type := ℝ × tail2
  let afterL : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] tail1 :=
    ContinuousLinearMap.snd ℝ ℝ tail1
  let afterW : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] tail2 :=
    (ContinuousLinearMap.snd ℝ ℝ tail2).comp afterL
  let afterE : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] tail3 :=
    (ContinuousLinearMap.snd ℝ (Space S.left.count) tail3).comp afterW
  let afterD : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] tail4 :=
    (ContinuousLinearMap.snd ℝ (Space S.right.count) tail4).comp afterE
  let tL : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ tail1
  let tW : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ tail2).comp afterL
  let tE : (i : Fin S.left.count) →
      MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Space S.left.count) tail3).comp afterW)
  let tD : (i : Fin S.right.count) →
      MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Space S.right.count) tail4).comp afterE)
  let tZ : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Space S.ordinaryDimension)).comp afterD
  let tη : (i : Fin S.ordinaryDimension) →
      MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj i).comp
      ((ContinuousLinearMap.snd ℝ ℝ (Space S.ordinaryDimension)).comp afterD)
  let ctail4 : Type := ℂ × ComplexSpace S.ordinaryDimension
  let ctail3 : Type := ComplexSpace S.right.count × ctail4
  let clockOut : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] (ℂ × ℂ) :=
    ContinuousLinearMap.fst ℂ (ℂ × ℂ) (MixedCoefficientPoint S)
  let afterOutL : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] (MixedCoefficientPoint S) :=
    ContinuousLinearMap.snd ℂ (ℂ × ℂ) (MixedCoefficientPoint S)
  let afterOutW : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ctail3 :=
    (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) ctail3).comp afterOutL
  let afterOutE : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ctail4 :=
    (ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) ctail4).comp afterOutW
  let qL : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).comp clockOut
  let qW : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp clockOut
  let qE : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ComplexSpace S.left.count :=
    (ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count) ctail3).comp afterOutL
  let qD : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ComplexSpace S.right.count :=
    (ContinuousLinearMap.fst ℂ (ComplexSpace S.right.count) ctail4).comp afterOutW
  let qZ : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp afterOutE
  let qη : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp afterOutE
  have hcoord (T : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ) :
      ((T (C.layout v) : ℝ) : ℂ) =
        ∑ j, (v j : ℂ) * (T (C.layout (Pi.single j 1)) : ℂ) := by
    rw [hlayout, map_sum]
    simp only [map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  have hcomponent (Q : ((ℂ × ℂ) × MixedCoefficientPoint S) →L[ℂ] ℂ)
      (T : MixedArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ)
      (hdirQ : ∀ y, Q (mixedDirection y) = (T y : ℂ)) :
      Q (mixedDirection (C.layout v)) =
        Q (∑ j : Fin a, (v j : ℂ) • mixedDirection (C.layout (Pi.single j 1))) := by
    calc
      Q (mixedDirection (C.layout v)) = (T (C.layout v) : ℂ) := hdirQ _
      _ = ∑ j, (v j : ℂ) * (T (C.layout (Pi.single j 1)) : ℂ) := hcoord T
      _ = Q (∑ j : Fin a, (v j : ℂ) • mixedDirection (C.layout (Pi.single j 1)) ) := by
        rw [map_sum]
        simp only [map_smul, smul_eq_mul, hdirQ]
  have hdir : mixedDirection (C.layout v) =
      ∑ j : Fin a, (v j : ℂ) • mixedDirection (C.layout (Pi.single j 1)) := by
    apply Prod.ext
    · apply Prod.ext
      · change qL (mixedDirection (C.layout v)) =
          qL (∑ j : Fin a, (v j : ℂ) • mixedDirection (C.layout (Pi.single j 1)))
        exact hcomponent qL tL (by intro y; simp [mixedDirection, qL, clockOut, tL])
      · change qW (mixedDirection (C.layout v)) =
          qW (∑ j : Fin a, (v j : ℂ) • mixedDirection (C.layout (Pi.single j 1)))
        exact hcomponent qW tW
          (by intro y; simp [mixedDirection, qW, clockOut, tW, afterL, tail1, tail2])
    · apply Prod.ext
      · ext i
        change ((ContinuousLinearMap.proj i).comp qE) (mixedDirection (C.layout v)) =
          ((ContinuousLinearMap.proj i).comp qE)
            (∑ j : Fin a, (v j : ℂ) • mixedDirection (C.layout (Pi.single j 1)))
        exact hcomponent ((ContinuousLinearMap.proj i).comp qE) (tE i)
          (by intro y; simp [mixedDirection, complexify, qE, afterOutL, tE, afterW,
            afterL, tail1, tail2, tail3, ctail3, Pi.smul_apply, smul_eq_mul])
      · apply Prod.ext
        · ext i
          change ((ContinuousLinearMap.proj i).comp qD) (mixedDirection (C.layout v)) =
            ((ContinuousLinearMap.proj i).comp qD)
              (∑ j : Fin a, (v j : ℂ) • mixedDirection (C.layout (Pi.single j 1)))
          exact hcomponent ((ContinuousLinearMap.proj i).comp qD) (tD i)
            (by intro y; simp [mixedDirection, complexify, qD, afterOutE, afterOutW,
              afterOutL, tD, afterD, afterE, afterW, afterL, tail1, tail2, tail3, tail4,
              ctail3, ctail4, Pi.smul_apply, smul_eq_mul])
        · apply Prod.ext
          · change qZ (mixedDirection (C.layout v)) =
              qZ (∑ j : Fin a, (v j : ℂ) • mixedDirection (C.layout (Pi.single j 1)))
            exact hcomponent qZ tZ
              (by intro y; simp [mixedDirection, qZ, afterOutE, afterOutW, afterOutL, tZ,
                afterD, afterE, afterW, afterL, tail1, tail2, tail3, tail4, ctail3, ctail4])
          · ext i
            change ((ContinuousLinearMap.proj i).comp qη) (mixedDirection (C.layout v)) =
              ((ContinuousLinearMap.proj i).comp qη)
                (∑ j : Fin a, (v j : ℂ) • mixedDirection (C.layout (Pi.single j 1)))
            exact hcomponent ((ContinuousLinearMap.proj i).comp qη) (tη i)
              (by intro y; simp [mixedDirection, complexify, qη, afterOutE, afterOutW,
                afterOutL, tη, afterD, afterE, afterW, afterL, tail1, tail2, tail3, tail4,
                ctail3, ctail4, Pi.smul_apply, smul_eq_mul])
  unfold mixedComplexLayout
  change (∑ j : Fin a, (v j : ℂ) • mixedDirection (C.layout (Pi.single j 1))) =
    mixedDirection (C.layout v)
  rw [← hdir]

/- Proof sketch. As `mixedBoxRoom_open_mem` (Pending/MixedPlanFacts.lean), without the detuning condition. -/
theorem boxRoom_open_mem (hC : (mixedTreeSize G).Compatible C) : IsOpen X.boxRoom ∧ (fun j => (b j : ℂ)) ∈ X.boxRoom := by
  constructor
  · let U := (X.baseData.restrict X.radius X.radius_pos).ordinaryDomain ∩
      Metric.ball (fun j => (b j : ℂ)) X.radius
    have hOrd : IsOpen (X.baseData.restrict X.radius X.radius_pos).ordinaryDomain := by
      unfold MixedChartData.ordinaryDomain
      exact (((X.baseExtension.restrict X.radius X.radius_pos).domain_open.inter
        ((X.baseData.restrict X.radius X.radius_pos).clock 0).domain_open).inter
        ((X.baseData.restrict X.radius X.radius_pos).clock 1).domain_open).inter
        (isOpen_iInter_of_finite fun j =>
          ((X.baseData.restrict X.radius X.radius_pos).bounded j).domain_open)
    have hU : IsOpen U := hOrd.inter Metric.isOpen_ball
    have hbounded (j : Fin a) :
        ContinuousOn (X.baseData.bounded j).value U := by
      refine ((X.baseData.bounded j).analytic.continuousOn).mono ?_
      intro w hw
      have hdom := (MixedChartData.mem_restrict_ordinaryDomain X.baseData X.radius
        X.radius_pos).mp hw.1
      have hbase := hdom.1
      unfold MixedChartData.ordinaryDomain at hbase
      simp only [Set.mem_inter_iff] at hbase
      exact Set.mem_iInter.mp hbase.2 j
    have hlayout : ContinuousOn
        (fun w => mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)) U := by
      unfold mixedComplexLayout
      refine continuousOn_finsetSum Finset.univ fun j _ => ?_
      exact (hbounded j).smul (continuousOn_const : ContinuousOn
        (fun _ : ComplexSpace n => mixedDirection (C.layout (Pi.single j 1))) U)
    have hcoeff : ContinuousOn
        (fun w => (mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)).2) U :=
      continuous_snd.comp_continuousOn hlayout
    have hbox : IsOpen (mixedCoefficientBox S (mixedTreeSize G).amplitude
        (mixedTreeSize G).inputRadius (mixedTreeSize G).parameterRadius) := by
      have h₁ : Continuous fun z : MixedCoefficientPoint S => z.1 := continuous_fst
      have h₂ : Continuous fun z : MixedCoefficientPoint S => z.2.1 :=
        continuous_fst.comp continuous_snd
      have h₃ : Continuous fun z : MixedCoefficientPoint S => z.2.2.1 :=
        continuous_fst.comp (continuous_snd.comp continuous_snd)
      have h₄ : Continuous fun z : MixedCoefficientPoint S => z.2.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_snd)
      have h₃' : Continuous fun z : MixedCoefficientPoint S =>
          z.2.2.1 - (S.stateCenter : ℂ) := h₃.sub continuous_const
      have h₄' : Continuous fun z : MixedCoefficientPoint S =>
          z.2.2.2 - complexify S.parameterCenter := h₄.sub continuous_const
      unfold mixedCoefficientBox
      exact (isOpen_lt (continuous_norm.comp h₁) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp h₂) continuous_const).inter
          ((isOpen_lt (continuous_norm.comp h₃') continuous_const).inter
            (isOpen_lt (continuous_norm.comp h₄') continuous_const)))
    change IsOpen (U ∩ {w | (mixedComplexLayout C
      (fun j => (X.baseData.bounded j).value w)).2 ∈
        mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius
          (mixedTreeSize G).parameterRadius})
    exact hcoeff.isOpen_inter_preimage hU hbox
  · change (fun j => (b j : ℂ)) ∈
      (((X.baseData.restrict X.radius X.radius_pos).ordinaryDomain ∩
        Metric.ball (fun j => (b j : ℂ)) X.radius) ∩
        {w | (mixedComplexLayout C (fun j => (X.baseData.bounded j).value w)).2 ∈
          mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius
            (mixedTreeSize G).parameterRadius})
    have hbbase : b ∈ Metric.ball b X.baseExtension.radius :=
      Metric.mem_ball_self X.baseExtension.radius_positive
    have hbordinary : (fun j => (b j : ℂ)) ∈ X.baseData.ordinaryDomain := by
      simp only [MixedChartData.ordinaryDomain, Set.mem_inter_iff, Set.mem_iInter]
      refine ⟨⟨⟨X.baseExtension.ball_domain b hbbase,
        (X.baseData.clock 0).ball_domain b hbbase⟩,
        (X.baseData.clock 1).ball_domain b hbbase⟩, ?_⟩
      intro j
      exact (X.baseData.bounded j).ball_domain b hbbase
    have hbrestrict : (fun j => (b j : ℂ)) ∈
        (X.baseData.restrict X.radius X.radius_pos).ordinaryDomain := by
      apply (MixedChartData.mem_restrict_ordinaryDomain X.baseData X.radius X.radius_pos).2
      exact ⟨hbordinary, Metric.mem_ball_self X.radius_pos⟩
    refine ⟨⟨hbrestrict, Metric.mem_ball_self X.radius_pos⟩, ?_⟩
    have hbcomplex : (fun j => (b j : ℂ)) = complexify b := rfl
    have hbvalues :
        (fun j => (X.baseData.bounded j).value (complexify b)) =
          complexify (A.boundedArguments b) := by
      funext j
      rw [(X.baseData.bounded j).real_agreement b hbbase]
      rfl
    let s : Space k := fun j => D.reference 0 (Fin.natAdd n j)
    let x : Space (n + k) := Fin.append b s
    have hx : x ∈ D.domain := by
      simp [RealFlagCoordinates.domain, x, s, D.ordinary_contains, D.reference_free]
    have hordinary : (fun j => x (Fin.castAdd k j)) = b := by
      funext j
      simp [x, Fin.append]
    have hadmitted := A.admitted x hx
    have hCadm := (C.admitted (A.arguments x)).mp hadmitted
    let e : Space S.left.count := (C.layout (A.arguments x)).2.2.1
    let d : Space S.right.count := (C.layout (A.arguments x)).2.2.2.1
    let z : ℝ := (C.layout (A.arguments x)).2.2.2.2.1
    let η : Space S.ordinaryDimension := (C.layout (A.arguments x)).2.2.2.2.2
    rcases hCadm with ⟨_, _, _, _, _, _, _, he, hd, hz, hη⟩
    change ‖e‖ < C.amplitude at he
    change ‖d‖ < C.amplitude at hd
    change |z - S.stateCenter| < C.inputRadius at hz
    change ‖η - S.parameterCenter‖ < C.parameterSlack at hη
    have hwithout : (PrimitiveCertificate.mixed S C).withoutClocks (A.arguments x) =
        C.layout.symm (0, 0, e, d, z, η) := by
      simp [PrimitiveCertificate.withoutClocks, e, d, z, η]
    have hbounded₀ := A.bounded_identity x hx
    rw [hordinary] at hbounded₀
    have hbounded : A.boundedArguments b = C.layout.symm (0, 0, e, d, z, η) := by
      exact hbounded₀.symm.trans hwithout
    have hpoint : (mixedComplexLayout C (fun j => (X.baseData.bounded j).value
        (fun j => (b j : ℂ)))).2 =
        (complexify e, complexify d, (z : ℂ), complexify η) := by
      rw [hbcomplex, hbvalues, mixedComplexLayout_complexify, hbounded]
      simp [mixedDirection, LinearEquiv.apply_symm_apply]
    change (mixedComplexLayout C (fun j => (X.baseData.bounded j).value
      (fun j => (b j : ℂ)))).2 ∈
        mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius
          (mixedTreeSize G).parameterRadius
    rw [hpoint]
    simp only [mixedCoefficientBox, Set.mem_setOf_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [separated_norm_complexify_real]
      exact he.trans_le hC.1
    · rw [separated_norm_complexify_real]
      exact hd.trans_le hC.1
    · have hz' : ‖(z : ℂ) - (S.stateCenter : ℂ)‖ = |z - S.stateCenter| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hz']
      exact hz.trans_le hC.2.1
    · have hη' : complexify η - complexify S.parameterCenter =
          complexify (η - S.parameterCenter) := by
        funext j
        simp [complexify]
      rw [hη', separated_norm_complexify_real]
      exact hη.trans_le hC.2.2

end MixedSeparatedChart

end Hilbert16.MixedLayers
