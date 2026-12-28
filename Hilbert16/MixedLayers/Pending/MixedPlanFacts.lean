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
import Hilbert16.MixedLayers.ComparableDispersal
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.ComparableRaw
import Hilbert16.MixedLayers.ComplexRecipe
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The box room of a comparable mixed chart
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

private theorem mixedBoxRoom_norm_complexify {q : ℕ} (v : Space q) :
    ‖complexify v‖ = ‖v‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm v j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify v))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify v) j

private theorem mixedBoxRoom_layout_complexify (v : Space a) :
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

/- Proof sketch. Open ordinary domain (`isOpen_mixedChartData_ordinaryDomain`) and the open ball (the germ is its centre,
`X.radius_pos`) intersected with the preimage of the open
coefficient box under the holomorphic (continuous) map `w ↦ (mixedComplexLayout C (bounded values w)).2` on it
(`ContinuousOn.isOpen_inter_preimage`), and of the open detuning condition (continuity of the clock extensions). Germ
(detuning: `X.detuning_base`): the extensions contain `complexify b` (`ball_domain`); at `b` the coefficient
point is the complexified kernel point of `A.boundedArguments b` (`real_agreement`, linearity of the layout), whose
components are below the certificate's sizes (`C.admitted` at an admitted real point with ordinary part `b`, as in
`germ_mem_layerBoxRoom`) and these are `≤ (mixedTreeSize G)` sizes (`hC`). -/
theorem mixedBoxRoom_open_mem (X : MixedComparableChart G c₀ word A) (hC : (mixedTreeSize G).Compatible C) :
    IsOpen X.boxRoom ∧ (fun j => (b j : ℂ)) ∈ X.boxRoom := by
  -- The chart ball intersected with the ordinary domain, and the coefficient and detuning conditions.
  let U : Set (ComplexSpace n) :=
    X.data.ordinaryDomain ∩ Metric.ball (fun j => (b j : ℂ)) X.radius
  let P : Set (ComplexSpace n) := {w | (mixedComplexLayout C
      (fun j => (X.data.bounded j).value w)).2 ∈
        mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius
          (mixedTreeSize G).parameterRadius}
  have hsetEq : X.boxRoom =
      (U ∩ P) ∩ (fun w => ‖mixedDetuning X.data c₀ w‖) ⁻¹' Set.Iio (X.rooms.detuningBound / 2) := by
    ext w
    simp only [MixedComparableChart.boxRoom, U, P, Set.mem_inter_iff, Set.mem_setOf_eq,
      Set.mem_preimage, Set.mem_Iio]
    tauto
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
  have hOrd : IsOpen X.data.ordinaryDomain := by
    unfold MixedChartData.ordinaryDomain
    exact ((X.extension.domain_open.inter (X.data.clock 0).domain_open).inter
      (X.data.clock 1).domain_open).inter
      (isOpen_iInter_of_finite fun j => (X.data.bounded j).domain_open)
  have hU : IsOpen U := hOrd.inter Metric.isOpen_ball
  have hc0 : U ⊆ (X.data.clock 0).domain := by
    intro w hw
    obtain ⟨hwO, _⟩ := hw
    unfold MixedChartData.ordinaryDomain at hwO
    simp only [Set.mem_inter_iff] at hwO
    exact hwO.1.1.2
  have hc1 : U ⊆ (X.data.clock 1).domain := by
    intro w hw
    obtain ⟨hwO, _⟩ := hw
    unfold MixedChartData.ordinaryDomain at hwO
    simp only [Set.mem_inter_iff] at hwO
    exact hwO.1.2
  have hvalCont (j : Fin a) : ContinuousOn (fun w => (X.data.bounded j).value w) U :=
    (X.data.bounded j).analytic.continuousOn.mono (by
      intro w hw
      obtain ⟨hwO, _⟩ := hw
      unfold MixedChartData.ordinaryDomain at hwO
      simp only [Set.mem_inter_iff, Set.mem_iInter] at hwO
      exact hwO.2 j)
  have hlayout : ContinuousOn
      (fun w => mixedComplexLayout C (fun j => (X.data.bounded j).value w)) U := by
    unfold mixedComplexLayout
    refine continuousOn_finsetSum Finset.univ fun j _ => ?_
    exact (hvalCont j).smul (continuousOn_const : ContinuousOn
      (fun _ : ComplexSpace n => mixedDirection (C.layout (Pi.single j 1))) U)
  have hcoeff : ContinuousOn
      (fun w => (mixedComplexLayout C (fun j => (X.data.bounded j).value w)).2) U :=
    continuous_snd.comp_continuousOn hlayout
  have hdet : ContinuousOn (fun w => ‖mixedDetuning X.data c₀ w‖) U := by
    have h0 : ContinuousOn (fun w => (X.data.clock 0).value w) U :=
      (X.data.clock 0).analytic.continuousOn.mono hc0
    have h1 : ContinuousOn (fun w => (X.data.clock 1).value w) U :=
      (X.data.clock 1).analytic.continuousOn.mono hc1
    have hH : ContinuousOn (fun w => mixedDetuning X.data c₀ w) U := by
      unfold mixedDetuning
      exact h1.sub (continuousOn_const.mul h0)
    exact hH.norm
  have hUP : IsOpen (U ∩ P) := hcoeff.isOpen_inter_preimage hU hbox
  constructor
  · rw [hsetEq]
    exact (hdet.mono Set.inter_subset_left).isOpen_inter_preimage hUP isOpen_Iio
  · rw [hsetEq]
    have hbbase : b ∈ Metric.ball b X.baseExtension.radius :=
      Metric.mem_ball_self X.baseExtension.radius_positive
    have hbbaseC : (fun j => (b j : ℂ)) = complexify b := rfl
    have hbordinary : (fun j => (b j : ℂ)) ∈ X.baseData.ordinaryDomain :=
      X.ball_inside (Metric.mem_ball_self (by linarith [X.radius_pos]))
    have hbrestrict : (fun j => (b j : ℂ)) ∈ X.data.ordinaryDomain :=
      (MixedChartData.mem_restrict_ordinaryDomain X.baseData X.radius X.radius_pos).2
        ⟨hbordinary, Metric.mem_ball_self X.radius_pos⟩
    have hU0 : (fun j => (b j : ℂ)) ∈ U :=
      Set.mem_inter hbrestrict (Metric.mem_ball_self X.radius_pos)
    have hcoef : (mixedComplexLayout C (fun j => (X.baseData.bounded j).value
        (fun j => (b j : ℂ)))).2 ∈ mixedCoefficientBox S (mixedTreeSize G).amplitude
          (mixedTreeSize G).inputRadius (mixedTreeSize G).parameterRadius := by
      have hbvalues : (fun j => (X.baseData.bounded j).value (complexify b)) =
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
      have hboundedArg : A.boundedArguments b = C.layout.symm (0, 0, e, d, z, η) :=
        hbounded₀.symm.trans hwithout
      have hpoint : (mixedComplexLayout C (fun j => (X.baseData.bounded j).value
          (fun j => (b j : ℂ)))).2 =
          (complexify e, complexify d, (z : ℂ), complexify η) := by
        rw [hbbaseC, hbvalues, mixedBoxRoom_layout_complexify, hboundedArg]
        simp [mixedDirection, LinearEquiv.apply_symm_apply]
      change (mixedComplexLayout C (fun j => (X.baseData.bounded j).value
        (fun j => (b j : ℂ)))).2 ∈ mixedCoefficientBox S (mixedTreeSize G).amplitude
          (mixedTreeSize G).inputRadius (mixedTreeSize G).parameterRadius
      rw [hpoint]
      simp only [mixedCoefficientBox, Set.mem_setOf_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [mixedBoxRoom_norm_complexify]
        exact he.trans_le hC.1
      · rw [mixedBoxRoom_norm_complexify]
        exact hd.trans_le hC.1
      · have hz' : ‖(z : ℂ) - (S.stateCenter : ℂ)‖ = |z - S.stateCenter| := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [hz']
        exact hz.trans_le hC.2.1
      · have hη' : complexify η - complexify S.parameterCenter =
            complexify (η - S.parameterCenter) := by
          funext j
          simp [complexify]
        rw [hη', mixedBoxRoom_norm_complexify]
        exact hη.trans_le hC.2.2
    have hdet0 : ‖mixedDetuning X.data c₀ (fun j => (b j : ℂ))‖ <
        X.rooms.detuningBound / 2 :=
      X.detuning_base
    exact Set.mem_inter (Set.mem_inter hU0 hcoef) hdet0

end Hilbert16.MixedLayers
