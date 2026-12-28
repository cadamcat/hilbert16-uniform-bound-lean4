import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.Pending.ContourConvSplit
import Hilbert16.MixedLayers.Pending.ConvolutionClustered
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.ClockImSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastConstantsExist
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotExponent
import Hilbert16.MixedLayers.Weighted.Pending.SmallSlotExponent
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology BigOperators

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem norm_complexify_real {q : ℕ} (x : Space q) : ‖complexify x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm x j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (complexify x))).mpr
    intro j
    simpa only [complexify, Complex.norm_real] using norm_le_pi_norm (complexify x) j

private def mixedDirectionLinear :
    MixedArguments S.left.count S.right.count S.ordinaryDimension →ₗ[ℝ]
      ((ℂ × ℂ) × MixedCoefficientPoint S) where
  toFun := mixedDirection
  map_add' := by
    intro x y
    rcases x with ⟨L, W, e, d, z, η⟩
    rcases y with ⟨L', W', e', d', z', η'⟩
    ext <;> simp [mixedDirection, complexify]
  map_smul' := by
    intro r x
    rcases x with ⟨L, W, e, d, z, η⟩
    ext <;> simp [mixedDirection, complexify]

private theorem mixedComplexLayout_complexify (x : Space a) :
    mixedComplexLayout C (complexify x) = mixedDirection (C.layout x) := by
  classical
  have hx : x = ∑ j : Fin a, x j • (Pi.single j (1 : ℝ) : Space a) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    mixedComplexLayout C (complexify x) =
        ∑ j : Fin a, (x j : ℂ) • mixedDirection (C.layout (Pi.single j 1)) := rfl
    _ = mixedDirection (C.layout x) := by
      change (∑ j : Fin a, (x j : ℂ) • mixedDirection (C.layout (Pi.single j 1))) =
        mixedDirectionLinear (C.layout x)
      conv_rhs => rw [hx]
      simp only [map_sum, map_smul]
      simp [mixedDirectionLinear, Complex.real_smul]

private theorem germ_fastCoefficientPoint_mem_smallCoefficientRoom
    (G : MixedTreeCoefficients S) (hC : (mixedTreeSize G).Compatible C)
    {A : PrimitiveFlagMap (.mixed S C) D} :
    fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ)) ∈ smallCoefficientRoom G := by
  classical
  let x : Space (n + k) := Fin.append b (fun j => D.reference 0 (Fin.natAdd n j))
  have hx : x ∈ D.domain := by
    simp [RealFlagCoordinates.domain, x, D.ordinary_contains, D.reference_free]
  have hxK : A.arguments x ∈ K.domain := A.admitted x hx
  have hadm := (C.admitted (A.arguments x)).mp hxK
  have hadm' :
      0 < (C.layout (A.arguments x)).1 ∧ 0 < (C.layout (A.arguments x)).2.1 ∧
      (S.damped = false → (C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1 < C.maxSlope) ∧
      (∀ j, 0 < S.left.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j, 0 < S.right.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j ∈ S.left.fast, S.fastLower / 2 < S.left.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      (∀ j ∈ S.right.fast, S.fastLower / 2 < S.right.rate ((C.layout (A.arguments x)).2.1 / (C.layout (A.arguments x)).1) j) ∧
      ‖(C.layout (A.arguments x)).2.2.1‖ < C.amplitude ∧
      ‖(C.layout (A.arguments x)).2.2.2.1‖ < C.amplitude ∧
      |(C.layout (A.arguments x)).2.2.2.2.1 - S.stateCenter| < C.inputRadius ∧
      ‖(C.layout (A.arguments x)).2.2.2.2.2 - S.parameterCenter‖ < C.parameterSlack := hadm
  rcases hlay : C.layout (A.arguments x) with ⟨L, W, e, d, z, η⟩
  rw [hlay] at hadm'
  simp only at hadm'
  obtain ⟨_, _, _, _, _, _, he, hd, hz, hη⟩ := hadm'
  have hwithout : (PrimitiveCertificate.mixed S C).withoutClocks (A.arguments x) =
      C.layout.symm (0, 0, e, d, z, η) := by
    simp [PrimitiveCertificate.withoutClocks, hlay]
  have hbounded := A.bounded_identity x hx
  rw [hwithout] at hbounded
  have hbounded : C.layout.symm (0, 0, e, d, z, η) = A.boundedArguments b := by
    simpa [x] using hbounded
  have hlayout := congrArg C.layout hbounded
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hlayout
  have hb : b ∈ Metric.ball b (fastExtension D).radius :=
    Metric.mem_ball_self (fastExtension D).radius_positive
  have hvalues : (fun j => ((fastChartData A).bounded j).value (fun l => (b l : ℂ))) =
      complexify (A.boundedArguments b) := by
    funext j
    rw [show (fun l => (b l : ℂ)) = complexify b by rfl]
    simpa only [complexify] using (fastChartData A).bounded j |>.real_agreement b hb
  have hpt : fastCoefficientPoint (fastChartData A) (fun j => (b j : ℂ)) =
      (complexify e, complexify d, (z : ℂ), complexify η) := by
    rw [fastCoefficientPoint, hvalues, mixedComplexLayout_complexify]
    rw [← hlayout]
    rfl
  obtain ⟨ha, hi, hp⟩ := hC
  have ha' : C.amplitude ≤ 2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)) := by
    calc
      C.amplitude ≤ (mixedTreeSize G).amplitude := ha
      _ = mixedRoomFraction (mixedRoomData S) * G.amplitude := rfl
      _ = 2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S)) := by
        unfold mixedRoomFraction
        ring
  have hi' : C.inputRadius ≤ 2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S)) := by
    calc
      C.inputRadius ≤ (mixedTreeSize G).inputRadius := hi
      _ = mixedRoomFraction (mixedRoomData S) * G.inputRadius := rfl
      _ = 2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S)) := by
        unfold mixedRoomFraction
        ring
  have hp' : C.parameterSlack ≤ 2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)) := by
    calc
      C.parameterSlack ≤ (mixedTreeSize G).parameterRadius := hp
      _ = mixedRoomFraction (mixedRoomData S) * G.parameterRadius := rfl
      _ = 2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S)) := by
        unfold mixedRoomFraction
        ring
  rw [hpt]
  simp only [smallCoefficientRoom, mixedSmallCoefficientRoom, mixedCoefficientBox, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [norm_complexify_real]
    linarith
  · rw [norm_complexify_real]
    linarith
  · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  · have hη' : complexify η - complexify S.parameterCenter = complexify (η - S.parameterCenter) := by
      funext j
      simp [complexify]
    rw [hη', norm_complexify_real]
    linarith


private theorem flagFirstIndex_eq_of_exists {m : ℕ} {x : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, x ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex x = Nat.find h := by
  classical
  simp [flagFirstIndex, h]

private theorem flagFirstIndex_lt_of_pos {m : ℕ} {x : Space m}
    (hpos : 0 < exponentOfCoordinates m x) : flagFirstIndex x < m := by
  have hx : x ≠ 0 := by
    intro hzero
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, x ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx
    funext l
    exact h l.val l.isLt
  rw [flagFirstIndex_eq_of_exists hex]
  exact (Nat.find_spec hex).1

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {x : Space m} {l : ℕ}
    (hl : l < m) (h : l < flagFirstIndex x) : x ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ q : ℕ, ∃ hq : q < m, x ⟨q, hq⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem exponentOfCoordinates_neg_of_leading {m : ℕ} {x : Space m} {i : Fin m}
    (hi : x i < 0) (hzero : ∀ l : Fin m, l < i → x l = 0) :
    exponentOfCoordinates m x < 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      rw [← exponentOfCoordinates_zero (m + 1)]
      change toLex (x 0, exponentOfCoordinates m (Fin.tail x)) <
        toLex (0, exponentOfCoordinates m 0)
      apply Prod.Lex.toLex_lt_toLex.mpr
      by_cases hi0 : i = 0
      · exact Or.inl (by simpa [hi0] using hi)
      · have hiPos : 0 < i.val := by
          have hine : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
          omega
        have hzeroHead : x 0 = 0 := hzero 0 (by exact hiPos)
        let i' : Fin m := ⟨i.val - 1, by omega⟩
        have hi' : i'.succ = i := by
          apply Fin.ext
          dsimp [i']
          omega
        refine Or.inr ⟨?_, ?_⟩
        · simpa [hzeroHead]
        · rw [exponentOfCoordinates_zero m]
          have hiTail : (Fin.tail x) i' < 0 := by
            change x i'.succ < 0
            rw [hi']
            exact hi
          exact ih hiTail (by
            intro l hl
            apply hzero l.succ
            rw [← hi']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem flagFirstIndex_pos {m : ℕ} {x : Space m}
    (hpos : 0 < exponentOfCoordinates m x) {hf : flagFirstIndex x < m} :
    0 < x ⟨flagFirstIndex x, hf⟩ := by
  have hx : x ≠ 0 := by
    intro hzero
    rw [hzero, exponentOfCoordinates_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, x ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push_neg at h
    apply hx
    funext l
    exact h l.val l.isLt
  have hidx : (⟨flagFirstIndex x, hf⟩ : Fin m) = ⟨Nat.find hex, (Nat.find_spec hex).1⟩ := by
    apply Fin.ext
    exact flagFirstIndex_eq_of_exists hex
  have hne : x ⟨flagFirstIndex x, hf⟩ ≠ 0 := by
    intro hz
    exact (Nat.find_spec hex).2 (by simpa [hidx] using hz)
  rcases lt_trichotomy (x ⟨flagFirstIndex x, hf⟩) 0 with hneg | heq | hpos'
  · have hbefore : ∀ l : Fin m, l < ⟨flagFirstIndex x, hf⟩ → x l = 0 := by
      intro l hl
      exact flagFirstIndex_zero_of_lt l.isLt hl
    have hlex := exponentOfCoordinates_neg_of_leading hneg hbefore
    exact ((not_lt_of_ge hpos.le) hlex).elim
  · exact (hne heq).elim
  · exact hpos'

private theorem flag_index_eq_of_lt {m : ℕ} {x : Space m} {i : ℕ}
    (hi : i < m) (h : flagFirstIndex x = i) :
    (⟨flagFirstIndex x, by omega⟩ : Fin m) = ⟨i, hi⟩ := by
  apply Fin.ext
  exact h

private theorem matched_inverse_domination
    {count j r : ℕ} (e : Fin count → Space m)
    (hepos : ∀ t, 0 < exponentOfCoordinates m (e t))
    (hj : j ≤ m) (hrj : r + 1 ≤ j) (α : Space j) (β : Fin count → ℕ)
    (X : ℝ) (hX : 1 ≤ X) (tInv : Fin count)
    (hInvFirst : flagFirstIndex (e tInv) = r)
    (hMatches : (∀ t, ¬ flagFirstIndex (e t) < j → β t = 0) ∧
      ∀ l : Fin j, ∑ t : Fin count,
        (β t : ℝ) * e t ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ = α l)
    (hCoeff : ∀ t (ht : flagFirstIndex (e t) < m) (l : Fin m),
      flagFirstIndex (e t) < l.val →
        |e t l| ≤ X * e t ⟨flagFirstIndex (e t), ht⟩)
    (hInvPos : 0 < e tInv ⟨r, by omega⟩) :
    (β tInv : ℝ) + 1 ≤
      (1 + (1 + X) ^ m / e tInv ⟨r, by omega⟩) *
        (1 + ∑ l : Fin j, if l.val < r + 1 then |α l| else 0) := by
  classical
  let f : Fin count → ℕ := fun t => flagFirstIndex (e t)
  let hf : ∀ t, f t < m := fun t => flagFirstIndex_lt_of_pos (hepos t)
  let lead : Fin count → ℝ := fun t => e t ⟨f t, hf t⟩
  let mass : ℕ → ℝ := fun q =>
    ∑ t : Fin count, if f t < q then (β t : ℝ) * lead t else 0
  let A : ℝ := ∑ l : Fin j, if l.val < r + 1 then |α l| else 0
  let b₀ : ℝ := 1 + X
  have hb₀ : 1 ≤ b₀ := by dsimp [b₀]; linarith
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    apply Finset.sum_nonneg
    intro l hl
    split_ifs <;> positivity
  have hmass_nonneg : ∀ q, 0 ≤ mass q := by
    intro q
    dsimp [mass]
    apply Finset.sum_nonneg
    intro t ht
    split_ifs with hq
    · have hlead : 0 < lead t := flagFirstIndex_pos (hepos t)
      positivity
    · exact le_rfl
  have hcoord_step : ∀ (i : ℕ) (hi : i < r + 1),
      mass (i + 1) ≤ |α ⟨i, Nat.lt_of_lt_of_le hi hrj⟩| + b₀ * mass i := by
    intro i hi
    have hij : i < j := by omega
    have him : i < m := lt_of_lt_of_le hij hj
    let ij : Fin j := ⟨i, hij⟩
    let im : Fin m := ⟨i, him⟩
    let slice : ℝ := ∑ t : Fin count,
      if f t = i then (β t : ℝ) * lead t else 0
    let old : ℝ := ∑ t : Fin count,
      if f t < i then (β t : ℝ) * e t im else 0
    have hmatch := hMatches.2 ij
    have hcoordIndex : (⟨ij.val, lt_of_lt_of_le ij.isLt hj⟩ : Fin m) = im := by
      apply Fin.ext
      rfl
    have hcoord : α ij = slice + old := by
      rw [← hmatch]
      dsimp [slice, old]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hlt : f t < i
      · have hne : f t ≠ i := by omega
        simp only [if_neg hne, if_pos hlt, zero_add]
        rw [hcoordIndex]
      · by_cases heq : f t = i
        · have hleadcoord : lead t = e t im := by
            dsimp [lead, f]
            congr 1
            apply Fin.ext
            exact heq
          have hnotlt : ¬ f t < i := by omega
          simp only [if_pos heq, if_neg hnotlt, add_zero]
          rw [hcoordIndex, hleadcoord]
        · have hgt : i < f t := by omega
          have hzero : e t im = 0 := by
            dsimp [f] at hgt
            exact flagFirstIndex_zero_of_lt him hgt
          have hne : f t ≠ i := by omega
          simp only [if_neg hne, if_neg hlt, zero_add]
          rw [hcoordIndex, hzero, mul_zero]
    have hmass_split : mass (i + 1) = mass i + slice := by
      dsimp [mass, slice]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t ht
      by_cases hlt : f t < i
      · have hlt' : f t < i + 1 := by omega
        have hne : f t ≠ i := by omega
        simp only [if_pos hlt, if_pos hlt', if_neg hne, add_zero]
      · by_cases heq : f t = i
        · have hlt' : f t < i + 1 := by omega
          simp only [if_pos hlt', if_neg hlt, if_pos heq, zero_add]
        · have hgt : i < f t := by omega
          have hlt' : ¬ f t < i + 1 := by omega
          have hne : f t ≠ i := by omega
          simp only [if_neg hlt', if_neg hlt, if_neg hne, zero_add, add_zero]
    have hOldAbs : |old| ≤ X * mass i := by
      dsimp [old, mass]
      calc
        |∑ t : Fin count, if f t < i then (β t : ℝ) * e t im else 0|
            ≤ ∑ t : Fin count, |if f t < i then (β t : ℝ) * e t im else 0| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin count, X * (if f t < i then (β t : ℝ) * lead t else 0) := by
              apply Finset.sum_le_sum
              intro t ht
              by_cases hlt : f t < i
              · have hcoef := hCoeff t (hf t) im (by omega)
                have hbeta : 0 ≤ (β t : ℝ) := Nat.cast_nonneg _
                have hlead : 0 ≤ lead t := (flagFirstIndex_pos (hepos t)).le
                have hterm :
                    |(β t : ℝ) * e t im| ≤
                      X * ((β t : ℝ) * lead t) := by
                  rw [abs_mul, abs_of_nonneg hbeta]
                  calc
                    (β t : ℝ) * |e t im|
                        ≤ (β t : ℝ) * (X * lead t) := mul_le_mul_of_nonneg_left hcoef hbeta
                    _ = X * ((β t : ℝ) * lead t) := by ring
                simpa [hlt] using hterm
              · simp [hlt]
        _ = X * mass i := by rw [Finset.mul_sum]
    have hslice_nonneg : 0 ≤ slice := by
      dsimp [slice]
      apply Finset.sum_nonneg
      intro t ht
      split_ifs with heq
      · have hlead : 0 ≤ lead t := (flagFirstIndex_pos (hepos t)).le
        positivity
      · exact le_rfl
    have hslice_bound : slice ≤ |α ij| + X * mass i := by
      have hα : α ij ≤ |α ij| := le_abs_self _
      have hold : -old ≤ |old| := neg_le_abs _
      linarith
    have hstep : mass (i + 1) ≤ |α ij| + b₀ * mass i := by
      rw [hmass_split]
      dsimp [b₀]
      linarith
    simpa [ij] using hstep
  let geom : ℕ → ℝ := fun q => ∑ i ∈ Finset.range q, b₀ ^ i
  have hmass_geom : ∀ q, q ≤ r + 1 → mass q ≤ geom q * A := by
    intro q
    induction q with
    | zero =>
        intro hq
        simp [mass, geom]
    | succ q ih =>
        intro hq
        have hqlt : q < r + 1 := by omega
        have hstep := hcoord_step q hqlt
        have hαA : |α ⟨q, by omega⟩| ≤ A := by
          dsimp [A]
          have hsingle := Finset.single_le_sum
            (s := Finset.univ)
            (f := fun l : Fin j => if l.val < r + 1 then |α l| else 0)
            (fun l hl => by split_ifs <;> positivity)
            (Finset.mem_univ (⟨q, by omega⟩ : Fin j))
          simpa [Nat.le_of_lt_succ hqlt] using hsingle
        have hih := ih (by omega)
        have hpow_nonneg : 0 ≤ b₀ ^ q := pow_nonneg (by linarith) _
        have hgeom_succ : geom (q + 1) = geom q + b₀ ^ q := by
          simp [geom, Finset.sum_range_succ]
        calc
          mass (q + 1) ≤ |α ⟨q, by omega⟩| + b₀ * mass q := hstep
          _ ≤ A + b₀ * (geom q * A) := add_le_add hαA (mul_le_mul_of_nonneg_left hih (by linarith))
          _ = geom (q + 1) * A := by
            have hgeom_alg : 1 + b₀ * geom q = geom (q + 1) := by
              have hformula := geom_sum_mul_add X q
              have hformula' : geom q * X + 1 = b₀ ^ q := by
                simpa [geom, b₀, add_comm, add_left_comm, add_assoc] using hformula
              rw [hgeom_succ]
              dsimp [b₀]
              nlinarith [hformula']
            calc
              A + b₀ * (geom q * A) = (1 + b₀ * geom q) * A := by ring
              _ = geom (q + 1) * A := by rw [hgeom_alg]
  have hmass_final := hmass_geom (r + 1) le_rfl
  have hgeom_nonneg : 0 ≤ geom (r + 1) := by
    dsimp [geom]
    apply Finset.sum_nonneg
    intro i hi
    positivity
  have hgeom_mul : geom (r + 1) * X = b₀ ^ (r + 1) - 1 := by
    have h := geom_sum_mul_of_one_le hb₀ (r + 1)
    simpa [geom, b₀, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h
  have hgeom_le : geom (r + 1) ≤ b₀ ^ (r + 1) := by
    have hle : geom (r + 1) ≤ geom (r + 1) * X := by nlinarith
    nlinarith [hgeom_mul]
  have hpow : b₀ ^ (r + 1) ≤ b₀ ^ m := pow_le_pow_right₀ hb₀ (by omega)
  have hmass_le : mass (r + 1) ≤ b₀ ^ m * A := by
    calc
      mass (r + 1) ≤ geom (r + 1) * A := hmass_final
      _ ≤ b₀ ^ (r + 1) * A := mul_le_mul_of_nonneg_right hgeom_le hA_nonneg
      _ ≤ b₀ ^ m * A := mul_le_mul_of_nonneg_right hpow hA_nonneg
  have hfInv : f tInv = r := hInvFirst
  have hleadInv : lead tInv = e tInv ⟨r, by omega⟩ := by
    dsimp [lead, f]
    congr 1
    apply Fin.ext
    exact hInvFirst
  have hInvTerm :
      (β tInv : ℝ) * e tInv ⟨r, by omega⟩ ≤ mass (r + 1) := by
    dsimp [mass]
    have hsingle := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun t : Fin count =>
        if f t < r + 1 then (β t : ℝ) * lead t else 0)
      (fun t ht => by
        split_ifs with hq
        · have hlead : 0 ≤ lead t := (flagFirstIndex_pos (hepos t)).le
          positivity
        · exact le_rfl)
      (Finset.mem_univ tInv)
    have hval :
      (if f tInv < r + 1 then (β tInv : ℝ) * lead tInv else 0) =
        (β tInv : ℝ) * e tInv ⟨r, by omega⟩ := by
      simp [hfInv, hleadInv]
    rw [hval] at hsingle
    exact hsingle
  have hbeta_le : (β tInv : ℝ) ≤ (b₀ ^ m / e tInv ⟨r, by omega⟩) * A := by
    calc
      (β tInv : ℝ)
          ≤ (b₀ ^ m * A) / e tInv ⟨r, by omega⟩ :=
            (le_div_iff₀ hInvPos).2 (hInvTerm.trans hmass_le)
      _ = (b₀ ^ m / e tInv ⟨r, by omega⟩) * A := by ring
  have hB : 0 ≤ b₀ ^ m / e tInv ⟨r, by omega⟩ :=
    div_nonneg (pow_nonneg (by linarith) _) hInvPos.le
  have hAcoord : 0 ≤ A := hA_nonneg
  dsimp [A, b₀] at hbeta_le hB
  nlinarith [hbeta_le, hB, hAcoord]


/- ### The charge lattice, and ratio bounds for the slot exponents -/

private theorem mixedRateDenominator_pos (S : MixedSpec) : 0 < mixedRateDenominator S := by
  unfold mixedRateDenominator
  exact Nat.mul_pos
    (Finset.prod_pos fun j _ => Nat.mul_pos (S.left.intercept j).den_pos (S.left.slope j).den_pos)
    (Finset.prod_pos fun j _ => Nat.mul_pos (S.right.intercept j).den_pos (S.right.slope j).den_pos)

private theorem left_intercept_den_dvd (S : MixedSpec) (j : Fin S.left.count) :
    (S.left.intercept j).den ∣ mixedRateDenominator S := by
  unfold mixedRateDenominator
  have hA : (S.left.intercept j).den ∣
      ∏ i : Fin S.left.count, (S.left.intercept i).den * (S.left.slope i).den :=
    (dvd_mul_right _ _).trans
      (Finset.dvd_prod_of_mem
        (fun i : Fin S.left.count => (S.left.intercept i).den * (S.left.slope i).den)
        (Finset.mem_univ j))
  exact hA.trans (dvd_mul_right _ _)

private theorem right_intercept_den_dvd (S : MixedSpec) (j : Fin S.right.count) :
    (S.right.intercept j).den ∣ mixedRateDenominator S := by
  unfold mixedRateDenominator
  have hB : (S.right.intercept j).den ∣
      ∏ i : Fin S.right.count, (S.right.intercept i).den * (S.right.slope i).den :=
    (dvd_mul_right _ _).trans
      (Finset.dvd_prod_of_mem
        (fun i : Fin S.right.count => (S.right.intercept i).den * (S.right.slope i).den)
        (Finset.mem_univ j))
  exact hB.trans (dvd_mul_left _ _)

private theorem exists_int_mul_of_den_dvd {x : ℚ} {q : ℕ} (h : x.den ∣ q) :
    ∃ z : ℤ, x * (q : ℚ) = (z : ℚ) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨x.num * (k : ℤ), ?_⟩
  have hq : (q : ℚ) = (x.den : ℚ) * (k : ℚ) := by
    rw [hk]
    push_cast
    ring
  rw [hq, ← mul_assoc, Rat.mul_den_eq_num]
  push_cast
  ring

private theorem exists_int_mul_of_den_dvd_nat {x : ℚ} {q : ℕ} (h : x.den ∣ q) (n : ℕ) :
    ∃ z : ℤ, x * (n : ℚ) * (q : ℚ) = (z : ℚ) := by
  obtain ⟨z, hz⟩ := exists_int_mul_of_den_dvd h
  refine ⟨z * (n : ℤ), ?_⟩
  calc x * (n : ℚ) * (q : ℚ) = (x * (q : ℚ)) * (n : ℚ) := by ring
    _ = (z : ℚ) * (n : ℚ) := by rw [hz]
    _ = ((z * (n : ℤ) : ℤ) : ℚ) := by push_cast; ring

private theorem exists_int_mul_sum {ι : Type*} [DecidableEq ι] (q : ℕ) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ∃ z : ℤ, f i * (q : ℚ) = (z : ℚ)) :
    ∃ z : ℤ, (∑ i ∈ s, f i) * (q : ℚ) = (z : ℚ) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
      obtain ⟨z₁, hz₁⟩ := h a (Finset.mem_insert_self a s)
      obtain ⟨z₂, hz₂⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
      refine ⟨z₁ + z₂, ?_⟩
      rw [Finset.sum_insert ha, add_mul, hz₁, hz₂]
      push_cast
      ring

private theorem mixedLeftCost_int (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ z : ℤ, mixedLeftCost S false μ * (mixedRateDenominator S : ℚ) = (z : ℚ) := by
  rw [mixedLeftCost]
  apply exists_int_mul_sum
  intro j _
  simpa using exists_int_mul_of_den_dvd_nat (left_intercept_den_dvd S j)
    (μ (Fin.castAdd S.right.count j))

private theorem mixedRightCost_int (S : MixedSpec) (μ : MixedFastIndex S) :
    ∃ z : ℤ, mixedRightCost S false μ * (mixedRateDenominator S : ℚ) = (z : ℚ) := by
  rw [mixedRightCost]
  apply exists_int_mul_sum
  intro j _
  simpa using exists_int_mul_of_den_dvd_nat (right_intercept_den_dvd S j)
    (μ (Fin.natAdd S.left.count j))

private theorem mixedCost_fst_int (S : MixedSpec) (T : OrderedMixedTree S)
    (gap : Fin (T.eventCount + 1)) :
    ∃ z : ℤ, (T.cost gap).1 * (mixedRateDenominator S : ℚ) = (z : ℚ) := by
  classical
  simp only [OrderedMixedTree.cost]
  apply exists_int_mul_sum
  intro parent _
  split_ifs
  · exact mixedLeftCost_int S (T.index parent)
  · exact mixedRightCost_int S (T.index parent)

private theorem charge_lower {S : MixedSpec} {ν : ℝ} (hν0 : 0 ≤ ν)
    (hν : ν ∈ smallChargeSet S) (hne : ν ≠ 0) :
    1 ≤ (mixedRateDenominator S : ℝ) * ν := by
  classical
  have hqpos : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast mixedRateDenominator_pos S
  have hνpos : 0 < ν := lt_of_le_of_ne hν0 (Ne.symm hne)
  simp only [smallChargeSet, Set.mem_insert_iff, mixedTreeChargeSet, Set.mem_setOf_eq] at hν
  rcases hν with hzero | ⟨T, hT⟩
  · exact absurd hzero hne
  rw [mixedMainCharges] at hT
  obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hT
  obtain ⟨z, hz⟩ := mixedCost_fst_int S T j
  have hcast : ((T.cost j).1 : ℝ) * (mixedRateDenominator S : ℝ) = (z : ℝ) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) hz
    push_cast at h
    exact h
  have hνeq : ((T.cost j).1 : ℝ) = ν := by
    rw [mixedMainCost] at hj
    simpa using hj
  rw [hνeq] at hcast
  have hzpos : (0 : ℝ) < (z : ℝ) := by
    rw [← hcast]
    exact mul_pos hνpos hqpos
  have hz1 : (1 : ℤ) ≤ z := by
    have h0 : (0 : ℤ) < z := by exact_mod_cast hzpos
    omega
  rw [mul_comm, hcast]
  exact_mod_cast hz1

private def smallLeadPowerWeight (S : MixedSpec) : ℝ :=
  6 / S.fastLower + 2 * (mixedRateDenominator S : ℝ)

private def smallSlopeShiftWeight (S : MixedSpec) : ℝ :=
  mixedNegativeSlopeConstant S + 1

private theorem smallLeadPowerWeight_nonneg (S : MixedSpec) : 0 ≤ smallLeadPowerWeight S := by
  have hq : (0 : ℝ) ≤ (mixedRateDenominator S : ℝ) := by
    exact_mod_cast (mixedRateDenominator_pos S).le
  have hf : (0 : ℝ) < S.fastLower := S.fastLower_positive
  unfold smallLeadPowerWeight
  positivity

private theorem smallSlopeShiftWeight_nonneg (S : MixedSpec) : 0 ≤ smallSlopeShiftWeight S := by
  have h1 : (0 : ℝ) ≤ ∑ j : Fin S.left.count,
      if 0 < S.left.intercept j then max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) else 0 :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  have h2 : (0 : ℝ) ≤ ∑ j : Fin S.right.count,
      if 0 < S.right.intercept j then max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) else 0 :=
    Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
  unfold smallSlopeShiftWeight mixedNegativeSlopeConstant
  linarith

private theorem smallLeadPower_le {S : MixedSpec} {ν : ℝ}
    (hqν : 1 ≤ (mixedRateDenominator S : ℝ) * ν) :
    (smallLeadPower S ν : ℝ) ≤ smallLeadPowerWeight S * ν := by
  have hqpos : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast mixedRateDenominator_pos S
  have hνpos : 0 < ν := by nlinarith
  have hne : ν ≠ 0 := ne_of_gt hνpos
  have hfL : (0 : ℝ) < S.fastLower := S.fastLower_positive
  have hfLne : S.fastLower ≠ 0 := ne_of_gt hfL
  have harg : 0 ≤ 2 * ν / S.fastLower := by positivity
  have hfloor : ((⌊2 * ν / S.fastLower⌋₊ : ℕ) : ℝ) ≤ 2 * ν / S.fastLower := Nat.floor_le harg
  have hcb : mixedSmallClusterBound S ν - 1 = ⌊2 * ν / S.fastLower⌋₊ := by
    simp [mixedSmallClusterBound]
  have h1 : mixedSmallInverseShift S ν = 2 * mixedSmallClusterBound S ν := by
    simp [mixedSmallInverseShift, hne]
  have h2 : mixedSmallClusterBound S ν = ⌊2 * ν / S.fastLower⌋₊ + 1 := by
    simp [mixedSmallClusterBound]
  have hnat : smallLeadPower S ν = 3 * ⌊2 * ν / S.fastLower⌋₊ + 2 := by
    unfold smallLeadPower
    rw [hcb, h1, h2]
    ring
  have hP : (smallLeadPower S ν : ℝ) =
      3 * ((⌊2 * ν / S.fastLower⌋₊ : ℕ) : ℝ) + 2 := by
    rw [hnat]
    push_cast
    ring
  have hstep : 3 * ((⌊2 * ν / S.fastLower⌋₊ : ℕ) : ℝ) + 2 ≤
      3 * (2 * ν / S.fastLower) + 2 := by linarith
  have htwo : (2 : ℝ) ≤ (2 * (mixedRateDenominator S : ℝ)) * ν := by linarith
  have hsix : 3 * (2 * ν / S.fastLower) = (6 / S.fastLower) * ν := by
    field_simp
    ring
  have hsplit : smallLeadPowerWeight S * ν = (6 / S.fastLower) * ν +
      2 * (mixedRateDenominator S : ℝ) * ν := by
    unfold smallLeadPowerWeight
    ring
  rw [hP]
  rw [hsplit]
  linarith

private theorem smallSlopeShift_le {S : MixedSpec} {ν : ℝ}
    (hqν : 1 ≤ (mixedRateDenominator S : ℝ) * ν) :
    (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) ≤ smallSlopeShiftWeight S * ν := by
  have hqpos : (0 : ℝ) < (mixedRateDenominator S : ℝ) := by
    exact_mod_cast mixedRateDenominator_pos S
  have hqne : (mixedRateDenominator S : ℝ) ≠ 0 := ne_of_gt hqpos
  have hνpos : 0 < ν := by nlinarith
  have hneg : 0 ≤ mixedNegativeSlopeConstant S := by
    have h1 : (0 : ℝ) ≤ ∑ j : Fin S.left.count,
        if 0 < S.left.intercept j then max 0 (-(S.left.slope j : ℝ) / (S.left.intercept j : ℝ)) else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    have h2 : (0 : ℝ) ≤ ∑ j : Fin S.right.count,
        if 0 < S.right.intercept j then max 0 (-(S.right.slope j : ℝ) / (S.right.intercept j : ℝ)) else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    unfold mixedNegativeSlopeConstant
    linarith
  have harg : 0 ≤ (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * ν := by positivity
  have hceil : ((mixedSmallSlopeShift S ν : ℕ) : ℝ) <
      (mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * ν + 1 :=
    Nat.ceil_lt_add_one harg
  have homega : (smallOmega S : ℝ) = 1 / (mixedRateDenominator S : ℝ) := by
    unfold smallOmega
    push_cast
    norm_num
  have hinvq : 1 / (mixedRateDenominator S : ℝ) ≤ ν := by
    rw [div_le_iff₀ hqpos]
    linarith
  have hinvqpos : (0 : ℝ) < 1 / (mixedRateDenominator S : ℝ) := by positivity
  have hstep : ((mixedSmallSlopeShift S ν : ℕ) : ℝ) * (1 / (mixedRateDenominator S : ℝ)) <
      ((mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * ν + 1) *
        (1 / (mixedRateDenominator S : ℝ)) :=
    mul_lt_mul_of_pos_right hceil hinvqpos
  have hsimp : ((mixedRateDenominator S : ℝ) * mixedNegativeSlopeConstant S * ν + 1) *
      (1 / (mixedRateDenominator S : ℝ)) = mixedNegativeSlopeConstant S * ν +
        1 / (mixedRateDenominator S : ℝ) := by
    field_simp
  rw [hsimp] at hstep
  have h2 : ((mixedSmallSlopeShift S ν : ℕ) : ℝ) * (smallOmega S : ℝ) ≤
      mixedNegativeSlopeConstant S * ν + ν := by
    rw [homega]
    linarith [hstep.le, hinvq]
  have hfin : mixedNegativeSlopeConstant S * ν + ν = smallSlopeShiftWeight S * ν := by
    unfold smallSlopeShiftWeight
    ring
  rw [hfin] at h2
  exact h2


/- ### Ratio bounds for the slot exponents of the small-damping presentation -/

private theorem flagFirstIndex_eq_of_first_nonzero {m : ℕ} {x : Space m} (i : Fin m)
    (hne : x i ≠ 0) (hzero : ∀ l : Fin m, l < i → x l = 0) :
    flagFirstIndex x = i.val := by
  classical
  have hex : ∃ l : ℕ, ∃ hl : l < m, x ⟨l, hl⟩ ≠ 0 := ⟨i.val, i.isLt, hne⟩
  rw [flagFirstIndex_eq_of_exists hex]
  apply Nat.le_antisymm
  · exact Nat.find_min' hex ⟨i.isLt, hne⟩
  · by_contra hlt
    have hlt' : Nat.find hex < i.val := by omega
    have hspec := Nat.find_spec hex
    let l : Fin m := ⟨Nat.find hex, hspec.1⟩
    have hli : l.val < i.val := hlt'
    have hz := hzero l (Fin.lt_iff_val_lt_val.mpr hli)
    exact hspec.2 (by simpa [l] using hz)

private theorem abs_sub_sub_le (x y z : ℝ) : |x - y - z| ≤ |x| + |y| + |z| := by
  have e1 : x - y - z = (x - y) + (-z) := by ring
  rw [e1]
  have h2a : |(x - y) + (-z)| ≤ |x - y| + |-z| := abs_add_le _ _
  have e2 : x - y = x + (-y) := by ring
  have h2b : |x - y| ≤ |x| + |-y| := by rw [e2]; exact abs_add_le _ _
  simp only [abs_neg] at h2a h2b
  linarith

private theorem smallOmega_pos_real (S : MixedSpec) : 0 < (smallOmega S : ℝ) := by
  have hden : 0 < mixedRateDenominator S := mixedRateDenominator_pos S
  have hdenQ : (0 : ℚ) < (mixedRateDenominator S : ℚ) := by exact_mod_cast hden
  have hω : (0 : ℚ) < 1 / (mixedRateDenominator S : ℚ) := one_div_pos.mpr hdenQ
  have hcast : ((1 / (mixedRateDenominator S : ℚ) : ℚ) : ℝ) = (smallOmega S : ℝ) := rfl
  rw [← hcast]
  exact_mod_cast hω

private theorem fastChargeWeight_pos {ν : ℝ} (hν : 0 ≤ ν) : 0 < fastChargeWeight ν := by
  unfold fastChargeWeight
  by_cases h : ν = 0
  · simp [h]
  · have hpos : 0 < ν := lt_of_le_of_ne hν (Ne.symm h)
    simp [h, hpos]

private theorem clockRow_zero {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) (c : Fin 2) {l : Fin m} (hl : l < g.leadingNode c) :
    g.clockRow c l = 0 :=
  g.leading_before c l hl

private theorem smallSlot_charge_at_lead {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) :
    smallSlotExponent g ν .charge (g.leadingNode 0) = fastChargeWeight ν * g.leadingCoeff 0 := by
  have hother : g.clockRow (otherMixedClock 0) (g.leadingNode 0) = 0 :=
    clockRow_zero g (otherMixedClock 0) g.dominant_earlier
  have htri : F.coefficient (g.leadingNode 0) (g.leadingNode 0) = 0 :=
    F.triangular _ _ le_rfl
  change fastChargeWeight ν * g.clockRow 0 (g.leadingNode 0) -
      (smallLeadPower S ν : ℝ) * F.coefficient (g.leadingNode 0) (g.leadingNode 0) -
      ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) *
        g.clockRow (otherMixedClock 0) (g.leadingNode 0) =
    fastChargeWeight ν * g.leadingCoeff 0
  rw [htri, hother]
  simp [MixedUnbalancedGeometry.leadingCoeff, MixedUnbalancedGeometry.clockRow]

private theorem smallSlot_charge_zero_before {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) {l : Fin m} (hl : l < g.leadingNode 0) :
    smallSlotExponent g ν .charge l = 0 := by
  have hother : g.clockRow (otherMixedClock 0) l = 0 :=
    clockRow_zero g (otherMixedClock 0) (lt_trans hl g.dominant_earlier)
  have hfirst : g.clockRow 0 l = 0 := clockRow_zero g 0 hl
  change fastChargeWeight ν * g.clockRow 0 l -
      (smallLeadPower S ν : ℝ) * F.coefficient (g.leadingNode 0) l -
      ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * g.clockRow (otherMixedClock 0) l = 0
  rw [hfirst, hother, F.triangular (g.leadingNode 0) l hl.le]
  ring

private theorem smallSlot_charge_first {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {ν : ℝ} (hν : 0 ≤ ν) :
    flagFirstIndex (smallSlotExponent g ν .charge) = (g.leadingNode 0).val := by
  have hw : 0 < fastChargeWeight ν := fastChargeWeight_pos hν
  apply flagFirstIndex_eq_of_first_nonzero (g.leadingNode 0)
  · rw [smallSlot_charge_at_lead]
    exact mul_ne_zero (ne_of_gt hw) (ne_of_gt (g.leading_pos 0))
  · intro l hl
    exact smallSlot_charge_zero_before g ν hl

private theorem smallSlotExponent_eq_fast {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ) {s : FastSlot m} (hs : s ≠ .charge) :
    smallSlotExponent g ν s = fastSlotExponent g (smallOmega S : ℝ) ν s := by
  cases s <;> simp_all [smallSlotExponent]

private theorem fastSlotExponent_eq_one {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ω ν : ℝ) {s : FastSlot m} (hs : s ≠ .charge) :
    fastSlotExponent g ω ν s = fastSlotExponent g ω 1 s := by
  cases s <;> simp_all [fastSlotExponent]

private def smallExtraWeight {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) : ℝ :=
  4 * ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
    |fastSlotExponent g (smallOmega S : ℝ) 1 s.1 l| /
      |fastSlotExponent g (smallOmega S : ℝ) 1 s.1 l'|

private theorem smallExtraWeight_nonneg {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2}
    (g : MixedUnbalancedGeometry A d) : 0 ≤ smallExtraWeight g := by
  unfold smallExtraWeight
  positivity

private def smallChargeWeight {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : ℝ :=
  4 * ∑ l : Fin m,
    (|g.clockRow 0 l| + smallLeadPowerWeight S * |F.coefficient (g.leadingNode 0) l| +
      smallSlopeShiftWeight S * |g.clockRow 1 l|) / g.leadingCoeff 0

private theorem smallChargeWeight_nonneg {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : 0 ≤ smallChargeWeight g := by
  have hA : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have h1 : 0 ≤ smallLeadPowerWeight S := smallLeadPowerWeight_nonneg S
  have h2 : 0 ≤ smallSlopeShiftWeight S := smallSlopeShiftWeight_nonneg S
  unfold smallChargeWeight
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun l _ => ?_)
  exact div_nonneg (by positivity) hA.le

private def smallFinalWeight {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : ℝ :=
  max 1 (max (smallExtraWeight g) (smallChargeWeight g))

private theorem one_le_smallFinalWeight {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : 1 ≤ smallFinalWeight g :=
  le_max_left _ _

private theorem smallExtraWeight_le_final {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : smallExtraWeight g ≤ smallFinalWeight g :=
  (le_max_left _ _).trans (le_max_right _ _)

private theorem smallChargeWeight_le_final {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : smallChargeWeight g ≤ smallFinalWeight g :=
  (le_max_right _ _).trans (le_max_right _ _)

private theorem smallExtraSlot_ratio {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (s : FastSlotIndex g) (l : Fin m)
    (hT : flagFirstIndex (fastSlotExponent g (smallOmega S : ℝ) 1 s.1) < m)
    (hl : flagFirstIndex (fastSlotExponent g (smallOmega S : ℝ) 1 s.1) < l.val) :
    |fastSlotExponent g (smallOmega S : ℝ) 1 s.1 l| ≤
      smallFinalWeight g * fastSlotExponent g (smallOmega S : ℝ) 1 s.1
        ⟨flagFirstIndex (fastSlotExponent g (smallOmega S : ℝ) 1 s.1), hT⟩ := by
  classical
  set e : Space m := fastSlotExponent g (smallOmega S : ℝ) 1 s.1 with he
  have hpos : 0 < exponentOfCoordinates m e := by
    rw [he]
    exact fastSlot_exponent_pos g (smallOmega_pos_real S) (by norm_num) s
  have hfpos : 0 < e ⟨flagFirstIndex e, hT⟩ := flagFirstIndex_pos hpos
  have hEW : 4 * ∑ q : Fin m,
      |if q = ⟨flagFirstIndex e, hT⟩ then 0 else e q / e ⟨flagFirstIndex e, hT⟩| ≤
      smallExtraWeight g := by
    have hterm : ∀ q : Fin m,
        |if q = ⟨flagFirstIndex e, hT⟩ then 0 else e q / e ⟨flagFirstIndex e, hT⟩| ≤
          ∑ l' : Fin m, |e q| / |e l'| := by
      intro q
      by_cases hq : q = ⟨flagFirstIndex e, hT⟩
      · simp [hq]
        positivity
      · have hsingle := Finset.single_le_sum
          (s := Finset.univ)
          (f := fun l' : Fin m => |e q| / |e l'|)
          (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
          (Finset.mem_univ (⟨flagFirstIndex e, hT⟩ : Fin m))
        rw [if_neg hq, abs_div]
        exact hsingle
    have hstep : ∑ q : Fin m,
        |if q = ⟨flagFirstIndex e, hT⟩ then 0 else e q / e ⟨flagFirstIndex e, hT⟩| ≤
        ∑ q : Fin m, ∑ l' : Fin m, |e q| / |e l'| :=
      Finset.sum_le_sum fun q _ => hterm q
    have hsingle := Finset.single_le_sum
      (s := Finset.univ)
      (f := fun s' : FastSlotIndex g => ∑ q : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (smallOmega S : ℝ) 1 s'.1 q| /
          |fastSlotExponent g (smallOmega S : ℝ) 1 s'.1 l'|)
      (fun s' _ => by positivity)
      (Finset.mem_univ s)
    have hsame : (∑ q : Fin m, ∑ l' : Fin m, |e q| / |e l'|) =
        ∑ q : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (smallOmega S : ℝ) 1 s.1 q| /
            |fastSlotExponent g (smallOmega S : ℝ) 1 s.1 l'| := rfl
    rw [hsame] at hstep
    have hfin : 4 * ∑ q : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (smallOmega S : ℝ) 1 s.1 q| /
          |fastSlotExponent g (smallOmega S : ℝ) 1 s.1 l'| ≤ smallExtraWeight g := by
      have h := hsingle
      unfold smallExtraWeight
      linarith
    exact (mul_le_mul_of_nonneg_left hstep (by norm_num)).trans hfin
  have hnot : l ≠ ⟨flagFirstIndex e, hT⟩ := by
    intro hli
    have hval : l.val = flagFirstIndex e := congrArg Fin.val hli
    rw [hval] at hl
    exact absurd hl (lt_irrefl _)
  have hsingle := Finset.single_le_sum
    (s := Finset.univ)
    (f := fun q : Fin m =>
      |if q = ⟨flagFirstIndex e, hT⟩ then 0 else e q / e ⟨flagFirstIndex e, hT⟩|)
    (fun q _ => abs_nonneg _)
    (Finset.mem_univ l)
  have hterm : |e l / e ⟨flagFirstIndex e, hT⟩| ≤
      ∑ q : Fin m,
        |if q = ⟨flagFirstIndex e, hT⟩ then 0 else e q / e ⟨flagFirstIndex e, hT⟩| := by
    simpa [hnot] using hsingle
  have hfour : 4 * |e l / e ⟨flagFirstIndex e, hT⟩| ≤ smallExtraWeight g := by
    calc 4 * |e l / e ⟨flagFirstIndex e, hT⟩| ≤
          4 * ∑ q : Fin m,
            |if q = ⟨flagFirstIndex e, hT⟩ then 0 else e q / e ⟨flagFirstIndex e, hT⟩| :=
          mul_le_mul_of_nonneg_left hterm (by norm_num)
      _ ≤ smallExtraWeight g := hEW
  have hratio : |e l / e ⟨flagFirstIndex e, hT⟩| ≤ smallExtraWeight g := by
    linarith [abs_nonneg (e l / e ⟨flagFirstIndex e, hT⟩)]
  have hratio' : |e l| / e ⟨flagFirstIndex e, hT⟩ ≤ smallExtraWeight g := by
    have h1 : |e l| / e ⟨flagFirstIndex e, hT⟩ = |e l / e ⟨flagFirstIndex e, hT⟩| := by
      rw [abs_div, abs_of_pos hfpos]
    rw [h1]
    exact hratio
  have hscaled := (div_le_iff₀ hfpos).1 hratio'
  calc |e l| ≤ smallExtraWeight g * e ⟨flagFirstIndex e, hT⟩ := hscaled
    _ ≤ smallFinalWeight g * e ⟨flagFirstIndex e, hT⟩ :=
        mul_le_mul_of_nonneg_right (smallExtraWeight_le_final g) hfpos.le

private theorem smallSlot_ratio_charge {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {ν : ℝ} (hν : 0 ≤ ν) (hcharge : ν ∈ smallChargeSet S)
    (hT : flagFirstIndex (smallSlotExponent g ν .charge) < m) (l : Fin m)
    (hl : flagFirstIndex (smallSlotExponent g ν .charge) < l.val) :
    |smallSlotExponent g ν .charge l| ≤
      smallFinalWeight g * smallSlotExponent g ν .charge
        ⟨flagFirstIndex (smallSlotExponent g ν .charge), hT⟩ := by
  classical
  have hw : 0 < fastChargeWeight ν := fastChargeWeight_pos hν
  have hA : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hfirst : flagFirstIndex (smallSlotExponent g ν .charge) = (g.leadingNode 0).val :=
    smallSlot_charge_first g hν
  have hidx : (⟨flagFirstIndex (smallSlotExponent g ν .charge), hT⟩ : Fin m) = g.leadingNode 0 := by
    apply Fin.ext
    exact hfirst
  have hP : (smallLeadPower S ν : ℝ) ≤ smallLeadPowerWeight S * fastChargeWeight ν := by
    by_cases h0 : ν = 0
    · subst h0
      have hz : smallLeadPower S 0 = 0 := by
        simp [smallLeadPower, mixedSmallClusterBound, mixedSmallInverseShift]
      have hK : (0:ℝ) ≤ smallLeadPowerWeight S := smallLeadPowerWeight_nonneg S
      rw [hz, fastChargeWeight, if_pos rfl]
      simp only [Nat.cast_zero]
      exact mul_nonneg hK zero_le_one
    · have hle := smallLeadPower_le (charge_lower hν hcharge h0)
      have hwν : fastChargeWeight ν = ν := by simp [fastChargeWeight, h0]
      rw [hwν]
      exact hle
  have hrho : (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) ≤
      smallSlopeShiftWeight S * fastChargeWeight ν := by
    by_cases h0 : ν = 0
    · subst h0
      have hz : mixedSmallSlopeShift S 0 = 0 := by simp [mixedSmallSlopeShift]
      have hK : (0:ℝ) ≤ smallSlopeShiftWeight S := smallSlopeShiftWeight_nonneg S
      rw [hz, fastChargeWeight, if_pos rfl]
      simp only [Nat.cast_zero, zero_mul]
      exact mul_nonneg hK zero_le_one
    · have hle := smallSlopeShift_le (charge_lower hν hcharge h0)
      have hwν : fastChargeWeight ν = ν := by simp [fastChargeWeight, h0]
      rw [hwν]
      exact hle
  set B : Fin m → ℝ := fun l => |g.clockRow 0 l| +
    smallLeadPowerWeight S * |F.coefficient (g.leadingNode 0) l| +
      smallSlopeShiftWeight S * |g.clockRow 1 l| with hBdef
  have hBnonneg : ∀ l, 0 ≤ B l := by
    intro l
    have h1 : 0 ≤ smallLeadPowerWeight S := smallLeadPowerWeight_nonneg S
    have h2 : 0 ≤ smallSlopeShiftWeight S := smallSlopeShiftWeight_nonneg S
    have h3 : (0:ℝ) ≤ |g.clockRow 0 l| := abs_nonneg _
    have h4 : (0:ℝ) ≤ |F.coefficient (g.leadingNode 0) l| := abs_nonneg _
    have h5 : (0:ℝ) ≤ |g.clockRow 1 l| := abs_nonneg _
    simp only [hBdef]
    have := mul_nonneg h1 h4
    have := mul_nonneg h2 h5
    linarith
  have hbound : |smallSlotExponent g ν .charge l| ≤ fastChargeWeight ν * B l := by
    have hEl : smallSlotExponent g ν .charge l =
        fastChargeWeight ν * g.clockRow 0 l -
          (smallLeadPower S ν : ℝ) * F.coefficient (g.leadingNode 0) l -
          ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * g.clockRow 1 l := by
      change fastChargeWeight ν * g.clockRow 0 l -
        (smallLeadPower S ν : ℝ) * F.coefficient (g.leadingNode 0) l -
        ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) *
          g.clockRow (otherMixedClock 0) l = _
      rfl
    rw [hEl]
    have h1 : |fastChargeWeight ν * g.clockRow 0 l| = fastChargeWeight ν * |g.clockRow 0 l| := by
      rw [abs_mul, abs_of_pos hw]
    have h2 : |(smallLeadPower S ν : ℝ) * F.coefficient (g.leadingNode 0) l| =
        (smallLeadPower S ν : ℝ) * |F.coefficient (g.leadingNode 0) l| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h3 : |((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * g.clockRow 1 l| =
        ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * |g.clockRow 1 l| := by
      have hpos : (0:ℝ) ≤ (mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ) :=
        mul_nonneg (Nat.cast_nonneg _) (smallOmega_pos_real S).le
      rw [abs_mul, abs_of_nonneg hpos]
    have htri : |fastChargeWeight ν * g.clockRow 0 l -
        (smallLeadPower S ν : ℝ) * F.coefficient (g.leadingNode 0) l -
        ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * g.clockRow 1 l| ≤
        fastChargeWeight ν * |g.clockRow 0 l| +
          (smallLeadPower S ν : ℝ) * |F.coefficient (g.leadingNode 0) l| +
          ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * |g.clockRow 1 l| := by
      have h0 := abs_sub_sub_le (fastChargeWeight ν * g.clockRow 0 l)
        ((smallLeadPower S ν : ℝ) * F.coefficient (g.leadingNode 0) l)
        (((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * g.clockRow 1 l)
      rw [h1, h2, h3] at h0
      exact h0
    refine htri.trans ?_
    have h2' : (smallLeadPower S ν : ℝ) * |F.coefficient (g.leadingNode 0) l| ≤
        smallLeadPowerWeight S * fastChargeWeight ν * |F.coefficient (g.leadingNode 0) l| :=
      mul_le_mul_of_nonneg_right hP (abs_nonneg _)
    have h3' : ((mixedSmallSlopeShift S ν : ℝ) * (smallOmega S : ℝ)) * |g.clockRow 1 l| ≤
        smallSlopeShiftWeight S * fastChargeWeight ν * |g.clockRow 1 l| :=
      mul_le_mul_of_nonneg_right hrho (abs_nonneg _)
    have hBexp : fastChargeWeight ν * B l = fastChargeWeight ν * |g.clockRow 0 l| +
        (smallLeadPowerWeight S * fastChargeWeight ν) * |F.coefficient (g.leadingNode 0) l| +
        (smallSlopeShiftWeight S * fastChargeWeight ν) * |g.clockRow 1 l| := by
      simp only [hBdef]
      ring
    rw [hBexp]
    linarith
  have hsingle := Finset.single_le_sum
    (s := Finset.univ)
    (f := fun l' : Fin m => B l' / g.leadingCoeff 0)
    (fun l' _ => div_nonneg (hBnonneg l') hA.le)
    (Finset.mem_univ l)
  have hsum : (∑ l' : Fin m, B l' / g.leadingCoeff 0) = smallChargeWeight g / 4 := by
    unfold smallChargeWeight
    rw [hBdef]
    ring
  have hBl : B l ≤ g.leadingCoeff 0 * smallChargeWeight g / 4 := by
    have h1 : B l / g.leadingCoeff 0 ≤ smallChargeWeight g / 4 := by
      rw [← hsum]
      exact hsingle
    have h2 : B l = g.leadingCoeff 0 * (B l / g.leadingCoeff 0) := by
      field_simp
    rw [h2]
    calc g.leadingCoeff 0 * (B l / g.leadingCoeff 0) ≤
          g.leadingCoeff 0 * (smallChargeWeight g / 4) :=
          mul_le_mul_of_nonneg_left h1 hA.le
      _ = g.leadingCoeff 0 * smallChargeWeight g / 4 := by ring
  rw [hidx]
  rw [smallSlot_charge_at_lead]
  have hstep : |smallSlotExponent g ν .charge l| ≤
      (fastChargeWeight ν * g.leadingCoeff 0) * (smallChargeWeight g / 4) := by
    calc |smallSlotExponent g ν .charge l| ≤ fastChargeWeight ν * B l := hbound
      _ ≤ fastChargeWeight ν * (g.leadingCoeff 0 * smallChargeWeight g / 4) :=
          mul_le_mul_of_nonneg_left hBl hw.le
      _ = (fastChargeWeight ν * g.leadingCoeff 0) * (smallChargeWeight g / 4) := by ring
  have hquarter : smallChargeWeight g / 4 ≤ smallFinalWeight g := by
    have h1 : 0 ≤ smallChargeWeight g := smallChargeWeight_nonneg g
    linarith [smallChargeWeight_le_final g]
  have hbase : 0 ≤ fastChargeWeight ν * g.leadingCoeff 0 := by positivity
  calc |smallSlotExponent g ν .charge l|
      ≤ (fastChargeWeight ν * g.leadingCoeff 0) * (smallChargeWeight g / 4) := hstep
    _ ≤ (fastChargeWeight ν * g.leadingCoeff 0) * smallFinalWeight g :=
        mul_le_mul_of_nonneg_left hquarter hbase
    _ = smallFinalWeight g * (fastChargeWeight ν * g.leadingCoeff 0) := by ring

private theorem smallSlot_ratio_bound {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {ν : ℝ} (hν : 0 ≤ ν) (hcharge : ν ∈ smallChargeSet S)
    (s : FastSlotIndex g) (hT : flagFirstIndex (smallSlotExponent g ν s.1) < m) (l : Fin m)
    (hl : flagFirstIndex (smallSlotExponent g ν s.1) < l.val) :
    |smallSlotExponent g ν s.1 l| ≤
      smallFinalWeight g * smallSlotExponent g ν s.1
        ⟨flagFirstIndex (smallSlotExponent g ν s.1), hT⟩ := by
  rcases s with ⟨s, hs⟩
  by_cases hq : s = .charge
  · subst hq
    exact smallSlot_ratio_charge g hν hcharge hT l hl
  · have heq : smallSlotExponent g ν s = fastSlotExponent g (smallOmega S : ℝ) 1 s := by
      rw [smallSlotExponent_eq_fast g ν hq]
      exact fastSlotExponent_eq_one g _ _ hq
    have hT' : flagFirstIndex (fastSlotExponent g (smallOmega S : ℝ) 1 s) < m := by
      rw [← heq]
      exact hT
    have hl' : flagFirstIndex (fastSlotExponent g (smallOmega S : ℝ) 1 s) < l.val := by
      rw [← heq]
      exact hl
    have h := smallExtraSlot_ratio g ⟨s, hs⟩ l hT' hl'
    have e1 : (⟨flagFirstIndex (smallSlotExponent g ν s), hT⟩ : Fin m) =
        ⟨flagFirstIndex (fastSlotExponent g (smallOmega S : ℝ) 1 s), hT'⟩ := by
      have hf : flagFirstIndex (smallSlotExponent g ν s) =
          flagFirstIndex (fastSlotExponent g (smallOmega S : ℝ) 1 s) := by rw [heq]
      apply Fin.ext
      exact hf
    rw [e1, heq]
    exact h


/- Construction. Radius: `Metric.isOpen_iff` on `(fastChartData A).ordinaryDomain` at the germ, shrunk (by
continuity of `fastCoefficientPoint (fastChartData A)` at the germ) so that `coefficient_cover` holds on
`Metric.ball germ (2 * radius)`: at the real germ the coefficient point is the complexified layout of the bounded
arguments at `b`, which lies in the certificate's admitted box inside `mixedCoefficientBox` with radii
`C.amplitude`, `C.inputRadius`, `C.parameterSlack`, at most `mixedRoomFraction · G.amplitude` etc. by `hC`;
`smallCoefficientRoom G = mixedSmallCoefficientRoom G (128 β)` has radii `2 G.amplitude/(128 β) =
mixedRoomFraction · G.amplitude` (`β = mixedContourBase`), so the germ lies in it. Box:
`((fastChartData A).restrict radius _).ordinaryDomain ∩ Metric.ball germ (radius / 2)`. Backgrounds: bound on the
compact closed ball of radius `2 radius` (inside the chart domain by `ball_inside`), sup over the finitely many `l`.
`cutoff = A_P/A_R · exp(-3B) / 4096`, `gevrey = A_P/A_R · exp(-3B) · geometricGevreyCutoff (mixedSmallRatioRadius
S) G.ratio / 64` (positive by `g.leading_pos`, `geometricGevrey_parameter_facts`, `mixedSmallRatioRadius` and
`G.ratio` positive), `slot = min (1/16) (1/(8 (1 + Σ ‖θ‖)))`.

`finalConstant = 1 + (1 + X)^m / F.coefficient ratioNode retirementNode` with
`X = max 1 (max (smallExtraWeight g) (smallChargeWeight g))`: the triangular solve over the leading index of the
slot exponents bounds the inverse-slot degree of a matching multi-index by a constant times the size of the label's
entries before `σ(k)+1`, at the actual charges only (`ν ∈ smallChargeSet S`). Writing `f(t)` for the first index of
the slot exponent `e_t` and `s_l = ∑_{f(t) = l} β_t e_t(l) ≥ 0`, the matching equations give
`s_l ≤ |α_l| + X ∑_{l' < l} s_{l'}`, whence `s_l ≤ (1+X)^l ∑_{l' ≤ l} |α_{l'}|` for `l ≤ σ(k)`; the inverse slot
has `f = retirementNode` and leading entry `F.coefficient ratioNode retirementNode`. The ratio bound `X` is uniform
in the charge: the non-charge slots do not depend on `ν` (`smallExtraWeight`), and for the charge slot
`ν = 0` or `ν` a positive tree charge, whose gap cost `(T.cost gap).1` is a sum of the finitely many rational
left/right costs of `S` (`OrderedMixedTree.cost`, `mixedMainCost` at `c₀ = 0`) and so lies in `(1/q) ℤ` for their
common denominator `q = mixedRateDenominator S`; a positive one is at least `1/q`, which bounds the two charge-slot
parameters `smallLeadPower` and `mixedSmallSlopeShift` against `fastChargeWeight ν`. -/
/-- The constants of the small-damping pre-chart exist. Source: `08-mixed.tex:525–553,755–768,1138–1183`. -/
theorem exists_mixedSmallConstants (G : MixedTreeCoefficients S) (I : MixedSmallInputs G)
    (hC : (mixedTreeSize G).Compatible C) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) : Nonempty (MixedSmallConstants g G) := by
  classical
  let Y := fastChartData A
  let germ : ComplexSpace n := fun j => (b j : ℂ)
  have hgerm : germ ∈ Y.ordinaryDomain := germ_mem_mixedChartData_ordinaryDomain Y
  have hordinaryOpen : IsOpen Y.ordinaryDomain := by
    unfold MixedChartData.ordinaryDomain
    exact (((fastExtension D).domain_open.inter (Y.clock 0).domain_open).inter
      (Y.clock 1).domain_open).inter (isOpen_iInter_of_finite fun j => (Y.bounded j).domain_open)
  obtain ⟨δd₀, hδd₀, hballd₀⟩ := Metric.isOpen_iff.mp hordinaryOpen germ hgerm
  obtain ⟨δi, hδi, hclockIm⟩ := exists_clock_im_small_radius A
  obtain ⟨δd, hδd, hballd, hδdi⟩ : ∃ δd : ℝ, 0 < δd ∧ Metric.ball germ δd ⊆ Y.ordinaryDomain ∧ δd ≤ δi :=
    ⟨min δd₀ δi, lt_min hδd₀ hδi, (Metric.ball_subset_ball (min_le_left _ _)).trans hballd₀, min_le_right _ _⟩

  have hroomOpen : IsOpen (smallCoefficientRoom G) := by
    let rA := 2 * G.amplitude / (128 * mixedContourBase (mixedRoomData S))
    let rI := 2 * G.inputRadius / (128 * mixedContourBase (mixedRoomData S))
    let rP := 2 * G.parameterRadius / (128 * mixedContourBase (mixedRoomData S))
    have h1 : Continuous (fun x : MixedCoefficientPoint S => ‖x.1‖) :=
      continuous_norm.comp continuous_fst
    have h2 : Continuous (fun x : MixedCoefficientPoint S => ‖x.2.1‖) :=
      continuous_norm.comp (continuous_fst.comp continuous_snd)
    have h3 : Continuous (fun x : MixedCoefficientPoint S =>
        ‖x.2.2.1 - (S.stateCenter : ℂ)‖) :=
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).sub continuous_const).norm
    have h4 : Continuous (fun x : MixedCoefficientPoint S =>
        ‖x.2.2.2 - complexify S.parameterCenter‖) :=
      ((continuous_snd.comp (continuous_snd.comp continuous_snd)).sub continuous_const).norm
    have heq : smallCoefficientRoom G =
        {x | ‖x.1‖ < rA} ∩ ({x | ‖x.2.1‖ < rA} ∩
          ({x | ‖x.2.2.1 - (S.stateCenter : ℂ)‖ < rI} ∩
            {x | ‖x.2.2.2 - complexify S.parameterCenter‖ < rP})) := by
      ext x
      simp [smallCoefficientRoom, mixedSmallCoefficientRoom, mixedCoefficientBox, rA, rI, rP,
        and_assoc]
    rw [heq]
    exact (isOpen_lt h1 continuous_const).inter ((isOpen_lt h2 continuous_const).inter
      ((isOpen_lt h3 continuous_const).inter (isOpen_lt h4 continuous_const)))
  have hcenter : fastCoefficientPoint Y germ ∈ smallCoefficientRoom G := by
    simpa [germ, Y] using germ_fastCoefficientPoint_mem_smallCoefficientRoom G hC
  have hboundedDomain (j : Fin a) : germ ∈ (Y.bounded j).domain := by
    exact hgerm.2 ((Y.bounded j).domain) (Set.mem_range_self j)
  have hvalues : ContinuousAt (fun w : ComplexSpace n => fun j : Fin a => (Y.bounded j).value w) germ := by
    apply continuousAt_pi.mpr
    intro j
    exact (Y.bounded j).analytic germ (hboundedDomain j) |>.continuousAt
  have hlayoutContinuous : Continuous fun y : ComplexSpace a => mixedComplexLayout C y := by
    unfold mixedComplexLayout
    fun_prop
  have hpointContinuous : ContinuousAt (fastCoefficientPoint Y) germ := by
    unfold fastCoefficientPoint
    exact continuousAt_snd.comp (hlayoutContinuous.continuousAt.comp hvalues)
  have hpreimage : (fastCoefficientPoint Y) ⁻¹' smallCoefficientRoom G ∈ 𝓝 germ :=
    hpointContinuous.preimage_mem_nhds (hroomOpen.mem_nhds hcenter)
  obtain ⟨δc, hδc, hballc⟩ := Metric.mem_nhds_iff.mp hpreimage

  let radius := min (δd / 8) (δc / 4)
  have hradius : 0 < radius := by
    dsimp [radius]
    exact lt_min (by positivity) (by positivity)
  have h4radius : 4 * radius ≤ δd := by
    dsimp [radius]
    have hmin : min (δd / 8) (δc / 4) ≤ δd / 8 := min_le_left _ _
    linarith
  have h2radius : 2 * radius ≤ δc := by
    dsimp [radius]
    have hmin : min (δd / 8) (δc / 4) ≤ δc / 4 := min_le_right _ _
    linarith
  have hballInside : Metric.ball germ (4 * radius) ⊆ Y.ordinaryDomain :=
    (Metric.ball_subset_ball h4radius).trans hballd
  have hcoefficientCover : ∀ w ∈ Metric.ball germ (2 * radius),
      fastCoefficientPoint Y w ∈ smallCoefficientRoom G := by
    intro w hw
    apply hballc
    exact Metric.ball_subset_ball h2radius hw

  have hclosedOrdinary : Metric.closedBall germ (2 * radius) ⊆ Y.ordinaryDomain := by
    intro w hw
    apply hballInside
    apply Metric.mem_ball.mpr
    have hdist := Metric.mem_closedBall.mp hw
    have hlt : 2 * radius < 4 * radius := by linarith [hradius]
    exact lt_of_le_of_lt hdist hlt
  have hclosedExtension : Metric.closedBall germ (2 * radius) ⊆ (fastExtension D).domain := by
    intro w hw
    exact (hclosedOrdinary hw).1.1.1
  let closedChartBall := Metric.closedBall germ (2 * radius)
  have hcompact : IsCompact closedChartBall := isCompact_closedBall _ _
  have hbackgroundContinuous (l : Fin m) :
      ContinuousOn (fun w => (fastExtension D).background w l) closedChartBall :=
    ((fastExtension D).background_analytic l).continuousOn.mono hclosedExtension
  let backgroundBounds : Fin m → ℝ := fun l =>
    Classical.choose (hcompact.exists_bound_of_continuousOn (hbackgroundContinuous l))
  have hbackgroundBounds (l : Fin m) (w : ComplexSpace n) (hw : w ∈ closedChartBall) :
      ‖(fastExtension D).background w l‖ ≤ backgroundBounds l :=
    Classical.choose_spec (hcompact.exists_bound_of_continuousOn (hbackgroundContinuous l)) w hw
  let backgroundBound : ℝ := ∑ l : Fin m, max 0 (backgroundBounds l)
  have hbackgroundBound (l : Fin m) (w : ComplexSpace n) (hw : w ∈ closedChartBall) :
      ‖(fastExtension D).background w l‖ ≤ backgroundBound := by
    calc
      ‖(fastExtension D).background w l‖ ≤ backgroundBounds l := hbackgroundBounds l w hw
      _ ≤ max 0 (backgroundBounds l) := le_max_right _ _
      _ ≤ ∑ i : Fin m, max 0 (backgroundBounds i) :=
        Finset.single_le_sum (fun i _ => le_max_left 0 _) (Finset.mem_univ l)

  let cutoff : ℝ := (g.leadingCoeff 0 / g.leadingCoeff 1) * Real.exp (-3 * backgroundBound) / 4096
  have hlead0 : 0 < g.leadingCoeff 0 := g.leading_pos 0
  have hlead1 : 0 < g.leadingCoeff 1 := g.leading_pos 1
  have hcutoff : 0 < cutoff := by
    dsimp [cutoff]
    positivity
  have hcutoffSmall : 4096 * cutoff ≤
      g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * backgroundBound) := by
    dsimp [cutoff]
    have : 0 < (4096 : ℝ) := by norm_num
    field_simp
    norm_num

  have hrho : 0 < mixedSmallRatioRadius S := I.disks.radius_positive
  have hlogRatio : 0 < -Real.log G.ratio :=
    neg_pos.mpr (Real.log_neg G.ratio_positive G.ratio_small)
  have hgeometricCutoff : 0 < geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
    unfold geometricGevreyCutoff
    exact lt_min one_pos (by positivity)
  let gevrey : ℝ := (g.leadingCoeff 0 / g.leadingCoeff 1) *
    Real.exp (-3 * backgroundBound) *
      geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio / 64
  have hgevrey : 0 < gevrey := by
    dsimp [gevrey]
    positivity
  have hgevreySmall : 64 * gevrey * Real.exp (3 * backgroundBound) ≤
      g.leadingCoeff 0 / g.leadingCoeff 1 *
        geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
    have hexp : Real.exp (-3 * backgroundBound) * Real.exp (3 * backgroundBound) = 1 := by
      rw [← Real.exp_add]
      simp
    have heq : 64 * gevrey * Real.exp (3 * backgroundBound) =
        g.leadingCoeff 0 / g.leadingCoeff 1 *
          geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by
      dsimp [gevrey]
      calc
        64 * (g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * backgroundBound) *
            geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio / 64) *
            Real.exp (3 * backgroundBound) =
              (g.leadingCoeff 0 / g.leadingCoeff 1) *
                (Real.exp (-3 * backgroundBound) * Real.exp (3 * backgroundBound)) *
                  geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by ring
        _ = g.leadingCoeff 0 / g.leadingCoeff 1 *
            geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio := by rw [hexp]; ring
    exact le_of_eq heq
  let thetaSum := ∑ s : FastSlotIndex g,
    (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)
  let slot : ℝ := min (1 / 16) (1 / (8 * (1 + thetaSum)))
  have hthetaNonneg : 0 ≤ thetaSum := by
    dsimp [thetaSum]
    positivity
  have hslot : 0 < slot := by
    dsimp [slot]
    apply lt_min
    · norm_num
    · apply div_pos one_pos
      linarith
  have hslotLe : slot ≤ 1 / 16 := by
    dsimp [slot]
    exact min_le_left _ _
  have hslotSmall : slot * (1 + thetaSum) ≤ 1 / 8 := by
    dsimp [slot]
    calc
      min (1 / 16) (1 / (8 * (1 + thetaSum))) * (1 + thetaSum) ≤
          (1 / (8 * (1 + thetaSum))) * (1 + thetaSum) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith [hthetaNonneg])
      _ = 1 / 8 := by field_simp

  let box : Set (ComplexSpace n) :=
    (Y.restrict radius hradius).ordinaryDomain ∩ Metric.ball germ (radius / 2)
  have hrestrictEq : (Y.restrict radius hradius).ordinaryDomain =
      Y.ordinaryDomain ∩ Metric.ball (complexify b) radius := by
    ext w
    exact MixedChartData.mem_restrict_ordinaryDomain Y radius hradius
  have hrestrictOpen : IsOpen (Y.restrict radius hradius).ordinaryDomain := by
    rw [hrestrictEq]
    exact hordinaryOpen.inter Metric.isOpen_ball
  have hboxOpen : IsOpen box := by
    dsimp [box]
    exact hrestrictOpen.inter Metric.isOpen_ball
  have hboxGerm : germ ∈ box := by
    dsimp [box]
    exact ⟨(MixedChartData.mem_restrict_ordinaryDomain Y radius hradius).2
        ⟨hgerm, Metric.mem_ball_self hradius⟩,
      Metric.mem_ball_self (by positivity)⟩
  have hboxSub : box ⊆ (Y.restrict radius hradius).ordinaryDomain ∩ Metric.ball germ radius := by
    intro w hw
    exact ⟨hw.1, (Metric.ball_subset_ball (by linarith [hradius]) hw.2)⟩
  have hboxInner : box ⊆ Metric.ball germ (radius / 2) := fun _ hw => hw.2
  have hboxBackground : ∀ w ∈ box, ∀ l, ‖(fastExtension D).background w l‖ ≤ backgroundBound := by
    intro w hw l
    have hwclosed : w ∈ closedChartBall := by
      apply Metric.mem_closedBall.mpr
      exact (Metric.mem_ball.mp hw.2).le.trans (by linarith [hradius])
    exact hbackgroundBound l w hwclosed
  have hballBackground : ∀ w ∈ closedChartBall, ∀ l,
      ‖(fastExtension D).background w l‖ ≤ backgroundBound := by
    intro w hw l
    exact hbackgroundBound l w hw

  let X : ℝ := smallFinalWeight g
  have hX : 1 ≤ X := one_le_smallFinalWeight g
  let Kf : ℝ := 1 + (1 + X) ^ m / F.coefficient g.ratioNode g.retirementNode
  have hretpos : 0 < F.coefficient g.ratioNode g.retirementNode := g.retirement_pos
  have hKf : 0 < Kf := by
    have hpow : (0:ℝ) < (1 + X) ^ m := pow_pos (by linarith) m
    have hdiv : (0:ℝ) < (1 + X) ^ m / F.coefficient g.ratioNode g.retirementNode :=
      div_pos hpow hretpos
    dsimp [Kf]
    linarith

  refine ⟨{
    radius := radius
    radius_pos := hradius
    ball_inside := hballInside
    box := box
    box_open := hboxOpen
    germ_mem_box := hboxGerm
    box_sub := hboxSub
    box_inner := hboxInner
    clock_im_small := fun w hw j =>
      hclockIm w (Metric.ball_subset_ball (by linarith [h4radius, hδdi, hradius]) (hboxInner hw)) j
    backgroundBound := backgroundBound
    box_background := hboxBackground
    ball_background := hballBackground
    cutoff := cutoff
    cutoff_pos := hcutoff
    cutoff_small := hcutoffSmall
    gevrey := gevrey
    gevrey_pos := hgevrey
    gevrey_small := hgevreySmall
    slot := slot
    slot_pos := hslot
    slot_le := hslotLe
    slot_small := hslotSmall
    coefficient_cover := hcoefficientCover
    finalConstant := Kf
    finalConstant_pos := hKf
    final_dominates := by
      intro ν hν j hj α β hcharge hrj hmatches
      let tInv := (fastPoleRatio g (fastExtension D)).inverseSlot
      let invSlot : FastSlotIndex g := ⟨FastSlot.inverse, by simp [FastSlot.Valid]⟩
      let e : Fin (Fintype.card (FastSlotIndex g)) → Space m :=
        fun t => smallSlotExponent g ν ((fastSlotEquiv g).symm t).1
      have hrm : g.retirementNode.val < m := by omega
      have hinvcoe : ((fastSlotEquiv g).symm tInv).1 = FastSlot.inverse := by
        have h1 : (fastSlotEquiv g).symm tInv = invSlot := by
          rw [show tInv = fastSlotEquiv g invSlot from rfl, Equiv.symm_apply_apply]
        rw [h1]
      have hfirst : flagFirstIndex (e tInv) = g.retirementNode.val := by
        have h1 : e tInv = F.coefficient g.ratioNode := by
          simp only [e, hinvcoe, smallSlotExponent, fastSlotExponent]
        rw [h1]
        exact flagFirstIndex_eq_of_first_nonzero g.retirementNode g.retirement_pos.ne'
          (fun l hl => g.retirement_before l hl)
      have hInvPos : 0 < e tInv ⟨g.retirementNode.val, hrm⟩ := by
        have h1 : e tInv = F.coefficient g.ratioNode := by
          simp only [e, hinvcoe, smallSlotExponent, fastSlotExponent]
        rw [h1]
        exact g.retirement_pos
      have hden : ∀ (p : g.retirementNode.val < m),
          e tInv ⟨g.retirementNode.val, p⟩ = F.coefficient g.ratioNode g.retirementNode := by
        intro p
        have h1 : e tInv = F.coefficient g.ratioNode := by
          simp only [e, hinvcoe, smallSlotExponent, fastSlotExponent]
        rw [h1]
      have hCoeff : ∀ t (ht : flagFirstIndex (e t) < m) (l : Fin m),
          flagFirstIndex (e t) < l.val → |e t l| ≤ X * e t ⟨flagFirstIndex (e t), ht⟩ := by
        intro t ht l hl
        have h := smallSlot_ratio_bound g hν hcharge ((fastSlotEquiv g).symm t) ht l hl
        exact h
      have hmatchesRaw :
          (∀ t, ¬ flagFirstIndex (e t) < j → β t = 0) ∧
          ∀ l : Fin j, ∑ t : Fin (Fintype.card (FastSlotIndex g)),
            (β t : ℝ) * e t ⟨l.val, lt_of_lt_of_le l.isLt hj⟩ = α l := by
        exact hmatches
      have htri := matched_inverse_domination e
        (fun t => smallSlot_exponent_pos g hν ((fastSlotEquiv g).symm t)) hj hrj α β X hX tInv
        hfirst hmatchesRaw hCoeff hInvPos
      have hfin : (β tInv : ℝ) + 1 ≤
          Kf * (1 + ∑ l : Fin j, if l.val < g.retirementNode.val + 1 then |α l| else 0) := by
        have h := htri
        simp only [hden] at h
        simpa [Kf] using h
      simpa using hfin
  }⟩

end Hilbert16.MixedLayers
