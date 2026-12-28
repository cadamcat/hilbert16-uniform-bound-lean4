import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Charge.Chart
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.BinWeightFar
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.BinLog
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.LocalJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightPartition
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueLocal
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
/-! # Local subtraction of a frozen bin extraction -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

variable (X : MixedWeightedChart word A)

theorem weightedValue_eq_diff (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (j : ℕ) (hj : j ≤ m)
    (α : Space j) (p : ℤ) {x : ComplexSpace (n + k)} (hx : x ∈ X.binAnnulus p)
    (h₁ : x ∈ (X.rawPres ν hν s (p - 1)).extractDomain j)
    (h₂ : x ∈ (X.rawPres ν hν s p).extractDomain j)
    (h₃ : x ∈ (X.rawPres ν hν s (p + 1)).extractDomain j) :
    X.weightedValue ν hν s j hj α x =
      (X.rawPres ν hν s (p - 1)).extract j hj α x +
        (((X.weight p x : ℝ) : ℂ) + ((X.weight (p + 1) x : ℝ) : ℂ)) *
            ((X.rawPres ν hν s p).extract j hj α x -
              (X.rawPres ν hν s (p - 1)).extract j hj α x) +
          ((X.weight (p + 1) x : ℝ) : ℂ) *
            ((X.rawPres ν hν s (p + 1)).extract j hj α x -
              (X.rawPres ν hν s p).extract j hj α x) := by
  classical
  have hmem : binModulus X.extension X.binNode x ∈ binOpen p := hx.2
  have hpos : 0 < binModulus X.extension X.binNode x :=
    lt_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) _) hmem.1
  have hsum : ∑ᶠ q : ℤ, X.weight q x = 1 := X.finsum_weight hpos
  have hsupp : Function.support (fun q : ℤ => X.weight q x) ⊆ ({p - 1, p, p + 1} : Finset ℤ) := by
    intro q hq
    by_contra hq'
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hq'
    have hfar : q < p - 1 ∨ p + 1 < q := by omega
    exact hq (by simpa [MixedWeightedChart.weight] using binWeight_eq_zero_of_far hmem hfar)
  have hsum3 : ∑ q ∈ ({p - 1, p, p + 1} : Finset ℤ), X.weight q x = 1 := by
    rw [← finsum_eq_sum_of_support_subset (fun q : ℤ => X.weight q x) hsupp]
    exact hsum
  rw [X.weightedValue_eq_sum ν hν s j hj α p hx]
  rw [Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega),
      Finset.sum_insert (by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega),
      Finset.sum_singleton] at hsum3 ⊢
  have hψ : ((X.weight (p - 1) x : ℝ) : ℂ)
      = 1 - ((X.weight p x : ℝ) : ℂ) - ((X.weight (p + 1) x : ℝ) : ℂ) := by
    have hcast : (1 : ℂ) = ((X.weight (p - 1) x : ℝ) : ℂ) + ((X.weight p x : ℝ) : ℂ) +
        ((X.weight (p + 1) x : ℝ) : ℂ) := by
      have h : ((X.weight (p - 1) x + X.weight p x + X.weight (p + 1) x : ℝ) : ℂ) = 1 := by
        rw [show X.weight (p - 1) x + X.weight p x + X.weight (p + 1) x = 1 from by
          rw [← hsum3]; ring]
        norm_num
      rw [← h]
      push_cast
      ring
    rw [hcast]
    ring
  rw [hψ]
  ring

theorem restrict_extract_eq
    {E : FlagChartExtension D} (P : FlagPresentation E) (ρ : ℝ) (hρ : 0 < ρ)
    (j : ℕ) (hj : j ≤ m) (α : Space j) :
    (P.restrictBall ρ hρ).extract j hj α = P.extract j hj α := by
  funext x
  have hpoint : ∀ x, (P.restrictBall ρ hρ).pointAt j x = P.pointAt j x := by
    intro y
    rfl
  have hshift : ∀ t x, (P.restrictBall ρ hρ).shifted j t x = P.shifted j t x := by
    intro t y
    rfl
  have hmatch : ∀ β, (P.restrictBall ρ hρ).Matches j hj α β = P.Matches j hj α β := by
    intro β
    rfl
  have hvalue : (P.restrictBall ρ hρ).value = P.value := rfl
  unfold FlagPresentation.extract
  apply finsum_congr
  intro β
  rw [hmatch β, hvalue, hpoint x]
  simp only [hshift]
  rfl

theorem raw_extract_eq
    (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (p : ℤ) (j : Fin m) (α : Space j.val) :
    (X.rawPres ν hν stage p).extract j.val j.isLt.le α =
      (X.pres ν hν stage p).extract j.val j.isLt.le α := by
  exact restrict_extract_eq (X.pres ν hν stage p)
    X.radius X.radius_pos j.val j.isLt.le α

/-- Only the two neighbouring-bin differences enter an independent defect of the
weighted extraction. -/
theorem weighted_independent_defect (ν : ℝ) (hν : 0 ≤ ν) (stage : Bool)
    (j : Fin m) (α : Space j.val) (p : ℤ) (x : ComplexSpace (n + k))
    (hx : x ∈ X.binAnnulus p)
    (hminus : x ∈ (X.rawPres ν hν stage (p - 1)).extractDomain j.val)
    (hmid : x ∈ (X.rawPres ν hν stage p).extractDomain j.val)
    (hplus : x ∈ (X.rawPres ν hν stage (p + 1)).extractDomain j.val)
    (w : List (ComplexDerivativeSlot (n + k))) (i : Fin (n + k))
    (Mw Md : ℝ) (hMw : 0 ≤ Mw) (hMd : 0 ≤ Md)
    (hweight : ∀ q : ℤ, ∀ v : List (ComplexDerivativeSlot (n + k)),
      v.length ≤ w.length + 1 →
      ‖complexIndependentJet v (fun y => (X.weight q y : ℂ)) x‖ ≤ Mw)
    (hleft : ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ w.length + 1 →
      ‖complexIndependentJet v (fun y =>
        (X.rawPres ν hν stage p).extract j.val j.isLt.le α y -
          (X.rawPres ν hν stage (p - 1)).extract j.val j.isLt.le α y) x‖ ≤ Md)
    (hright : ∀ v : List (ComplexDerivativeSlot (n + k)), v.length ≤ w.length + 1 →
      ‖complexIndependentJet v (fun y =>
        (X.rawPres ν hν stage (p + 1)).extract j.val j.isLt.le α y -
          (X.rawPres ν hν stage p).extract j.val j.isLt.le α y) x‖ ≤ Md) :
    ‖inputDefect i (complexIndependentJet w
        (X.weightedValue ν hν stage j.val j.isLt.le α)) x‖ ≤
      6 * correctionProductConstant w i * Mw * Md := by
  let f₀ := (X.rawPres ν hν stage (p - 1)).extract j.val j.isLt.le α
  let f₁ := (X.rawPres ν hν stage p).extract j.val j.isLt.le α
  let f₂ := (X.rawPres ν hν stage (p + 1)).extract j.val j.isLt.le α
  let U := X.binAnnulus p ∩
    (((X.rawPres ν hν stage (p - 1)).extractDomain j.val ∩
      (X.rawPres ν hν stage p).extractDomain j.val) ∩
      (X.rawPres ν hν stage (p + 1)).extractDomain j.val)
  have hU : IsOpen U := (isOpenBinAnnulus X p).inter
    ((((X.rawPres ν hν stage (p - 1)).isOpen_extractDomain j.val).inter
      ((X.rawPres ν hν stage p).isOpen_extractDomain j.val)).inter
        ((X.rawPres ν hν stage (p + 1)).isOpen_extractDomain j.val))
  have hxU : x ∈ U := ⟨hx, ⟨⟨hminus, hmid⟩, hplus⟩⟩
  have ha₀ : AnalyticOnNhd ℂ f₀ U :=
    ((X.rawPres ν hν stage (p - 1)).analyticOnNhd_extract j.val j.isLt.le α).mono
      (fun _ hy => hy.2.1.1)
  have ha₁ : AnalyticOnNhd ℂ f₁ U :=
    ((X.rawPres ν hν stage p).analyticOnNhd_extract j.val j.isLt.le α).mono
      (fun _ hy => hy.2.1.2)
  have ha₂ : AnalyticOnNhd ℂ f₂ U :=
    ((X.rawPres ν hν stage (p + 1)).analyticOnNhd_extract j.val j.isLt.le α).mono
      (fun _ hy => hy.2.2)
  have hs₀ : ContDiffOn ℝ (⊤ : ℕ∞) f₀ U :=
    (ha₀.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have hs₁ : ContDiffOn ℝ (⊤ : ℕ∞) f₁ U :=
    (ha₁.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have hs₂ : ContDiffOn ℝ (⊤ : ℕ∞) f₂ U :=
    (ha₂.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have hW (q : ℤ) : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (X.weight q y : ℂ)) U :=
    (contDiffWeightOnBinAnnulus X q p).mono Set.inter_subset_left
  have hlocal : EqOn (X.weightedValue ν hν stage j.val j.isLt.le α)
      (fun y => f₀ y + (X.weight p y : ℂ) * (f₁ y - f₀ y) +
        (X.weight (p + 1) y : ℂ) * (f₂ y - f₀ y)) U := by
    intro y hy
    rw [weightedValue_eq_diff X ν hν stage j.val j.isLt.le α p
      hy.1 hy.2.1.1 hy.2.1.2 hy.2.2]
    dsimp [f₀, f₁, f₂]
    ring
  apply correction_defect_bound hU hxU
    (X.weightedValue ν hν stage j.val j.isLt.le α) f₀
    (fun y => (X.weight p y : ℂ)) (fun y => (X.weight (p + 1) y : ℂ))
    (fun y => f₁ y - f₀ y) (fun y => f₂ y - f₀ y)
    hlocal ha₀ (hW p) (hW (p + 1)) (hs₁.sub hs₀) (hs₂.sub hs₀)
    w i Mw Md hMw hMd (hweight p) (hweight (p + 1)) hleft
  intro v hv
  have heq : (fun y => f₂ y - f₀ y) =
      fun y => (f₁ y - f₀ y) + (f₂ y - f₁ y) := by
    funext y
    ring
  rw [heq, jet_add hU (hs₁.sub hs₀) (hs₂.sub hs₁) v hxU]
  exact (norm_add_le _ _).trans (by linarith [hleft v hv, hright v hv])

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
