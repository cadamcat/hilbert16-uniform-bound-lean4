import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthDefect
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.EarlyCoordinates
import Hilbert16.MixedLayers.Weighted.Pending.DefectBound.LocalJetBound
import Hilbert16.MixedLayers.Weighted.Pending.WeightedDomainOpen
import Hilbert16.MixedLayers.Weighted.Pending.WeightedJetIdentity
import Hilbert16.MixedLayers.Weighted.Pending.WeightedValueSmooth
import Hilbert16.MixedLayers.Weighted.Plan
import Hilbert16.MixedLayers.Weighted.Raw
import Hilbert16.MixedLayers.Weighted.RawJet
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.PacketCalculus.TriangularAnalytic
/-! # From independent weighted defects to evaluated path defects -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

theorem test_room_isOpen {Rw : PacketRequest m n k b} (T : PacketTest F n b Rw)
    (sign : Bool) (j : Fin m) : IsOpen (T.geometry.room sign j).domain := by
  have height : Continuous (signedHeight sign) := continuous_const.mul Complex.continuous_im
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt ((T.geometry.room sign j).continuous_lower.comp Complex.continuous_re) height).inter
      (isOpen_lt height ((T.geometry.room sign j).continuous_upper.comp Complex.continuous_re)))

/-- A common independent bound and a retained input-derivative budget control both
independent and path defects of the actual evaluated weighted label. -/
theorem evaluated_defect_le (X : MixedWeightedChart word A) (array : PairedArray m n b)
    {Rw : PacketRequest m n k b} (T : PacketTest F n b Rw)
    (seed E' : PacketEvaluation ((X.jet array).toCore X.nodes_pos) T)
    (hE : ChartReevaluation (X.jet array) X.nodes_pos T seed E')
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hmem : Rw.RequestedMainLabel sign ⟨j.castSucc, α⟩) (hp : X.LabelWeighted array sign j α)
    (hν : 0 ≤ X.charge α) (w : List (ComplexDerivativeSlot (n + k)))
    (direction : DefectDirection (n + k)) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain)
    (admitted : z ∈ E'.domain sign ⟨j.castSucc, α⟩)
    (B Pd W : ℝ) (Nd : ℕ) (hB : 0 ≤ B) (hPd : 0 ≤ Pd) (hW : 1 ≤ W)
    (hbound : ∀ t : Fin (n + k),
      ‖inputDefect t (complexIndependentJet w
        (X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α))
          (T.input z)‖ ≤ B)
    (hderiv : ∀ t : Fin (n + k), (∀ q : Fin k, t = Fin.natAdd n q → j ≤ F.freeNode q) →
      ‖deriv T.input z t‖ ≤ Pd * W ^ Nd) :
    ‖liftedDefect (E'.raw sign ⟨j.castSucc, α⟩) w direction z‖ ≤
      (1 + ((n + k : ℕ) : ℝ) * Pd) * B * W ^ Nd := by
  let f := X.weightedValue (X.charge α) hν (bandStage X.binNode j.val) j.val j.isLt.le α
  let G := complexIndependentJet w f
  let x := T.input z
  have hjet := (X.weighted_jet_eq array hE hmem hp admitted).1 hν
  have heval (t : Fin (n + k)) :
      liftedDefect (E'.raw sign ⟨j.castSucc, α⟩) w (.independent t) z = inputDefect t G x := by
    change (E'.raw sign ⟨j.castSucc, α⟩).jet ((t, true) :: w) z -
      Complex.I * (E'.raw sign ⟨j.castSucc, α⟩).jet ((t, false) :: w) z = _
    rw [hjet.2, hjet.2]
    rfl
  have hW0 : 0 ≤ W := zero_le_one.trans hW
  have hpow0 : 0 ≤ W ^ Nd := pow_nonneg hW0 _
  have hpow1 : 1 ≤ W ^ Nd := one_le_pow₀ hW
  have hcoef : 1 ≤ 1 + ((n + k : ℕ) : ℝ) * Pd := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (n + k)) hPd]
  have hcoef0 : 0 ≤ 1 + ((n + k : ℕ) : ℝ) * Pd := zero_le_one.trans hcoef
  cases direction with
  | independent t =>
    rw [heval t]
    apply (hbound t).trans
    calc
      B ≤ (1 + ((n + k : ℕ) : ℝ) * Pd) * B := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hB
      _ ≤ (1 + ((n + k : ℕ) : ℝ) * Pd) * B * W ^ Nd := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow1 (mul_nonneg hcoef0 hB)
  | path =>
    let U := X.weightedDomain (X.charge α) hν (bandStage X.binNode j.val) j.val
    have hU : IsOpen U := X.isOpen_weightedDomain _ hν _ _
    have hf : ContDiffOn ℝ (⊤ : ℕ∞) f U := X.contDiffOn_weightedValue _ hν _ _ _ _
    have hG : DifferentiableAt ℝ G x :=
      ((jet_smooth hU hf w).contDiffAt (hU.mem_nhds hjet.1)).differentiableAt (by simp)
    have hinput : DifferentiableAt ℂ T.input z :=
      (_root_.Hilbert16.PacketCalculus.PacketTest.input_analyticAt T
        (T.room_ordinary_range hz).1 (T.geometry.path_domain sign j hz)).differentiableAt
    have heq : (E'.raw sign ⟨j.castSucc, α⟩).jet w =ᶠ[𝓝 z] G ∘ T.input := by
      filter_upwards [(E'.domain_open sign ⟨j.castSucc, α⟩).mem_nhds admitted] with y hy
      exact ((X.weighted_jet_eq array hE hmem hp hy).1 hν).2 w
    have hslots (t : Fin (n + k)) (hne : inputDefect t G x ≠ 0) :
        ‖deriv T.input z t‖ ≤ Pd * W ^ Nd := by
      apply hderiv t
      intro q ht
      by_contra hnot
      have hq : (F.freeNode q).val < j.val := Fin.lt_def.mp (lt_of_not_ge hnot)
      have hzero := lifted_early_defect_zero (E'.raw sign ⟨j.castSucc, α⟩)
        (fun q : Fin k => (F.freeNode q).val) j.val
        (((X.jet array).toCore X.nodes_pos).raw_independent sign ⟨j.castSucc, α⟩)
        q hq w z admitted
      apply hne
      rw [ht, ← heval (Fin.natAdd n q)]
      exact hzero
    have hpath := path_norm_le_supported hG hinput B (Pd * W ^ Nd) hB
      (mul_nonneg hPd hpow0) hbound hslots
    change ‖fderiv ℝ ((E'.raw sign ⟨j.castSucc, α⟩).jet w) z Complex.I -
      Complex.I * fderiv ℝ ((E'.raw sign ⟨j.castSucc, α⟩).jet w) z 1‖ ≤ _
    rw [path_operator_congr heq]
    apply hpath.trans
    nlinarith [mul_nonneg hB hpow0]

end Hilbert16.MixedLayers.MixedWeightedChart.DefectBoundAux
