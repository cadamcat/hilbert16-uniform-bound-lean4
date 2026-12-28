import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorDisks
import Hilbert16.Blueprint.FlagCalculus.PacketStartRestriction
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomDriftVertical
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersalDefs
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.ChartEvaluation
import Hilbert16.OneRateLayers.PathSupply.ChartLogs
import Hilbert16.OneRateLayers.PathSupply.ChartRooms
import Hilbert16.OneRateLayers.PathSupply.Context
import Hilbert16.OneRateLayers.PathSupply.Continuation
import Hilbert16.OneRateLayers.PathSupply.Pending.BandCompatibleConst
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartFamilyEvaluation
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartPathDerivBound
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryChartCut
import Hilbert16.OneRateLayers.PathSupply.Pending.LateOrdinaryTest
import Hilbert16.OneRateLayers.PathSupply.Pending.PathThreshold
import Hilbert16.OneRateLayers.PathSupply.Pending.SingleTestFamily
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedTestStartRestriction
import Hilbert16.OneRateLayers.PathSupply.RetainedContours
/-! # Retained collars and windows of selected chart-state continuations -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}
  {A : PrimitiveFlagMap model C} {word : List (Fin a)} {array : PairedArray m n b}
  {E : FlagChartExtension C}

private theorem enteringExceptional_nonneg_local (P : FreePath F) (j : Fin m) :
    0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with h
  · unfold FreePath.exceptional
    split
    · norm_num
    · rename_i x hx
      exact Real.log_nonneg (by have hp := P.uncapped_positive _ x hx; linarith)
  · exact le_rfl

private def PathEstimates.enlargeConstant {P : FreePath F}
    {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start M : ℝ}
    (H : PathEstimates P D N width start) (hM : H.constant ≤ M) :
    PathEstimates P D N width start := by
  have hMpos : 0 < M := lt_of_lt_of_le H.constant_positive hM
  have hgapFactor : ∀ i j u, i < j → start < u →
      0 < (P.referenceLog i u - P.referenceLog j u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ H.polylogPower := by
    intro i j u hij hu
    have hd := H.rate_order i j u hij hu
    have hg := H.gaps i j u hij hu
    have hpos : 0 < H.constant * (P.referenceLog i u - P.referenceLog j u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ H.polylogPower := by
      exact lt_of_lt_of_le (sub_pos.mpr hd) hg.2
    have hpos' : 0 < H.constant * ((P.referenceLog i u - P.referenceLog j u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ H.polylogPower) := by
      nlinarith [hpos]
    exact (mul_pos_iff_of_pos_left H.constant_positive).mp hpos'
  refine {
    H with
    constant := M
    constant_positive := hMpos
    first_bounds := ?_
    gaps := ?_
    adjacent_speed := ?_
    jets := ?_
    gap_jets := ?_
    vertical_jets := ?_
    vertical_gap_jets := ?_
    free_jets := ?_
    exceptional := ?_
    exceptional_speed := ?_
  }
  · intro i u hu
    obtain ⟨hlo, hhi⟩ := H.first_bounds i u hu
    have hr := (H.positive i u hu).1
    have hlog : 0 ≤ Real.log (P.referenceLog i u) := Real.log_nonneg (by linarith [hr])
    have hfactor : 0 ≤ P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := by
      have hbase : 0 ≤ 1 + Real.log (P.referenceLog i u) := by linarith
      exact mul_nonneg (by linarith [hr]) (pow_nonneg hbase _)
    refine ⟨hlo, ?_⟩
    calc
      P.rate i u ≤ H.constant * (P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower) := by nlinarith [hhi]
      _ ≤ M * (P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := by ring
  · intro i j u hij hu
    obtain ⟨hlo, hhi⟩ := H.gaps i j u hij hu
    refine ⟨hlo, ?_⟩
    calc
      P.rate i u - P.rate j u ≤ H.constant *
          ((P.referenceLog i u - P.referenceLog j u) *
            (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ H.polylogPower) := by
        nlinarith [hhi]
      _ ≤ M * ((P.referenceLog i u - P.referenceLog j u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ H.polylogPower) :=
        mul_le_mul_of_nonneg_right hM (hgapFactor i j u hij hu).le
      _ = M * (P.referenceLog i u - P.referenceLog j u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ H.polylogPower := by ring
  · intro i hi u hu
    have h := H.adjacent_speed i hi u hu
    have hr := (H.positive ⟨i.val + 1, hi⟩ u hu).2
    exact h.trans (mul_le_mul_of_nonneg_right hM hr.le)
  · intro i r u hr hrN hu
    have h := H.jets i r u hr hrN hu
    have hlog : 0 ≤ Real.log (P.referenceLog i u) :=
      Real.log_nonneg (by linarith [(H.positive i u hu).1])
    have hfactor : 0 ≤ P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := by
      have hbase : 0 ≤ 1 + Real.log (P.referenceLog i u) := by linarith
      exact mul_nonneg (by linarith [(H.positive i u hu).1]) (pow_nonneg hbase _)
    calc
      ‖realJet r (fun v => (P.referenceLog i v : ℂ)) u‖ ≤ H.constant *
          (P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower) := by
        nlinarith [h]
      _ ≤ M * (P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := by ring
  · intro i j r u hij hr hrN hu
    have h := H.gap_jets i j r u hij hr hrN hu
    have hfactor := (hgapFactor i j u hij hu).le
    calc
      ‖realJet r (fun v => ((P.referenceLog i v - P.referenceLog j v : ℝ) : ℂ)) u‖ ≤
          H.constant * ((P.referenceLog i u - P.referenceLog j u) *
            (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ H.polylogPower) := by
        nlinarith [h]
      _ ≤ M * ((P.referenceLog i u - P.referenceLog j u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ H.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * (P.referenceLog i u - P.referenceLog j u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog j u)) ^ H.polylogPower := by ring
  · intro sign j i r z hji h1 h2 hz
    have h := H.vertical_jets sign j i r z hji h1 h2 hz
    have href := (H.positive i z.re (hz.1)).1
    have hlog : 0 ≤ Real.log (P.referenceLog i z.re) := Real.log_nonneg (by linarith [href])
    have hfactor : 0 ≤ P.referenceLog i z.re *
        (1 + Real.log (P.referenceLog i z.re)) ^ H.polylogPower := by
      have hbase : 0 ≤ 1 + Real.log (P.referenceLog i z.re) := by linarith
      exact mul_nonneg (by linarith [href]) (pow_nonneg hbase _)
    calc
      ‖realJet r (fun v => (D sign j).logarithm i ((z.re : ℂ) + Complex.I * v)) z.im‖ ≤
          H.constant * (P.referenceLog i z.re *
            (1 + Real.log (P.referenceLog i z.re)) ^ H.polylogPower) := by nlinarith [h]
      _ ≤ M * (P.referenceLog i z.re *
          (1 + Real.log (P.referenceLog i z.re)) ^ H.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * P.referenceLog i z.re *
          (1 + Real.log (P.referenceLog i z.re)) ^ H.polylogPower := by ring
  · intro sign j i l r z hji hil h1 h2 hz
    have h := H.vertical_gap_jets sign j i l r z hji hil h1 h2 hz
    have hfactor := (hgapFactor i l z.re hil hz.1).le
    calc
      ‖realJet r (fun v => (D sign j).logarithm i ((z.re : ℂ) + Complex.I * v) -
        (D sign j).logarithm l ((z.re : ℂ) + Complex.I * v)) z.im‖ ≤
          H.constant * ((P.referenceLog i z.re - P.referenceLog l z.re) *
            (1 + Real.log (P.referenceLog i z.re - P.referenceLog l z.re)) ^ H.polylogPower) := by
        nlinarith [h]
      _ ≤ M * ((P.referenceLog i z.re - P.referenceLog l z.re) *
          (1 + Real.log (P.referenceLog i z.re - P.referenceLog l z.re)) ^ H.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * (P.referenceLog i z.re - P.referenceLog l z.re) *
          (1 + Real.log (P.referenceLog i z.re - P.referenceLog l z.re)) ^ H.polylogPower := by ring
  · intro j l r z hnode hr hz
    have h := H.free_jets j l r z hnode hr hz
    exact h.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hM (by linarith [(H.positive (F.freeNode l) z.re hz.1).1])))
  · intro j hj power u hu
    have h := H.exceptional j hj power u hu
    have he := enteringExceptional_nonneg_local P j
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hM he) le_rfl)
  · intro j hj u hu hlarge
    have hOld : H.constant < P.enteringExceptional j := lt_of_le_of_lt hM hlarge
    have h := H.exceptional_speed j hj u hu hOld
    exact (div_le_div_of_nonneg_left (by positivity) H.constant_positive hM).trans h

private def AngularGeometry.enlargeConstant {P : FreePath F}
    (G : AngularGeometry P) (M : ℝ) (hM : G.constant ≤ M) : AngularGeometry P := by
  have hMpos : 0 < M := lt_of_lt_of_le G.constant_positive hM
  have hgapFactor : ∀ sign j i l u, i < l → (G.room sign j).start < u →
      0 < (P.referenceLog i u - P.referenceLog l u) *
        (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower := by
    intro sign j i l u hil hu
    have hd := G.real_rate_order sign j i l u hu hil
    have hg := G.real_gap_bounds sign j i l u hu hil
    have hprod : 0 < G.constant *
        ((P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower) := by
      have hleft : 0 < P.rate i u - P.rate l u := sub_pos.mpr hd
      nlinarith [hg.2]
    exact (mul_pos_iff_of_pos_left G.constant_positive).mp hprod
  refine {
    G with
    constant := M
    constant_positive := hMpos
    real_rate_bounds := ?_
    real_gap_bounds := ?_
    relative_gap_speed := ?_
    reference_jet_bounds := ?_
    gap_jet_bounds := ?_
    angular_width := ?_
    free_path_jets := ?_
    collar_width_lower := ?_
    collar_width_upper := ?_
    side_width_lower := ?_
    good_cost := ?_
    side_buffer := ?_
    exceptional_speed_bound := ?_
    exceptional_large_speed := ?_
    inward_buffer := ?_
  }
  · intro sign j i u hu
    obtain ⟨hlo, hhi⟩ := G.real_rate_bounds sign j i u hu
    have href := G.reference_positive sign j i u hu
    have hlog : 0 ≤ Real.log (P.referenceLog i u) := Real.log_nonneg (by linarith [href])
    have hfactor : 0 ≤ P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by
      have hbase : 0 ≤ 1 + Real.log (P.referenceLog i u) := by linarith
      exact mul_nonneg (by linarith [href]) (pow_nonneg hbase _)
    refine ⟨?_, ?_⟩
    · exact (div_le_div_of_nonneg_left (by linarith [href]) G.constant_positive hM).trans hlo
    · calc
        P.rate i u ≤ G.constant * (P.referenceLog i u *
            (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) := by nlinarith [hhi]
        _ ≤ M * (P.referenceLog i u *
            (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) :=
          mul_le_mul_of_nonneg_right hM hfactor
        _ = M * P.referenceLog i u *
            (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by ring
  · intro sign j i l u hu hil
    obtain ⟨hlo, hhi⟩ := G.real_gap_bounds sign j i l u hu hil
    have hdiff := sub_pos.mpr (G.real_rate_order sign j i l u hu hil)
    let gap := P.referenceLog i u - P.referenceLog l u
    by_cases hgap_nonneg : 0 ≤ gap
    · refine ⟨(div_le_div_of_nonneg_left hgap_nonneg G.constant_positive hM).trans hlo, ?_⟩
      have hhi' : P.rate i u - P.rate l u ≤
          G.constant * (gap * (1 + Real.log gap) ^ G.polylogPower) := by
        simpa [gap, mul_assoc] using hhi
      calc
        P.rate i u - P.rate l u ≤ G.constant *
            (gap * (1 + Real.log gap) ^ G.polylogPower) := hhi'
        _ ≤ M * (gap * (1 + Real.log gap) ^ G.polylogPower) :=
          mul_le_mul_of_nonneg_right hM (hgapFactor sign j i l u hil hu).le
        _ = M * gap * (1 + Real.log gap) ^ G.polylogPower := by ring
    · have hdiv : gap / M ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hgap_nonneg) hMpos.le
      have hdiv' : (P.referenceLog i u - P.referenceLog l u) / M ≤ 0 := by
        simpa [gap] using hdiv
      refine ⟨hdiv'.trans hdiff.le, ?_⟩
      have hhi' : P.rate i u - P.rate l u ≤
          G.constant * (gap * (1 + Real.log gap) ^ G.polylogPower) := by
        simpa [gap, mul_assoc] using hhi
      calc
        P.rate i u - P.rate l u ≤ G.constant *
            (gap * (1 + Real.log gap) ^ G.polylogPower) := hhi'
        _ ≤ M * (gap * (1 + Real.log gap) ^ G.polylogPower) :=
          mul_le_mul_of_nonneg_right hM (hgapFactor sign j i l u hil hu).le
        _ = M * gap * (1 + Real.log gap) ^ G.polylogPower := by ring
  · intro sign j i h u hu
    have hspeed := G.relative_gap_speed sign j i h u hu
    have href := G.reference_positive sign j ⟨i.val + 1, h⟩ u hu
    have hrate := G.real_rate_bounds sign j ⟨i.val + 1, h⟩ u hu
    have hratepos : 0 < P.rate ⟨i.val + 1, h⟩ u :=
      lt_of_lt_of_le (div_pos (by linarith [href]) G.constant_positive) hrate.1
    exact hspeed.trans (mul_le_mul_of_nonneg_right hM hratepos.le)
  · intro sign j i r u hr hrle hu
    have h := G.reference_jet_bounds sign j i r u hr hrle hu
    have href := G.reference_positive sign j i u hu
    have hlog : 0 ≤ Real.log (P.referenceLog i u) := Real.log_nonneg (by linarith [href])
    have hfactor : 0 ≤ P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by
      have hbase : 0 ≤ 1 + Real.log (P.referenceLog i u) := by linarith
      exact mul_nonneg (by linarith [href]) (pow_nonneg hbase _)
    calc
      ‖realJet r (fun v => (P.referenceLog i v : ℂ)) u‖ ≤ G.constant *
          (P.referenceLog i u * (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) := by
        nlinarith [h]
      _ ≤ M * (P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * P.referenceLog i u *
          (1 + Real.log (P.referenceLog i u)) ^ G.polylogPower := by ring
  · intro sign j i l r u hil hr hrle hu
    have h := G.gap_jet_bounds sign j i l r u hil hr hrle hu
    have hfactor := (hgapFactor sign j i l u hil hu).le
    calc
      ‖realJet r (fun v => ((P.referenceLog i v - P.referenceLog l v : ℝ) : ℂ)) u‖ ≤
          G.constant * ((P.referenceLog i u - P.referenceLog l u) *
            (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower) := by
        nlinarith [h]
      _ ≤ M * ((P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower) :=
        mul_le_mul_of_nonneg_right hM hfactor
      _ = M * (P.referenceLog i u - P.referenceLog l u) *
          (1 + Real.log (P.referenceLog i u - P.referenceLog l u)) ^ G.polylogPower := by ring
  · intro sign j z hz
    have h := G.angular_width sign j z hz
    have hr := G.rates_positive sign j z.re hz.1
    exact h.trans (div_le_div_of_nonneg_right hM hr.le)
  · intro sign j l r z hjl hr hz
    have h := G.free_path_jets sign j l r z hjl hr hz
    have href := G.reference_positive sign j (F.freeNode l) z.re hz.1
    exact h.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hM (by linarith [href])))
  · intro sign j u hu
    have h := G.collar_width_lower sign j u hu
    have hr := G.rates_positive sign j u hu
    have hden := mul_pos G.constant_positive (pow_pos hr 2)
    have hdenle : G.constant * (P.rate j u) ^ 2 ≤ M * (P.rate j u) ^ 2 :=
      mul_le_mul_of_nonneg_right hM (sq_nonneg _)
    exact (div_le_div_of_nonneg_left (G.epsilon_positive j).le hden hdenle).trans h
  · intro sign j u hu
    have h := G.collar_width_upper sign j u hu
    have hnum := mul_le_mul_of_nonneg_right hM (G.epsilon_positive j).le
    have hquot : (G.constant * G.epsilon j) / (P.rate j u) ^ 2 ≤
        (M * G.epsilon j) / (P.rate j u) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    exact h.trans hquot
  · intro sign j u hu
    have h := G.side_width_lower sign j u hu
    have href := G.reference_positive sign j j u hu
    have hr := G.rates_positive sign j u hu
    have hbase : 0 < 1 + P.referenceLog j u := by linarith
    have hpow : 0 < (1 + P.referenceLog j u) ^ G.bufferPower := pow_pos hbase _
    have hden : 0 < G.constant * P.rate j u *
        (1 + P.referenceLog j u) ^ G.bufferPower :=
      mul_pos (mul_pos G.constant_positive hr) hpow
    have hdenle : G.constant * P.rate j u *
        (1 + P.referenceLog j u) ^ G.bufferPower ≤ M * P.rate j u *
          (1 + P.referenceLog j u) ^ G.bufferPower := by
      have hp : 0 ≤ P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower :=
        mul_nonneg hr.le (pow_nonneg (by linarith) _)
      nlinarith
    exact (one_div_le_one_div_of_le hden hdenle).trans h
  · intro sign j z hz
    have h := G.good_cost sign j z hz
    have hr := G.rates_positive sign j z.re hz.1.1
    have hjoin : 0 ≤ G.epsilon j * P.joinCost j z.re := by
      have hpositive : 0 < P.joinCost j z.re := by
        unfold FreePath.joinCost FreePath.scale
        exact div_pos (Real.exp_pos _) hr
      exact mul_nonneg (G.epsilon_positive j).le hpositive.le
    calc
      ((G.determination sign j).scale j z).re ≤ G.constant *
          (G.epsilon j * P.joinCost j z.re) := by simpa [mul_assoc] using h
      _ ≤ M * (G.epsilon j * P.joinCost j z.re) :=
        mul_le_mul_of_nonneg_right hM hjoin
      _ = M * G.epsilon j * P.joinCost j z.re := by ring
  · intro sign j z hz
    have h := G.side_buffer sign j z hz
    have href := G.reference_positive sign j j z.re hz.1.1
    have hpow : 0 < Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      Real.rpow_pos_of_pos (by linarith [href]) _
    have hden : 0 < G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_pos G.constant_positive hpow
    have hdenle : G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) ≤
        M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_le_mul_of_nonneg_right hM hpow.le
    have hscale : 0 ≤ P.scale j z.re := by
      unfold FreePath.scale
      exact (Real.exp_pos _).le
    have hdiv := div_le_div_of_nonneg_left hscale hden hdenle
    calc
      G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1))
        ≤ G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) :=
            add_le_add le_rfl hdiv
      _ ≤ ((G.determination sign j).scale j z).re := h
  · intro sign j hj z hz
    have h := G.exceptional_speed_bound sign j hj z hz
    have he := enteringExceptional_nonneg_local P j
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right hM he) le_rfl)
  · intro sign j hj u hu hlarge
    have hOld : G.constant < P.enteringExceptional j := lt_of_le_of_lt hM hlarge
    have h := G.exceptional_large_speed sign j hj u hu hOld
    exact (div_le_div_of_nonneg_left (by positivity) G.constant_positive hM).trans h
  · intro sign j z hz hbelow
    have h := G.inward_buffer sign j z hz hbelow
    have href := G.reference_positive sign j j z.re hz.1
    have hpow : 0 < Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      Real.rpow_pos_of_pos (by linarith [href]) _
    have hden : 0 < G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_pos G.constant_positive hpow
    have hdenle : G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) ≤
        M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1) :=
      mul_le_mul_of_nonneg_right hM hpow.le
    have hscale : 0 ≤ P.scale j z.re := by
      unfold FreePath.scale
      exact (Real.exp_pos _).le
    have hdiv := div_le_div_of_nonneg_left hscale hden hdenle
    calc
      G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (M * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1))
        ≤ G.sideWeight * (∑ i ∈ Finset.univ.filter (j < ·),
          ((G.determination sign j).scale i z).re) +
          P.scale j z.re / (G.constant * Real.rpow (P.referenceLog j z.re) (G.sidePower + 1)) :=
            add_le_add le_rfl hdiv
      _ ≤ ((G.determination sign j).scale j z).re := h

private def retainedRoomLower {P Q : FreePath F} (G : AngularGeometry P) (Old : AngularGeometry Q)
    (joins : Finset (Fin m)) (sign : Bool) (j : Fin m) : ℝ → ℝ := fun u =>
  if hj : 0 < j.val then
    let p : Fin m := ⟨j.val - 1, by omega⟩
    if p ∈ joins then max ((G.room sign j).lower u) ((Old.room sign j).lower u)
    else (G.room sign j).lower u
  else (G.room sign j).lower u

private def retainedRoomWidth {P Q : FreePath F} (G : AngularGeometry P) (Old : AngularGeometry Q)
    (joins : Finset (Fin m)) (sign : Bool) (j : Fin m) : ℝ → ℝ := fun u =>
  if j ∈ joins then min ((G.room sign j).collarWidth u) ((Old.room sign j).collarWidth u)
  else (G.room sign j).collarWidth u

private theorem retainedRoomLower_continuous {P Q : FreePath F} (G : AngularGeometry P) (Old : AngularGeometry Q)
    (joins : Finset (Fin m)) (sign : Bool) (j : Fin m) :
    Continuous (retainedRoomLower G Old joins sign j) := by
  classical
  by_cases hj : 0 < j.val
  · let p : Fin m := ⟨j.val - 1, by omega⟩
    by_cases hp : p ∈ joins
    · have hfun : retainedRoomLower G Old joins sign j =
          fun u => max ((G.room sign j).lower u) ((Old.room sign j).lower u) := by
        funext u
        simp [retainedRoomLower, hj, p, hp]
      rw [hfun]
      exact (G.room sign j).continuous_lower.max (Old.room sign j).continuous_lower
    · have hfun : retainedRoomLower G Old joins sign j = (G.room sign j).lower := by
        funext u
        simp [retainedRoomLower, hj, p, hp]
      rw [hfun]
      exact (G.room sign j).continuous_lower
  · have hfun : retainedRoomLower G Old joins sign j = (G.room sign j).lower := by
      funext u
      simp [retainedRoomLower, hj]
    rw [hfun]
    exact (G.room sign j).continuous_lower

private theorem retainedRoomWidth_le {P Q : FreePath F} (G : AngularGeometry P) (Old : AngularGeometry Q)
    (joins : Finset (Fin m)) (sign : Bool) (j : Fin m) (u : ℝ) :
    retainedRoomWidth G Old joins sign j u ≤ (G.room sign j).collarWidth u := by
  classical
  by_cases hj : j ∈ joins
  · simp [retainedRoomWidth, hj]
  · simp [retainedRoomWidth, hj]

private def makeRetainedRoom {P Q : FreePath F} (G : AngularGeometry P) (Old : AngularGeometry Q)
    (joins : Finset (Fin m)) (start : ℝ) (sign : Bool) (j : Fin m)
    (hstart : (G.room sign j).start ≤ start)
    (hlower : Continuous (retainedRoomLower G Old joins sign j))
    (hwidthPositive : ∀ u, start < u → 0 < retainedRoomWidth G Old joins sign j u)
    (hsmall : ∀ u, start < u →
      0 < (G.room sign j).good u ∧
        retainedRoomWidth G Old joins sign j u < (G.room sign j).good u / 4)
    (hordered : ∀ u, start < u →
      retainedRoomLower G Old joins sign j u <
          (G.room sign j).good u - retainedRoomWidth G Old joins sign j u ∧
        (G.room sign j).good u + retainedRoomWidth G Old joins sign j u <
          (G.room sign j).side u - (G.room sign j).sideWidth u ∧
        (G.room sign j).side u + (G.room sign j).sideWidth u < (G.room sign j).upper u) :
    BandRoom sign where
  start := start
  lower := retainedRoomLower G Old joins sign j
  good := (G.room sign j).good
  side := (G.room sign j).side
  upper := (G.room sign j).upper
  collarWidth := retainedRoomWidth G Old joins sign j
  sideWidth := (G.room sign j).sideWidth
  continuous_lower := hlower
  continuous_good := (G.room sign j).continuous_good
  continuous_side := (G.room sign j).continuous_side
  continuous_upper := (G.room sign j).continuous_upper
  smooth_good := (G.room sign j).smooth_good.mono (Set.Ioi_subset_Ioi hstart)
  collar_positive := hwidthPositive
  side_positive := fun u hu => (G.room sign j).side_positive u (lt_of_le_of_lt hstart hu)
  collar_small := hsmall
  ordered := hordered

/-- Restrict the retained widths of a continued geometry against the earlier
geometry. The two paths need only agree on their real rates for this
restriction. The following bands keep their adjusted entering boundaries.
Source: 02-flags.tex:581–597; 03-separation.tex:106–112,147–148,203–204. -/
theorem AngularGeometry.exists_retainedCollars_of_same_rate {P Q : FreePath F}
    (G : AngularGeometry P) (Old : AngularGeometry Q) (sameRate : Q.rate = P.rate)
    (joins : Finset (Fin m)) (start : ℝ)
    (hGstart : G.commonStart ≤ start) (hOldstart : Old.commonStart ≤ start)
    (hconst : Old.constant ≤ G.constant)
    (heps : ∀ j ∈ joins, G.epsilon j = Old.epsilon j)
    (hgood : ∀ sign j, j ∈ joins → ∀ u, start < u →
      (G.room sign j).good u = (Old.room sign j).good u) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = start ∧ G'.determination = G.determination ∧
      G'.constant = G.constant ∧ G'.sideWeight = G.sideWeight ∧
      G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧ G'.error = G.error ∧
      G'.jetOrder = G.jetOrder ∧ G'.polylogPower = G.polylogPower ∧
      G'.bufferPower = G.bufferPower ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).sideWidth = (G.room sign j).sideWidth ∧
        (G'.room sign j).upper = (G.room sign j).upper) ∧
      (∀ sign j, (G'.room sign j).start = start) ∧
      (∀ sign j, j.val = 0 → (G'.room sign j).lower = (G.room sign j).lower) ∧
      (∀ sign j u, (G'.room sign j).collarWidth u ≤ (G.room sign j).collarWidth u) ∧
      (∀ sign j, j ∈ joins → ∀ u,
        (G'.room sign j).collarWidth u ≤ (Old.room sign j).collarWidth u) ∧
      (∀ sign j, (G'.room sign j).domain ⊆ (G.room sign j).domain) := by
  classical
  have hroomStartG : ∀ sign j, (G.room sign j).start ≤ start := by
    intro sign j
    rw [G.common_start]
    exact hGstart
  have hroomStartOld : ∀ sign j, (Old.room sign j).start ≤ start := by
    intro sign j
    rw [Old.common_start]
    exact hOldstart
  have hroomStartGlt : ∀ sign j u, start < u → (G.room sign j).start < u := by
    intro sign j u hu
    exact (hroomStartG sign j).trans_lt hu
  have hroomStartOldlt : ∀ sign j u, start < u → (Old.room sign j).start < u := by
    intro sign j u hu
    exact (hroomStartOld sign j).trans_lt hu
  have hcommonG : ∀ u, start < u → G.commonStart < u := fun u hu => hGstart.trans_lt hu
  have hcommonOld : ∀ u, start < u → Old.commonStart < u := fun u hu => hOldstart.trans_lt hu
  have hwidthle : ∀ sign j u, retainedRoomWidth G Old joins sign j u ≤
      (G.room sign j).collarWidth u := by
    intro sign j u
    exact retainedRoomWidth_le G Old joins sign j u
  have hwidthPositive : ∀ sign j u, start < u →
      0 < retainedRoomWidth G Old joins sign j u := by
    intro sign j u hu
    by_cases hj : j ∈ joins
    · simp only [retainedRoomWidth, hj]
      exact lt_min ((G.room sign j).collar_positive u (hroomStartGlt sign j u hu))
        ((Old.room sign j).collar_positive u (hroomStartOldlt sign j u hu))
    · simpa [retainedRoomWidth, hj] using
        (G.room sign j).collar_positive u (hroomStartGlt sign j u hu)
  have hsmall : ∀ sign j u, start < u →
      0 < (G.room sign j).good u ∧
        retainedRoomWidth G Old joins sign j u < (G.room sign j).good u / 4 := by
    intro sign j u hu
    obtain ⟨hgoodpos, hsmall⟩ :=
      (G.room sign j).collar_small u (hroomStartGlt sign j u hu)
    exact ⟨hgoodpos, lt_of_le_of_lt (hwidthle sign j u) hsmall⟩
  have hordered : ∀ sign j u, start < u →
      retainedRoomLower G Old joins sign j u <
          (G.room sign j).good u - retainedRoomWidth G Old joins sign j u ∧
        (G.room sign j).good u + retainedRoomWidth G Old joins sign j u <
          (G.room sign j).side u - (G.room sign j).sideWidth u ∧
        (G.room sign j).side u + (G.room sign j).sideWidth u < (G.room sign j).upper u := by
    intro sign j u hu
    have huG := hroomStartGlt sign j u hu
    have hord := (G.room sign j).ordered u huG
    have hwle := hwidthle sign j u
    have hsecond : (G.room sign j).good u + retainedRoomWidth G Old joins sign j u <
        (G.room sign j).side u - (G.room sign j).sideWidth u := by linarith
    have hthird : (G.room sign j).side u + (G.room sign j).sideWidth u <
        (G.room sign j).upper u := hord.2.2
    by_cases hj0 : j.val = 0
    · have hlower : retainedRoomLower G Old joins sign j u = (G.room sign j).lower u := by
        simp [retainedRoomLower, hj0]
      rw [hlower]
      exact ⟨by linarith [hord.1], hsecond, hthird⟩
    · have hjpos : 0 < j.val := by omega
      let p : Fin m := ⟨j.val - 1, by omega⟩
      by_cases hp : p ∈ joins
      · have hGentry := G.entering_boundary sign j hjpos u (hcommonG u hu)
        have hOldentry := Old.entering_boundary sign j hjpos u (hcommonOld u hu)
        have hgoodp := hgood sign p hp u hu
        have hGprevpos := (G.room sign p).collar_positive u (hroomStartGlt sign p u hu)
        have hOldprevpos := (Old.room sign p).collar_positive u
          (hroomStartOldlt sign p u hu)
        have hGlower : (G.room sign j).lower u < (G.room sign p).good u := by
          rw [hGentry]
          linarith
        have hOldlower : (Old.room sign j).lower u < (G.room sign p).good u := by
          rw [hOldentry]
          rw [← hgoodp]
          linarith
        have hlowerMax : max ((G.room sign j).lower u) ((Old.room sign j).lower u) <
            (G.room sign p).good u := max_lt hGlower hOldlower
        have hpstart : (G.room sign p).start < u := hroomStartGlt sign p u hu
        have hpord := (G.room sign p).ordered u hpstart
        have hpnext : p.val + 1 < m := by dsimp [p]; omega
        have hnest := G.contours_nested sign p hpnext u (hcommonG u hu)
        have hpnextEq : (⟨p.val + 1, hpnext⟩ : Fin m) = j := by
          apply Fin.ext
          dsimp [p]
          omega
        rw [hpnextEq] at hnest
        have hnest' : (G.room sign p).side u + (G.room sign p).sideWidth u <
            (G.room sign j).good u - (G.room sign j).collarWidth u := by
          simpa only [hpnextEq] using hnest
        have hGcurpos := (G.room sign j).collar_positive u huG
        have hsidePrevpos := (G.room sign p).side_positive u hpstart
        have hgap : (G.room sign p).good u <
            (G.room sign j).good u - (G.room sign j).collarWidth u := by
          linarith [hpord.2.1, hnest', hGprevpos, hGcurpos, hsidePrevpos]
        have hthreshold : (G.room sign j).good u - (G.room sign j).collarWidth u ≤
            (G.room sign j).good u - retainedRoomWidth G Old joins sign j u := by
          linarith
        have hlower : retainedRoomLower G Old joins sign j u =
            max ((G.room sign j).lower u) ((Old.room sign j).lower u) := by
          simp [retainedRoomLower, hjpos, p, hp]
        rw [hlower]
        exact ⟨lt_of_lt_of_le (hlowerMax.trans hgap) hthreshold, hsecond, hthird⟩
      · have hlower : retainedRoomLower G Old joins sign j u = (G.room sign j).lower u := by
          simp [retainedRoomLower, hjpos, p, hp]
        rw [hlower]
        exact ⟨by linarith [hord.1], hsecond, hthird⟩
  let R : (sign : Bool) → Fin m → BandRoom sign := fun sign j =>
    makeRetainedRoom G Old joins start sign j (hroomStartG sign j)
      (retainedRoomLower_continuous G Old joins sign j) (hwidthPositive sign j)
      (hsmall sign j) (hordered sign j)
  have hRstart : ∀ sign j, (R sign j).start = start := fun _ _ => rfl
  have hRgood : ∀ sign j, (R sign j).good = (G.room sign j).good := fun _ _ => rfl
  have hRside : ∀ sign j, (R sign j).side = (G.room sign j).side := fun _ _ => rfl
  have hRsideWidth : ∀ sign j, (R sign j).sideWidth = (G.room sign j).sideWidth := fun _ _ => rfl
  have hRlower_le : ∀ sign j u, (G.room sign j).lower u ≤
      retainedRoomLower G Old joins sign j u := by
    intro sign j u
    by_cases hj : 0 < j.val
    · let p : Fin m := ⟨j.val - 1, by omega⟩
      by_cases hp : p ∈ joins
      · simp [retainedRoomLower, hj, p, hp]
      · simp [retainedRoomLower, hj, p, hp]
    · simp [retainedRoomLower, hj]
  have hdom : ∀ sign j, (R sign j).domain ⊆ (G.room sign j).domain := by
    intro sign j z hz
    refine ⟨?_, ?_, hz.2.2⟩
    · rw [G.common_start]
      exact (hGstart.trans_lt hz.1)
    · exact (hRlower_le sign j z.re).trans_lt hz.2.1
  have hcollarSub : ∀ sign j, (R sign j).collar ⊆ (G.room sign j).collar := by
    intro sign j z hz
    refine ⟨hdom sign j hz.1, ?_⟩
    exact hz.2.trans_le (hwidthle sign j z.re)
  have hfringeSub : ∀ sign j, (R sign j).fringe ⊆ (G.room sign j).fringe := by
    intro sign j z hz
    refine ⟨hdom sign j hz.1, ?_, hz.2.2⟩
    have hw := hwidthle sign j z.re
    have hzlow : (G.room sign j).good z.re - retainedRoomWidth G Old joins sign j z.re <
        signedHeight sign z := by
      have hzlowR := hz.2.1
      change (G.room sign j).good z.re - (R sign j).collarWidth z.re < _ at hzlowR
      simpa [R, makeRetainedRoom] using hzlowR
    have hbound : (G.room sign j).good z.re - (G.room sign j).collarWidth z.re ≤
        (G.room sign j).good z.re - retainedRoomWidth G Old joins sign j z.re := by
      linarith
    exact hbound.trans_lt hzlow
  have hwidthLower : ∀ sign j u, start < u →
      G.epsilon j / (G.constant * (P.rate j u) ^ 2) ≤
        retainedRoomWidth G Old joins sign j u := by
    intro sign j u hu
    have hGwidth := G.collar_width_lower sign j u (hroomStartGlt sign j u hu)
    by_cases hj : j ∈ joins
    · have hr := G.rates_positive sign j u (hroomStartGlt sign j u hu)
      have hOldden := mul_pos Old.constant_positive (pow_pos hr 2)
      have hGdenle : Old.constant * (P.rate j u) ^ 2 ≤
          G.constant * (P.rate j u) ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (sq_nonneg _)
      have hOldlower : G.epsilon j / (G.constant * (P.rate j u) ^ 2) ≤
          (Old.room sign j).collarWidth u := by
        rw [heps j hj]
        have lower := Old.collar_width_lower sign j u (hroomStartOldlt sign j u hu)
        rw [sameRate] at lower
        exact (div_le_div_of_nonneg_left (Old.epsilon_positive j).le hOldden hGdenle).trans lower
      simpa [retainedRoomWidth, hj] using le_min hGwidth hOldlower
    · simpa [retainedRoomWidth, hj] using hGwidth
  have hentering : ∀ sign (j : Fin m) (hj : 0 < j.val) u, start < u →
      retainedRoomLower G Old joins sign j u =
        (G.room sign ⟨j.val - 1, by omega⟩).good u -
          retainedRoomWidth G Old joins sign ⟨j.val - 1, by omega⟩ u := by
    intro sign j hj u hu
    let p : Fin m := ⟨j.val - 1, by omega⟩
    have hGentry := G.entering_boundary sign j hj u (hcommonG u hu)
    by_cases hp : p ∈ joins
    · have hOldentry := Old.entering_boundary sign j hj u (hcommonOld u hu)
      have hgoodp := hgood sign p hp u hu
      have hcalc : max ((G.room sign j).lower u) ((Old.room sign j).lower u) =
          (G.room sign p).good u - min ((G.room sign p).collarWidth u)
            ((Old.room sign p).collarWidth u) := by
        rw [hGentry, hOldentry, ← hgoodp, max_sub_sub_left]
      simpa [retainedRoomLower, retainedRoomWidth, hj, p, hp] using hcalc
    · simpa [retainedRoomLower, retainedRoomWidth, hj, p, hp] using hGentry
  have henterOverlap : ∀ (sign : Bool) (j : Fin m) (hj : 0 < j.val),
      (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain := by
    intro sign j hj z hz
    let p : Fin m := ⟨j.val - 1, by omega⟩
    have hGcollar := hcollarSub sign p hz
    have hGdom := G.entering_overlap sign j hj hGcollar
    have hu : start < z.re := by simpa [R, makeRetainedRoom] using hz.1.1
    refine ⟨hu, ?_, hGdom.2.2⟩
    change retainedRoomLower G Old joins sign j z.re < signedHeight sign z
    rw [hentering sign j hj z.re hu]
    have habs := (abs_lt.mp hz.2).1
    have habs' : -retainedRoomWidth G Old joins sign p z.re <
        signedHeight sign z - (G.room sign p).good z.re := by
      simpa [R, makeRetainedRoom] using habs
    linarith
  have hfringeOverlap : ∀ (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
      (R sign j).fringe ⊆ (R sign ⟨j.val + 1, hj⟩).domain := by
    intro sign j hj z hz
    have hGfringe := hfringeSub sign j hz
    have hGdom := G.fringe_overlap sign j hj hGfringe
    let next : Fin m := ⟨j.val + 1, hj⟩
    have hnextpos : 0 < next.val := Nat.succ_pos _
    have hu : start < z.re := by simpa [R, makeRetainedRoom] using hz.1.1
    refine ⟨hu, ?_, hGdom.2.2⟩
    change retainedRoomLower G Old joins sign next z.re < signedHeight sign z
    rw [hentering sign next hnextpos z.re hu]
    exact hz.2.1
  have hroot : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      start < u → (u : ℂ) ∈ (R sign j).domain := by
    intro j hj sign u hu
    have hzG := G.root_ray j hj sign u (hroomStartGlt sign j u hu)
    have hzG' : (G.room sign j).start < u ∧
        (G.room sign j).lower u < signedHeight sign (u : ℂ) ∧
        signedHeight sign (u : ℂ) < (G.room sign j).upper u := by
      simpa [BandRoom.domain] using hzG
    have hlower : retainedRoomLower G Old joins sign j u = (G.room sign j).lower u := by
      simp [retainedRoomLower, hj]
    change start < u ∧ retainedRoomLower G Old joins sign j u <
      signedHeight sign (u : ℂ) ∧ signedHeight sign (u : ℂ) < (G.room sign j).upper u
    rw [hlower]
    exact ⟨hu, hzG'.2.1, hzG'.2.2⟩
  have hfirst : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      start < u → -(R sign j).lower u ≤ (R (!sign) j).good u := by
    intro j hj sign u hu
    have h := G.first_lower j hj sign u (hcommonG u hu)
    have hlower : retainedRoomLower G Old joins sign j u = (G.room sign j).lower u := by
      simp [retainedRoomLower, hj]
    simpa [R, makeRetainedRoom, hlower] using h
  let G' : AngularGeometry P := {
    G with
    room := R
    commonStart := start
    path_start := G.path_start.trans hGstart
    bufferPower := G.bufferPower
    common_start := hRstart
    domain_inside := fun sign j z hz => G.domain_inside sign j (hdom sign j hz)
    path_domain := fun sign j z hz => G.path_domain sign j (hdom sign j hz)
    reference_positive := fun sign j i u hu =>
      G.reference_positive sign j i u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    real_rate_bounds := fun sign j i u hu =>
      G.real_rate_bounds sign j i u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    real_rate_order := fun sign j i l u hu hil =>
      G.real_rate_order sign j i l u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)) hil
    real_gap_bounds := fun sign j i l u hu hil =>
      G.real_gap_bounds sign j i l u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)) hil
    relative_gap_speed := fun sign j i hj u hu =>
      G.relative_gap_speed sign j i hj u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    reference_jet_bounds := fun sign j i r u hr hrle hu =>
      G.reference_jet_bounds sign j i r u hr hrle
        (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    gap_jet_bounds := fun sign j i l r u hil hr hrle hu =>
      G.gap_jet_bounds sign j i l r u hil hr hrle
        (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    second_rate_small := fun sign j i u hu =>
      G.second_rate_small sign j i u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    angular_width := fun sign j z hz => G.angular_width sign j z (hdom sign j hz)
    angular_real := fun sign j i z hji hz => G.angular_real sign j i z hji (hdom sign j hz)
    angular_imaginary := fun sign j i z hji hz => G.angular_imaginary sign j i z hji (hdom sign j hz)
    angular_gap := fun sign j i l z hji hil hz => G.angular_gap sign j i l z hji hil (hdom sign j hz)
    angular_speed := fun sign j i z hji hz => G.angular_speed sign j i z hji (hdom sign j hz)
    vertical_real_speed := fun sign j i z hji hz => G.vertical_real_speed sign j i z hji (hdom sign j hz)
    horizontal_phase := fun sign j => (G.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (hdom sign j hz) hU
    free_path_jets := fun sign j l r z hjl hr hz => G.free_path_jets sign j l r z hjl hr (hdom sign j hz)
    collar_width_lower := fun sign j u hu => hwidthLower sign j u (by simpa [hRstart sign j] using hu)
    collar_width_upper := fun sign j u hu => by
      have huG := hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)
      exact (hwidthle sign j u).trans (G.collar_width_upper sign j u huG)
    collar_width_quarter := fun sign j u hu => by
      have huG := hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)
      exact (hwidthle sign j u).trans (G.collar_width_quarter sign j u huG)
    side_width_lower := fun sign j u hu => by
      have huG := hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)
      exact G.side_width_lower sign j u huG
    rates_positive := fun sign j u hu =>
      G.rates_positive sign j u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    good_equation := fun sign j u hu =>
      G.good_equation sign j u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    good_phase := fun sign j u hu =>
      G.good_phase sign j u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    sideDefining := G.sideDefining
    side_equation := fun sign j u hu =>
      G.side_equation sign j u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu))
    side_approximation := fun sign j z hz => G.side_approximation sign j z (hdom sign j hz)
    good_cost := fun sign j z hz => G.good_cost sign j z (hcollarSub sign j hz)
    retained_buffer := fun sign j i z hji hz => G.retained_buffer sign j i z hji (hdom sign j hz)
    side_buffer := fun sign j z hz => G.side_buffer sign j z (hfringeSub sign j hz)
    later_ratio := fun sign j i l z hji hil hz => G.later_ratio sign j i l z hji hil (hfringeSub sign j hz)
    later_join_cost := fun sign j i z hji hz => G.later_join_cost sign j i z hji (hcollarSub sign j hz)
    exceptional_speed_bound := fun sign j hj z hz => G.exceptional_speed_bound sign j hj z (hdom sign j hz)
    exceptional_large_speed := fun sign j hj u hu hlarge =>
      G.exceptional_large_speed sign j hj u (hroomStartGlt sign j u (by simpa [hRstart sign j] using hu)) hlarge
    entering_boundary := hentering
    contours_nested := by
      intro sign j hj u hu
      have huG := hcommonG u hu
      have hnest := G.contours_nested sign j hj u huG
      have hw := hwidthle sign ⟨j.val + 1, hj⟩ u
      calc
        (R sign j).side u + (R sign j).sideWidth u =
            (G.room sign j).side u + (G.room sign j).sideWidth u := by rfl
        _ < (G.room sign ⟨j.val + 1, hj⟩).good u -
            (G.room sign ⟨j.val + 1, hj⟩).collarWidth u := hnest
        _ ≤ (R sign ⟨j.val + 1, hj⟩).good u -
            (R sign ⟨j.val + 1, hj⟩).collarWidth u := by
          have hwidthR : (R sign ⟨j.val + 1, hj⟩).collarWidth u ≤
              (G.room sign ⟨j.val + 1, hj⟩).collarWidth u := by
            simpa [R, makeRetainedRoom] using hw
          calc
            (G.room sign ⟨j.val + 1, hj⟩).good u -
                (G.room sign ⟨j.val + 1, hj⟩).collarWidth u ≤
              (G.room sign ⟨j.val + 1, hj⟩).good u -
                (R sign ⟨j.val + 1, hj⟩).collarWidth u := by linarith
            _ = (R sign ⟨j.val + 1, hj⟩).good u -
                (R sign ⟨j.val + 1, hj⟩).collarWidth u := by
              rw [hRgood sign ⟨j.val + 1, hj⟩]
    inward_positive := fun sign j z hz hbelow =>
      G.inward_positive sign j z (hdom sign j hz)
        (by simpa only [hRside sign j] using hbelow)
    inward_buffer := fun sign j z hz hbelow =>
      G.inward_buffer sign j z (hdom sign j hz)
        (by simpa only [hRside sign j] using hbelow)
    entering_overlap := henterOverlap
    fringe_overlap := hfringeOverlap
    root_ray := hroot
    first_lower := hfirst
  }
  refine ⟨G', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro sign j
    exact ⟨rfl, rfl, rfl, rfl⟩
  · exact hRstart
  · intro sign j hj
    funext u
    simp [G', R, makeRetainedRoom, retainedRoomLower, hj]
  · exact hwidthle
  · intro sign j hj u
    simp [G', R, makeRetainedRoom, retainedRoomWidth, hj]
  · exact hdom

/-- Restrict the retained widths of a continued geometry against an earlier geometry of the same
path. Source: 02-flags.tex:581–597; 03-separation.tex:106–112,147–148,203–204. -/
private theorem AngularGeometry.exists_retainedCollars {P : FreePath F}
    (G Old : AngularGeometry P) (joins : Finset (Fin m)) (start : ℝ)
    (hGstart : G.commonStart ≤ start) (hOldstart : Old.commonStart ≤ start)
    (hconst : Old.constant ≤ G.constant)
    (heps : ∀ j ∈ joins, G.epsilon j = Old.epsilon j)
    (hgood : ∀ sign j, j ∈ joins → ∀ u, start < u →
      (G.room sign j).good u = (Old.room sign j).good u) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = start ∧ G'.determination = G.determination ∧
      G'.constant = G.constant ∧ G'.sideWeight = G.sideWeight ∧
      G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧ G'.error = G.error ∧
      G'.jetOrder = G.jetOrder ∧ G'.polylogPower = G.polylogPower ∧
      G'.bufferPower = G.bufferPower ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).sideWidth = (G.room sign j).sideWidth ∧
        (G'.room sign j).upper = (G.room sign j).upper) ∧
      (∀ sign j, (G'.room sign j).start = start) ∧
      (∀ sign j, j.val = 0 → (G'.room sign j).lower = (G.room sign j).lower) ∧
      (∀ sign j u, (G'.room sign j).collarWidth u ≤ (G.room sign j).collarWidth u) ∧
      (∀ sign j, j ∈ joins → ∀ u,
        (G'.room sign j).collarWidth u ≤ (Old.room sign j).collarWidth u) ∧
      (∀ sign j, (G'.room sign j).domain ⊆ (G.room sign j).domain) :=
  AngularGeometry.exists_retainedCollars_of_same_rate G Old rfl joins start hGstart hOldstart hconst heps hgood

/- Proof sketch. Follow the construction of `suppliedState_continue` (Continue.lean:39–304):
the same continued state `s'` (request `(X.plan R').working`, the retained contours of
`flag_retained_contours_of_compatible` with the old `ε` at retained joins, the late ordinary
test, the chart-cut geometry). Its base clauses are those proved there. Window:
`s'.request = (X.plan R').working`, so `(X.plan R').collar_window` (PlannedPacketRequest,
Blueprint/PacketData.lean:482) gives `R'.collarWindowConstant ≤ s'.request.collarWindowConstant`.
Retained collars: at a retained join the new room has the old `ε` and, beyond both starts, the
old good contour (`hjoins` of the retained contours); show that its collar width beyond the old
start is at most the old one (the collar widths are the contour construction's fixed multiples of
`ε_j / Λ_j²` on the same path; if the construction's constants differ, cut the new collar width to
`min` of the two, which keeps `collar_width_lower/upper/quarter` with the larger constant), and
`BandRoom.ordered` of the old room (FlagGeometry.lean:176–178) puts a point with
`|h − good| < width` and real part beyond the old start into the old domain, hence the old collar.
Request: `s'.request = (X.plan R').working` by construction (`rfl` on the continued state).
Source: 03-separation.tex:106–112,147–148,159–172,203–204; 02-flags.tex:581–597. -/
/-- Every selected chart state is continued, by a selected chart state at the planned later
request whose test carries the chart rooms, to every later request, keeping the retained collars
beyond the old start and the requested collar window.
Source: 03-separation.tex:106–112,147–148,159–172,203–204,1211–1287; 04-calculus.tex:34–77. -/
theorem suppliedState_continue_retained (X : ChartDispersal A word array E)
    (s : PacketPathState X.core) (hs : SuppliedState X s) (R' : PacketRequest m n k b)
    (hr : LaterRequestExtension s.request R') :
    ∃ s', SuppliedState X s' ∧ PathContinuation s R' s' ∧ s'.request = (X.plan R').working ∧
      ChartTestRooms E (s'.family.test ()) := by
  classical
  set t := s.family.test () with ht
  obtain ⟨hBG, hlift, heps, Cx, hdet⟩ := hs
  set W' := (X.plan R').working with hW'
  have hlater : LaterRequestExtension s.request W' := X.plan_later _ _ hr
  -- path estimates of the later order
  obtain ⟨S₁, hS₁, ⟨H⟩⟩ := Cx.estimates (W'.jetOrder + W'.taylorOrder) t.geometry.commonStart
  -- contours keeping the retained joins
  let joins := s.request.retainedJoins
  let ceil : Fin m → ℝ := fun j =>
    if j ∈ joins then t.geometry.epsilon j else min (W'.maximumJoinEpsilon j) (1 / 2)
  have hceil_pos : ∀ j, 0 < ceil j := by
    intro j
    by_cases hj : j ∈ joins
    · simp only [ceil, if_pos hj]; exact t.geometry.epsilon_positive j
    · simp only [ceil, if_neg hj]
      exact lt_min (W'.maximumJoinEpsilon_positive j) (by norm_num)
  have hceil_le : ∀ j, ceil j ≤ W'.maximumJoinEpsilon j ∧ ceil j ≤ 1 / 2 := by
    intro j
    by_cases hj : j ∈ joins
    · simp only [ceil, if_pos hj]
      exact ⟨(t.join_epsilon_guard j).trans (hlater.2.1 j hj), heps j⟩
    · simp only [ceil, if_neg hj]; exact ⟨min_le_left _ _, min_le_right _ _⟩
  have hdetD : ∀ sign j, t.geometry.determination sign j = (fun _ _ => chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) sign j := hdet
  obtain ⟨WC, hWC⟩ := flag_retained_contours_of_compatible H Cx.width_large t.geometry hdetD
    W'.minimumSideWeight 2 W'.minimumSideWeight_positive ⟨le_rfl, by norm_num⟩ ceil hceil_pos
    joins (fun j hj => if_pos hj) (fun j _ => heps j) ⟨S₁, bandCompatible_of_const H⟩
  let Gwide := AngularGeometry.enlargeConstant WC.geometry
    (max WC.geometry.constant t.geometry.constant) (le_max_left _ _)
  -- the chart cut
  obtain ⟨G₁, hG₁s, hG₁d, hG₁w, hG₁p, hG₁e, hG₁c, hG₁err, hG₁j, hG₁pl, hG₁b, hG₁r, hG₁cut,
    hG₁low⟩ := AngularGeometry.exists_chartCut Gwide
  have hG₁det : ∀ sign j, G₁.determination sign j = (chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) := fun sign j => by
    rw [hG₁d]
    exact WC.determination sign j
  -- the chart log region
  obtain ⟨S₂, hS₂⟩ := chartRooms_logRegion G₁ hG₁det hG₁low
  -- The preliminary controlled family is fixed before coverage is chosen.
  let S₃ : ℝ := G₁.commonStart
  -- the ordinary function near the germ on a thin strip
  have hgerm : (fun j => (b j : ℂ)) ∈ W'.ordinary.larger :=
    W'.ordinary.closure_inside (subset_closure W'.ordinary.contains_germ)
  obtain ⟨S₄, δ, hδ, hnear⟩ := Cx.ordinary_near W'.ordinary.larger W'.ordinary.larger_open hgerm
  -- a bound on the ordinary derivative on a far thin half-strip
  obtain ⟨Sder, δder, Dder, hδder, hDder_nonneg, hDder⟩ := Cx.deriv_bounded_near
  -- an ordinary test of the later jet order with the same function, far out
  obtain ⟨O₀, hO₀v, -, -⟩ := Cx.ordinary W'.jetOrder 0
  obtain ⟨O, hOv, hOs, -, -, ⟨Mo, hMo⟩, ⟨μ, hμ⟩⟩ := OrdinaryTest.exists_late O₀ S₁
  have hOf : O.value = t.ordinary.value := hOv.trans hO₀v
  -- thin rooms
  have hwidthPositive : 0 < min (min δ δder) O.halfWidth :=
    lt_min (lt_min hδ hδder) O.halfWidth_positive
  have hthin_ev : ∀ᶠ u in atTop, ∀ j : Fin m,
      G₁.constant / t.path.rate j u < min (min δ δder) O.halfWidth / 2 := by
    refine eventually_all.2 fun j => ?_
    have h0 : Tendsto (fun u => G₁.constant / t.path.rate j u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (H.rate_diverges j)
    exact (tendsto_order.1 h0).2 _ (half_pos hwidthPositive)
  obtain ⟨S₅, hS₅⟩ := eventually_atTop.1 hthin_ev
  -- controlled chart backgrounds of the later Taylor order
  obtain ⟨S₆, -, hbg⟩ := Cx.backgrounds W'.taylorOrder S₁
  choose cb hcbdom hcbval hcbref using hbg
  -- the common later start
  set S := max (max (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))) Sder) t.workingAnchor + 1
    with hS
  have hS_ge : S₂ < S ∧ S₃ < S ∧ S₄ < S ∧ S₅ < S ∧ S₆ < S ∧ O.start < S ∧
      G₁.commonStart < S := by
    have a1 := le_max_left S₂ S₃; have a2 := le_max_right S₂ S₃
    have a3 := le_max_left S₄ S₅; have a4 := le_max_right S₄ S₅
    have a5 := le_max_left (max S₂ S₃) (max S₄ S₅); have a6 := le_max_right (max S₂ S₃) (max S₄ S₅)
    have a7 := le_max_left S₆ (max G₁.commonStart O.start)
    have a8 := le_max_right S₆ (max G₁.commonStart O.start)
    have a9 := le_max_right G₁.commonStart O.start
    have a10 := le_max_left G₁.commonStart O.start
    have b1 := le_max_left (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))
    have b2 := le_max_right (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))
    have c1 := le_max_left (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start)))
      Sder
    have c0 := le_max_left (max (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))) Sder) t.workingAnchor
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hS] <;> linarith
  have hSder : Sder < S := by
    have c2 := le_max_right (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start)))
      Sder
    have c0 := le_max_left (max (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))) Sder) t.workingAnchor
    rw [hS]; linarith
  have hSw : t.workingAnchor < S := by
    have c0 := le_max_right (max (max (max (max S₂ S₃) (max S₄ S₅)) (max S₆ (max G₁.commonStart O.start))) Sder) t.workingAnchor
    rw [hS]; linarith
  have hSG₁ : G₁.commonStart ≤ S := hS_ge.2.2.2.2.2.2.le
  have hS1leWC : S₁ ≤ WC.geometry.commonStart := by
    have h := WC.starts true ⟨0, X.nodes_pos⟩
    rw [WC.geometry.common_start true ⟨0, X.nodes_pos⟩] at h
    exact h
  have hOldStartLeG₁ : t.geometry.commonStart ≤ G₁.commonStart := by
    calc
      t.geometry.commonStart ≤ S₁ := hS₁
      _ ≤ WC.geometry.commonStart := hS1leWC
      _ = Gwide.commonStart := rfl
      _ = G₁.commonStart := hG₁s.symm
  have hOldStartLeS : t.geometry.commonStart ≤ S := hOldStartLeG₁.trans hSG₁
  have hGwideConst : Gwide.constant = max WC.geometry.constant t.geometry.constant := rfl
  have hOldConst : t.geometry.constant ≤ G₁.constant := by
    calc
      t.geometry.constant ≤ max WC.geometry.constant t.geometry.constant := le_max_right _ _
      _ = Gwide.constant := hGwideConst.symm
      _ = G₁.constant := hG₁c.symm
  have hRetainedEps : ∀ j, j ∈ joins → G₁.epsilon j = t.geometry.epsilon j := by
    intro j hj
    calc
      G₁.epsilon j = Gwide.epsilon j := congrFun hG₁e j
      _ = WC.geometry.epsilon j := rfl
      _ = t.geometry.epsilon j := (hWC j hj).1
  have hRetainedGood : ∀ sign j, j ∈ joins → ∀ u, S < u →
      (G₁.room sign j).good u = (t.geometry.room sign j).good u := by
    intro sign j hj u hu
    have hWCcommon : WC.geometry.commonStart < u := by
      calc
        WC.geometry.commonStart = Gwide.commonStart := rfl
        _ = G₁.commonStart := hG₁s.symm
        _ < u := lt_trans hS_ge.2.2.2.2.2.2 hu
    have hWCstart : (WC.geometry.room sign j).start < u := by
      rw [WC.geometry.common_start sign j]
      exact hWCcommon
    have hOldstart : (t.geometry.room sign j).start < u := by
      rw [t.geometry.common_start sign j]
      exact hOldStartLeS.trans_lt hu
    calc
      (G₁.room sign j).good u = (Gwide.room sign j).good u :=
        congrFun (hG₁r sign j).1 u
      _ = (WC.geometry.room sign j).good u := rfl
      _ = (t.geometry.room sign j).good u := (hWC j hj).2 sign u hWCstart
  obtain ⟨G, hGs, hGd, hGc, hGw, hGp, hGe, hGerr, hGj, hGpl, hGb, hGr,
    hGrStart, hGrLowerZero, hGwidthLe, hGwidthOld, hGdom⟩ :=
    AngularGeometry.exists_retainedCollars_of_same_rate G₁ t.geometry rfl joins S hSG₁ hOldStartLeS
      hOldConst hRetainedEps hRetainedGood
  have hGdet : ∀ sign j, G.determination sign j = (chartDetermination E t.path t.ordinary.value Cx.region Cx.region_open Cx.analytic) := fun sign j => by
    rw [hGd]; exact hG₁det sign j
  have hGgood : ∀ sign j, (G.room sign j).good = (G₁.room sign j).good :=
    fun sign j => (hGr sign j).1
  have hGside : ∀ sign j, (G.room sign j).side = (G₁.room sign j).side :=
    fun sign j => (hGr sign j).2.1
  have hGsideWidth : ∀ sign j, (G.room sign j).sideWidth = (G₁.room sign j).sideWidth :=
    fun sign j => (hGr sign j).2.2.1
  have hGupper : ∀ sign j, (G.room sign j).upper = (G₁.room sign j).upper :=
    fun sign j => (hGr sign j).2.2.2
  have hGlowerZero : ∀ sign j, j.val = 0 →
      (G.room sign j).lower = (G₁.room sign j).lower := hGrLowerZero
  -- facts on the rooms of `G`
  have hroom : ∀ sign j z, z ∈ (G.room sign j).domain →
      z ∈ (G₁.room sign j).domain ∧ S < z.re := fun sign j z hz => by
    have hdom₁ := hGdom sign j hz
    have hstart := hz.1
    rw [hGrStart sign j] at hstart
    exact ⟨hdom₁, hstart⟩
  have hroomWC : ∀ sign j z, z ∈ (G.room sign j).domain →
      z ∈ angularRange t.path j Cx.width S₁ := fun sign j z hz =>
    WC.broad_range sign j ((hG₁r sign j).2 (hroom sign j z hz).1)
  have hthinz_half : ∀ sign j z, z ∈ (G.room sign j).domain →
      |z.im| < min (min δ δder) O.halfWidth / 2 := by
    intro sign j z hz
    have h1 := G.angular_width sign j z hz
    rw [hGc] at h1
    exact lt_of_le_of_lt h1 (hS₅ z.re (by linarith [hS_ge.2.2.2.1, (hroom sign j z hz).2]) j)
  have hthinz : ∀ sign j z, z ∈ (G.room sign j).domain →
      |z.im| < min (min δ δder) O.halfWidth :=
    fun sign j z hz => (hthinz_half sign j z hz).trans (half_lt_self hwidthPositive)
  -- the later working anchor and test
  set a' := S + W'.backstep with ha'
  have ha'1 : t.workingAnchor ≤ a' := by linarith [W'.backstep_positive]
  let t' : PacketTest F n b W' :=
    { path := t.path
      ordinary := O
      workingAnchor := a'
      working_anchor_after_tuning := t.working_anchor_after_tuning.trans ha'1
      geometry := G
      geometry_order := by rw [hGj, hG₁j]; exact WC.order
      side_weight_guard := by rw [hGw, hG₁w]; exact WC.side_weight
      join_epsilon_guard := fun j => by
        rw [hGe, hG₁e]; exact (WC.epsilon_bound j).trans (hceil_le j).1
      full_ordinary_range := fun sign j z hz _ => by
        have hth := hthinz sign j z hz
        have hre := (hroom sign j z hz).2
        refine ⟨O.forward_domain z (by linarith [hS_ge.2.2.2.2.2.1]) (lt_of_lt_of_le hth
          (min_le_right _ _)), ?_⟩
        rw [hOf]
        exact (hnear z (by linarith [hS_ge.2.2.1])
          (lt_of_lt_of_le hth ((min_le_left _ _).trans (min_le_left _ _)))).2
      backstep_room := by linarith [hS_ge.2.2.2.2.2.1]
      path_backstep := by
        have := G.path_start
        rw [hGs] at this
        linarith
      geometry_backstep := by rw [hGs, ha']; ring }
  -- the chart rooms of the later test
  have hrooms : ChartTestRooms E t' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro sign j z _ l
      change (G.determination sign j).background z l = E.background (O.value z) l
      rw [hGdet, hOf]; rfl
    · intro sign j u hu
      change (G.room sign j).start < u at hu
      rw [hGrStart sign j] at hu
      obtain ⟨h1, h2⟩ := hG₁cut sign j u (lt_of_le_of_lt hSG₁ hu)
      change (G.room sign j).upper u ≤ (G.room sign j).side u + 2 * (G.room sign j).sideWidth u ∧
        (G.room sign j).sideWidth u ≤
          2 / (G.constant * t.path.rate j u * (1 + t.path.referenceLog j u) ^ G.bufferPower)
      rw [hGupper sign j, hGsideWidth sign j, hGside sign j, hGc, hGb]
      exact ⟨h1, h2⟩
    · change G.sidePower + 2 ≤ (G.bufferPower : ℝ)
      have hpower : G.sidePower = 2 := by
        calc
          G.sidePower = G₁.sidePower := hGp
          _ = Gwide.sidePower := hG₁p
          _ = WC.geometry.sidePower := rfl
          _ = 2 := WC.side_power
      have hbuffer : G.bufferPower = max Gwide.bufferPower 6 := by
        calc
          G.bufferPower = G₁.bufferPower := hGb
          _ = max Gwide.bufferPower 6 := hG₁b
      rw [hpower, hbuffer]
      have h6 : 6 ≤ max Gwide.bufferPower 6 := le_max_right _ _
      have h4 : 4 ≤ max Gwide.bufferPower 6 := by omega
      exact_mod_cast h4
    · intro sign j hj u hu
      change (G.room sign j).start < u at hu
      rw [hGrStart sign j] at hu
      change -(1 / t.path.rate j u) ≤ (G.room sign j).lower u
      rw [hGlowerZero sign j hj]
      exact hG₁low sign j hj u (lt_of_le_of_lt hSG₁ hu)
  have hfa : AnalyticOnNhd ℂ t'.ordinary.value Cx.region := by
    change AnalyticOnNhd ℂ O.value _; rw [hOf]; exact Cx.analytic
  have hdet' : ∀ sign j, t'.geometry.determination sign j =
      chartDetermination E t'.path t'.ordinary.value Cx.region Cx.region_open hfa := by
    intro sign j
    change G.determination sign j = _
    rw [hGdet sign j]
    exact chartDetermination_congr E t.path hOf.symm rfl _ _ _ _
  have hlog' : ∀ sign j z, z ∈ (t'.geometry.room sign j).domain → ChartLogRegion t'.path j z :=
    fun sign j z hz => hS₂ sign j z (hroom sign j z hz).1
      (by linarith [(hroom sign j z hz).2, hS_ge.1])
  -- the one-member family
  obtain ⟨T₀, h1, h2, h3, h4, hdiv⟩ := exists_pathThreshold H
  have hcdom : ∀ sign j l, (t'.geometry.room sign j).domain ⊆ (cb j l).domain := by
    intro sign j l z hz
    apply hcbdom j l
    have hw := hroomWC sign j z hz
    exact ⟨by linarith [(hroom sign j z hz).2, hS_ge.2.2.2.2.1], hw.2⟩
  have hcval : ∀ sign j l, Set.EqOn (cb j l).value
      (fun z => (t'.geometry.determination sign j).background z l)
      (t'.geometry.room sign j).domain := by
    intro sign j l z hz
    have hw := hroomWC sign j z hz
    rw [hcbval j l ⟨by linarith [(hroom sign j z hz).2, hS_ge.2.2.2.2.1], hw.2⟩]
    change _ = (G.determination sign j).background z l
    rw [hGdet]; rfl
  have ordinaryTaylor := t'.ordinaryDerivativeTaylor_of_derivativeHalfStrip Sder δder S
    hδder hDder_nonneg (max_lt hSder hS_ge.2.2.2.2.2.1)
    (fun z hz hw => by change ‖deriv O.value z‖ ≤ Dder; rw [hOf]; exact hDder z hz hw)
    (fun sign j z hz => ⟨(hroom sign j z hz).2.le, (hthinz_half sign j z hz).le.trans
      (div_le_div_of_nonneg_right (min_le_min (min_le_right δ δder) le_rfl) (by norm_num))⟩)
  obtain ⟨Tf, hTf⟩ := exists_singleTestFamily t' (s.family.free_rules ()) T₀ h1 h2 h3 h4 hdiv Mo hMo μ hμ
    (fun _ j l => cb j l) hcdom hcval (fun _ j l u => hcbref j l u)
    (fun z hz hw => O.forward_domain z (by
      have hz' : G.commonStart < z.re := hz
      rw [hGs] at hz'
      linarith [hS_ge.2.2.2.2.2.1]) hw)
    (fun sign j z hz => lt_of_lt_of_le (hthinz sign j z hz) (min_le_right _ _))
    (OrdinaryRoomGrowth.of_deriv_bound (fun _ : Unit => t') T₀ G.bufferPower (fun _ => le_rfl)
      Dder (fun _ sign j z hz _ _ => by
        -- room growth of the continued tests (04-calculus.tex:46–62): the rooms lie in the far
        -- thin half-strip where the chart path's ordinary derivative is bounded
        change ‖deriv O.value z‖ ≤ Dder
        rw [hOf]
        exact hDder z (by linarith [(hroom sign j z hz).2, hSder])
          (lt_of_lt_of_le (hthinz sign j z hz) ((min_le_left _ _).trans (min_le_right _ _)))))
    (by
      -- Vertical drift of the continued tests (04-calculus.tex:49–52,780–783), with the constants of
      -- the growth argument above: every continued room point `z` has `Sder < S < z.re` (`hroom`,
      -- `hSder`) and `|z.im| < δder` (`hthinz`, `min_le_left`, `min_le_right`). The vertical segment
      -- `w = z.re + (s * z.im) * I`, `s ∈ [0, 1]`, keeps the real part and lowers the height, so it
      -- lies in the same half-strip, where `hDder` bounds `‖deriv t.ordinary.value w‖` by `Dder`, and
      -- in `O.domain` (`O.forward_domain`: `O.start < S < z.re` by `hS_ge`, `|w.im| < O.halfWidth`);
      -- rewrite with `hOf`. Then `OrdinaryRoomDrift.of_vertical_deriv (fun _ : Unit => t') Dder`
      -- concludes, on the whole continued rooms.
      refine OrdinaryRoomDrift.of_vertical_deriv (fun _ : Unit => t') Dder
        (fun _ sign j z hz _ _ r hr => ?_)
      have hre : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).re = z.re := by simp
      have him : ((z.re : ℂ) + ((r * z.im : ℝ) : ℂ) * Complex.I).im = r * z.im := by simp
      have hle : |r * z.im| ≤ |z.im| := by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hr.2
      have hth := hthinz sign j z hz
      have hzre := (hroom sign j z hz).2
      refine ⟨O.forward_domain _ (by rw [hre]; linarith [hS_ge.2.2.2.2.2.1])
        (by rw [him]; exact lt_of_le_of_lt hle (lt_of_lt_of_le hth (min_le_right _ _))), ?_⟩
      change ‖deriv O.value _‖ ≤ Dder
      rw [hOf]
      exact hDder _ (by rw [hre]; linarith [hSder])
        (by
          rw [him]
          exact lt_of_le_of_lt hle
            (lt_of_lt_of_le hth ((min_le_left _ _).trans (min_le_right _ _))))) ordinaryTaylor
  have hTf' : Tf.test () = t' := congrFun hTf ()
  have selectedOld : SuppliedTest E t' (fun _ j => flagBandLift t'.path j) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro j
      change G.epsilon j ≤ 1 / 2
      rw [hGe, hG₁e]
      exact (WC.epsilon_bound j).trans (hceil_le j).2
    · obtain ⟨Cx', hCx'⟩ := Cx.congr
        (show t.ordinary.value = t'.ordinary.value from hOf.symm)
      refine ⟨Cx', fun sign j => ?_⟩
      rw [hdet' sign j]
      exact chartDetermination_congr E t'.path rfl hCx'.symm _ _ _ _
  have selectedTf : ∀ i, SuppliedTest E (Tf.test i)
      (fun _ j => flagBandLift (Tf.test i).path j) := by
    intro i
    cases i
    rw [hTf']
    exact selectedOld
  choose contexts determinations using (fun i => (selectedTf i).2.2)
  have roomsTf : ∀ i, ChartTestRooms E (Tf.test i) := by
    intro i
    cases i
    rw [hTf']
    exact hrooms
  have logsTf : ∀ i sign j z, z ∈ ((Tf.test i).geometry.room sign j).domain →
      ChartLogRegion (Tf.test i).path j z := by
    intro i
    cases i
    rw [hTf']
    exact hlog'
  obtain ⟨start, anchor, hsCut, haCut, Q, roomsQ, Ev₀, hEv₀l, hEv₀c⟩ :=
    chartFamilyEvaluation_after_startRestriction X R' Tf roomsTf
      contexts determinations logsTf
  have hcovQ : Q.family.Covers (X.plan R').comparisons := by
    intro e he
    rw [X.plan_comparisons R'] at he
    cases he
  obtain ⟨Ev, ⟨Bd⟩, hEvl, hEvc⟩ :=
    X.chart_bounds R' Unit Q.family hcovQ roomsQ Ev₀ hEv₀c
  let s' : PacketPathState X.core :=
    { request := W'
      family := Q.family
      evaluation := Ev
      bounds := Bd }
  have hp : (Q.family.test ()).path = t.path :=
    (Q.tests ()).path.trans (congrArg PacketTest.path hTf')
  have ho : (Q.family.test ()).ordinary.value = t.ordinary.value :=
    (congrArg OrdinaryTest.value
      ((Q.tests ()).ordinary.trans (congrArg PacketTest.ordinary hTf'))).trans hOf
  have hSelectedQ := SuppliedTest.of_startRestriction (Q.tests ()) (selectedTf ())
  have hLiftOld : (Ev ()).lift = (fun _ j => flagBandLift (Tf.test ()).path j) := by
    rw [hEvl (), hEv₀l (), (Q.tests ()).path]
  have hs' : SuppliedState X s' := by
    refine ⟨hEvc (), ?_⟩
    change SuppliedTest E (Q.family.test ()) (Ev ()).lift
    rw [hLiftOld]
    exact hSelectedQ
  refine ⟨s', hs',
    ⟨⟨(X.plan R').refines, hlater, X.plan_joins R', ?_, ?_, ?_, ?_⟩, ?_,
      (X.plan R').collar_window⟩, rfl, roomsQ ()⟩
  · change SamePacketPath t (Q.family.test ())
    exact ⟨(congrArg FreePath.freeLog hp).symm,
      (congrArg FreePath.referenceLog hp).symm,
      (congrArg FreePath.referenceBackground hp).symm,
      (congrArg FreePath.uncappedAnchor hp).symm,
      (congrArg FreePath.anchor hp).symm, ho.symm⟩
  · change t.workingAnchor ≤ (Q.family.test ()).workingAnchor
    calc
      t.workingAnchor ≤ t'.workingAnchor := ha'1
      _ = (Tf.test ()).workingAnchor := (congrArg PacketTest.workingAnchor hTf').symm
      _ ≤ anchor () := haCut ()
      _ = (Q.family.test ()).workingAnchor := (Q.tests ()).anchor.symm
  · change (Ev ()).lift = (s.evaluation ()).lift
    rw [hEvl (), hEv₀l (), hp, hlift]
  · intro sign j hj
    change (Q.family.test ()).geometry.epsilon j = t.geometry.epsilon j ∧
      ∀ u, ((Q.family.test ()).geometry.room sign j).start < u →
        (t.geometry.room sign j).start < u →
        ((Q.family.test ()).geometry.room sign j).good u = (t.geometry.room sign j).good u
    refine ⟨?_, fun u hu1 _ => ?_⟩
    · rw [(Q.tests ()).epsilon, hTf']
      change G.epsilon j = _
      rw [hGe]
      exact hRetainedEps j (by simpa [joins] using hj)
    · have hNewStart : start () < u := by
        simpa only [(Q.family.test ()).geometry.common_start, (Q.tests ()).start] using hu1
      have hU : ((Tf.test ()).geometry.room sign j).start < u := by
        rw [(Tf.test ()).geometry.common_start]
        exact lt_of_le_of_lt (hsCut ()) hNewStart
      rw [hTf'] at hU
      change (G.room sign j).start < u at hU
      rw [hGrStart sign j] at hU
      rw [(Q.tests ()).rooms sign j |>.2.1, hTf']
      change (G.room sign j).good u = _
      rw [hGgood sign j]
      exact hRetainedGood sign j (by simpa [joins] using hj) u hU

  · intro sign j hj z hz hOldStart
    have hzG : z ∈ (G.room sign j).collar := by
      change z ∈ ((Q.family.test ()).geometry.room sign j).collar at hz
      rw [(Q.tests ()).collars sign j] at hz
      have hzOld := hz.1
      rw [hTf'] at hzOld
      exact hzOld
    have hS_z : S < z.re := by
      have hzStart := hzG.1.1
      rw [hGrStart sign j] at hzStart
      exact hzStart
    have hjjoins : j ∈ joins := by simpa [joins] using hj
    have hwidthOld : (G.room sign j).collarWidth z.re ≤
        (t.geometry.room sign j).collarWidth z.re := hGwidthOld sign j hjjoins z.re
    have hgoodOld : (G.room sign j).good z.re = (t.geometry.room sign j).good z.re := by
      calc
        (G.room sign j).good z.re = (G₁.room sign j).good z.re := congrFun (hGgood sign j) z.re
        _ = (t.geometry.room sign j).good z.re := hRetainedGood sign j hjjoins z.re hS_z
    have hclose : |signedHeight sign z - (t.geometry.room sign j).good z.re| <
        (t.geometry.room sign j).collarWidth z.re := by
      calc
        |signedHeight sign z - (t.geometry.room sign j).good z.re| =
            |signedHeight sign z - (G.room sign j).good z.re| := by rw [← hgoodOld]
        _ < (G.room sign j).collarWidth z.re := hzG.2
        _ ≤ (t.geometry.room sign j).collarWidth z.re := hwidthOld
    have hOldOrd := (t.geometry.room sign j).ordered z.re hOldStart
    have hOldSideWidth := (t.geometry.room sign j).side_positive z.re hOldStart
    have hOldDomain : z ∈ (t.geometry.room sign j).domain := by
      change (t.geometry.room sign j).start < z.re ∧
        (t.geometry.room sign j).lower z.re < signedHeight sign z ∧
        signedHeight sign z < (t.geometry.room sign j).upper z.re
      refine ⟨hOldStart, ?_, ?_⟩
      · have h := (abs_lt.mp hclose).1
        linarith [hOldOrd.1]
      · have h := (abs_lt.mp hclose).2
        linarith [hOldOrd.2.1, hOldOrd.2.2, hOldSideWidth]
    exact ⟨hOldDomain, hclose⟩


end Hilbert16.OneRateLayers.PathSupply
