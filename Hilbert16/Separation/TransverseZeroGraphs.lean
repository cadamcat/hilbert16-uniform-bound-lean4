import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.AngularClosure
import Hilbert16.Separation.BiasCorrections
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.ZeroCrossings
import Hilbert16.Separation.ZeroGraphs
/-!
Transverse downward zeros give continuous corrected sides without global
slice monotonicity. The entire positive graph region and its analytic
closure are retained. Source: §3, lines 413–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- Zeros ordered by the signs on their two sides vary continuously.
Only parameter continuity at fixed interior heights is required. -/
theorem continuousOn_zero_of_ordered_signs {s : Set ℝ} {a b root : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    (hf : ∀ u ∈ s, ∀ v ∈ Ioo (a u) (b u),
      ContinuousWithinAt (fun x => f x v) s u)
    (hroot : ∀ u ∈ s, root u ∈ Ioo (a u) (b u))
    (hsign : ∀ u ∈ s, ∀ v ∈ Ioo (a u) (b u),
      (0 < f u v ↔ v < root u) ∧ (f u v < 0 ↔ root u < v)) :
    ContinuousOn root s := by
  intro u hu
  have hmem := hroot u hu
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro l hl
    obtain ⟨v, hlv, hvr⟩ := exists_between (max_lt hmem.1 hl)
    have hv : v ∈ Ioo (a u) (b u) :=
      ⟨(le_max_left _ _).trans_lt hlv, hvr.trans hmem.2⟩
    have hpositive := (hsign u hu v hv).1.mpr hvr
    have hbounds : ∀ᶠ x in 𝓝[s] u, v ∈ Ioo (a x) (b x) :=
      ((ha u hu).eventually (gt_mem_nhds hv.1)).and
        ((hb u hu).eventually (lt_mem_nhds hv.2))
    filter_upwards [self_mem_nhdsWithin, hbounds,
      (hf u hu v hv).eventually (lt_mem_nhds hpositive)] with x hx hvx hfx
    exact ((le_max_right _ _).trans_lt hlv).trans ((hsign x hx v hvx).1.mp hfx)
  · intro l hl
    obtain ⟨v, hrv, hvl⟩ := exists_between (lt_min hmem.2 hl)
    have hv : v ∈ Ioo (a u) (b u) :=
      ⟨hmem.1.trans hrv, hvl.trans_le (min_le_left _ _)⟩
    have hnegative := (hsign u hu v hv).2.mpr hrv
    have hbounds : ∀ᶠ x in 𝓝[s] u, v ∈ Ioo (a x) (b x) :=
      ((ha u hu).eventually (gt_mem_nhds hv.1)).and
        ((hb u hu).eventually (lt_mem_nhds hv.2))
    filter_upwards [self_mem_nhdsWithin, hbounds,
      (hf u hu v hv).eventually (gt_mem_nhds hnegative)] with x hx hvx hfx
    exact ((hsign x hx v hvx).2.mp hfx).trans (hvl.trans_le (min_le_right _ _))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Negative vertical derivatives only at the actual outer zeros give
continuous unique corrected side graphs, positivity below them and full
complex closure admission. No slice monotonicity away from zeros is assumed. -/
theorem exists_coupled_outer_graphs_of_transverse_zeros (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {i : ι} {ub start : ℝ} {bias : ℂ → ℂ}
    (hstart : (A.test i).geometry.commonStart < start) (hcut : ub < start)
    (hcontinuous : ContinuousOn
      (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower)
      (fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩ {z : ℂ | ub < z.re}))
    (hinner : ∀ sign z,
      z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
      ub < z.re → 0 ≤ signedHeight sign z →
      signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re →
      0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower z).re)
    (hzero : ∀ sign u, start ≤ u →
      ∃ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.room sign p).side u),
        (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u v)).re = 0)
    (htransverse : ∀ sign u, start ≤ u → ∀ v ∈
      Ioo (((A.test i).geometry.room sign p).good u)
        (((A.test i).geometry.room sign p).side u),
      (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
        (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 →
      ∃ d : ℝ, d < 0 ∧ HasDerivAt
        (fun t : ℝ => (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u t)).re) d v) :
    ∃ side : Bool → ℝ → ℝ,
      (∀ sign, Continuous (side sign)) ∧
      (∀ sign u, start ≤ u →
        side sign u ∈ Ioo (((A.test i).geometry.room sign p).good u)
          (((A.test i).geometry.room sign p).side u) ∧
        (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower (atHeight sign u (side sign u))).re = 0 ∧
        (∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u),
          (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u v)).re = 0 ↔ v = side sign u) ∧
        (∀ v ∈ Ioo (((A.test i).geometry.room sign p).good u)
            (((A.test i).geometry.room sign p).side u),
          0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
            (A.test i).geometry.sidePower (atHeight sign u v)).re ↔ v < side sign u)) ∧
      let V := {z : ℂ | start < z.re ∧ ∀ sign, signedHeight sign z < side sign z.re}
      (closure V ⊆ fullCoupledDomain (rootClippedGeometry (A.test i).geometry) p ∩
        {z : ℂ | ub < z.re}) ∧
      ∀ z : ℂ, start ≤ z.re → (∀ sign, signedHeight sign z < side sign z.re) →
        0 < (inwardBiasedCoupledBarrier G i ub bias (A.test i).geometry.sideWeight
          (A.test i).geometry.sidePower z).re := by
  classical
  let geometry := (A.test i).geometry
  let barrier := inwardBiasedCoupledBarrier G i ub bias geometry.sideWeight geometry.sidePower
  let U := fullCoupledDomain (rootClippedGeometry geometry) p ∩ {z : ℂ | ub < z.re}
  have hU : IsOpen U := (rootClipped_fullCoupledDomain_isOpen Q i).inter
    (isOpen_lt continuous_const Complex.continuous_re)
  have hmem (sign : Bool) (u : ℝ) (hu : start ≤ u) (v : ℝ)
      (hv : v ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u)) :
      atHeight sign u v ∈ U := by
    have hroomStart : (geometry.room sign p).start < u := by
      rw [geometry.common_start]
      exact hstart.trans_le hu
    have hgood := ((geometry.room sign p).collar_small u hroomStart).1
    refine ⟨⟨sign, mem_rootClipped_coupledDomain_of_nonneg_below_outer_side
      geometry sign p ?_ ?_ ?_⟩, ?_⟩
    · simpa only [atHeight_re] using hstart.trans_le hu
    · simpa only [signedHeight_atHeight] using (hgood.trans hv.1).le
    · simpa only [signedHeight_atHeight, atHeight_re] using hv.2
    · simpa only [mem_ofPred_eq, atHeight_re] using hcut.trans_le hu
  let raw (sign : Bool) (u : ℝ) : ℝ :=
    if hu : start ≤ u then (hzero sign u hu).choose else 0
  have hraw (sign : Bool) (u : ℝ) (hu : start ≤ u) :
      raw sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u) ∧
        (barrier (atHeight sign u (raw sign u))).re = 0 := by
    dsimp only [raw]
    rw [dite_eq_left hu]
    exact (hzero sign u hu).choose_spec
  have hsigns (sign : Bool) (u : ℝ) (hu : start ≤ u) :
      ∀ v ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u),
        ((barrier (atHeight sign u v)).re = 0 ↔ v = raw sign u) ∧
        (0 < (barrier (atHeight sign u v)).re ↔ v < raw sign u) ∧
        ((barrier (atHeight sign u v)).re < 0 ↔ raw sign u < v) := by
    apply zero_signs_of_negative_deriv_at_zeros ?_ (htransverse sign u hu)
      (hraw sign u hu).1 (hraw sign u hu).2
    intro v hv
    have hpoint : ContinuousAt (fun z => (barrier z).re) (atHeight sign u v) :=
      Complex.continuous_re.continuousAt.comp
        ((hcontinuous _ (hmem sign u hu v hv)).continuousAt
          (hU.mem_nhds (hmem sign u hu v hv)))
    have hheight : Continuous (fun t : ℝ => atHeight sign u t) := by
      unfold atHeight
      fun_prop
    exact (hpoint.comp (f := fun t : ℝ => atHeight sign u t) (x := v)
      hheight.continuousAt).continuousWithinAt
  have hrawContinuous (sign : Bool) : ContinuousOn (raw sign) (Ici start) := by
    apply continuousOn_zero_of_ordered_signs
      (f := fun u v => (barrier (atHeight sign u v)).re)
      (geometry.room sign p).continuous_good.continuousOn
      (geometry.room sign p).continuous_side.continuousOn
    · intro u hu v hv
      have hpoint : ContinuousAt (fun z => (barrier z).re) (atHeight sign u v) :=
        Complex.continuous_re.continuousAt.comp
          ((hcontinuous _ (hmem sign u hu v hv)).continuousAt
            (hU.mem_nhds (hmem sign u hu v hv)))
      have hheight : Continuous (fun x : ℝ => atHeight sign x v) := by
        unfold atHeight
        fun_prop
      exact (hpoint.comp (f := fun x : ℝ => atHeight sign x v) (x := u)
        hheight.continuousAt).continuousWithinAt
    · exact fun u hu => (hraw sign u hu).1
    · exact fun u hu v hv => ⟨(hsigns sign u hu v hv).2.1, (hsigns sign u hu v hv).2.2⟩
  let side (sign : Bool) (u : ℝ) : ℝ := raw sign (max start u)
  have hsideContinuous (sign : Bool) : Continuous (side sign) :=
    (hrawContinuous sign).comp_continuous (continuous_const.max continuous_id)
      (fun u => le_max_left start u)
  have hside (sign : Bool) (u : ℝ) (hu : start ≤ u) : side sign u = raw sign u := by
    dsimp only [side]
    rw [max_eq_right hu]
  have hsides (sign : Bool) (u : ℝ) (hu : start ≤ u) :
      side sign u ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u) ∧
      (barrier (atHeight sign u (side sign u))).re = 0 ∧
      (∀ v ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u),
        (barrier (atHeight sign u v)).re = 0 ↔ v = side sign u) ∧
      (∀ v ∈ Ioo ((geometry.room sign p).good u) ((geometry.room sign p).side u),
        0 < (barrier (atHeight sign u v)).re ↔ v < side sign u) := by
    obtain ⟨hinterval, hroot⟩ := hraw sign u hu
    rw [← hside sign u hu] at hinterval hroot
    have hsign := hsigns sign u hu
    rw [← hside sign u hu] at hsign
    exact ⟨hinterval, hroot, fun v hv => (hsign v hv).1, fun v hv => (hsign v hv).2.1⟩
  refine ⟨side, hsideContinuous, hsides, ?_, ?_⟩
  · apply closure_subset_rootClipped_forward_cut geometry p side hsideContinuous hstart hcut
    · exact fun sign u hu => (hsides sign u hu).1.2
    · exact fun z hz => ⟨hz.1.le, fun sign => (hz.2 sign).le⟩
  · intro z hre hz
    obtain ⟨sign, hheight⟩ : ∃ sign, 0 ≤ signedHeight sign z := by
      by_cases him : 0 ≤ z.im
      · exact ⟨true, by simpa [signedHeight, lateralSign] using him⟩
      · exact ⟨false, by simpa [signedHeight, lateralSign] using (lt_of_not_ge him).le⟩
    obtain ⟨hinterval, _, _, hsign⟩ := hsides sign z.re hre
    have holdSide := (hz sign).trans hinterval.2
    have hold : z ∈ coupledDomain (rootClippedGeometry geometry) sign p :=
      mem_rootClipped_coupledDomain_of_nonneg_below_outer_side geometry sign p
        (hstart.trans_le hre) hheight holdSide
    by_cases hgood : signedHeight sign z ≤ (geometry.room sign p).good z.re
    · exact hinner sign z hold (hcut.trans_le hre) hheight hgood
    · have hv : signedHeight sign z ∈ Ioo ((geometry.room sign p).good z.re)
          ((geometry.room sign p).side z.re) := ⟨lt_of_not_ge hgood, holdSide⟩
      have hpositive := (hsign _ hv).mpr (hz sign)
      simpa only [atHeight_signedHeight] using hpositive

end Hilbert16.Separation

#print axioms Hilbert16.Separation.continuousOn_zero_of_ordered_signs
#print axioms Hilbert16.Separation.exists_coupled_outer_graphs_of_transverse_zeros
