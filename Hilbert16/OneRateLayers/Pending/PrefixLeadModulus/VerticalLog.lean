import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.RoomSegment
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RealAnchors
import Hilbert16.Separation.RootLogarithms
/-! # Real variation of a retained logarithm from the real ray -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

/-- Select one logarithm on the union of a lateral chain of rooms. -/
def gluedLog (T : PacketTest F n b R) (sign : Bool) (l : Fin m) (z : ℂ) : ℂ := by
  classical
  exact if h : ∃ j, z ∈ (T.geometry.room sign j).domain then
    (T.geometry.determination sign h.choose).logarithm l z
  else 0

/-- Common chart backgrounds make the selection independent of the room. -/
theorem gluedLog_eq (E : FlagChartExtension C) (T : PacketTest F n b R)
    (hrooms : ChartTestRooms E T) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (l : Fin m) :
    gluedLog T sign l z = (T.geometry.determination sign j).logarithm l z := by
  have h : ∃ j, z ∈ (T.geometry.room sign j).domain := ⟨j, hz⟩
  rw [gluedLog, dif_pos h]
  exact band_logarithms_eq_of_background_eq T.geometry h.choose_spec hz
    (fun r => (hrooms.1 sign h.choose z h.choose_spec r).trans
      (hrooms.1 sign j z hz r).symm) l

/-- Integrating the vertical real-speed estimate through the overlapping
rooms improves the absolute angular error by a height-times-rate factor. -/
theorem vertical_log_real_loss (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ t, ChartTestRooms E (T.test t))
    (t : ι) {sign : Bool} {j l : Fin m} {z : ℂ} (hjl : j ≤ l)
    (hz : z ∈ ((T.test t).geometry.room sign j).domain)
    (hheight : 0 ≤ signedHeight sign z) :
    |(((T.test t).geometry.determination sign j).logarithm l z).re -
        (T.test t).path.referenceLog l z.re| ≤
      signedHeight sign z * (T.test t).geometry.error.value z.re *
        (T.test t).path.rate l z.re := by
  let G := (T.test t).geometry
  let P := (T.test t).path
  let f : ℝ → ℝ := fun v => (gluedLog (T.test t) sign l (atHeight sign z.re v)).re
  have hbound : ∀ v ∈ Icc (0 : ℝ) (signedHeight sign z),
      DifferentiableAt ℝ f v ∧ ‖deriv f v‖ ≤ G.error.value z.re * P.rate l z.re := by
    intro v hv
    obtain ⟨j', hj', hvj'⟩ := vertical_segment_covered G hz hheight v hv
    have hret : j' ≤ l := hj'.trans hjl
    let g : ℂ → ℝ := fun w => ((G.determination sign j').logarithm l w).re
    have hgd : DifferentiableAt ℝ g (atHeight sign z.re v) :=
      Complex.reCLM.differentiableAt.comp _ (band_logarithm_differentiableAt G hvj' l)
    have hof : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 v := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := v))
    have hatt : HasDerivAt (fun w => atHeight sign z.re w)
        ((lateralSign sign : ℂ) * Complex.I) v := by
      simpa [atHeight, mul_comm, mul_left_comm, mul_assoc] using
        (hof.mul_const ((lateralSign sign : ℂ) * Complex.I)).const_add (z.re : ℂ)
    have hd := hgd.hasFDerivAt.comp_hasDerivAt v hatt
    have heq : f =ᶠ[𝓝 v] (fun w => g (atHeight sign z.re w)) := by
      have hopen := (bandRoom_domain_isOpen (G.room sign j')).mem_nhds hvj'
      have hnear := hatt.continuousAt.tendsto.eventually hopen
      filter_upwards [hnear] with w hw
      exact congrArg Complex.re (gluedLog_eq E (T.test t) (hrooms t) hw l)
    have hdf : HasDerivAt f
        (fderiv ℝ g (atHeight sign z.re v) ((lateralSign sign : ℂ) * Complex.I)) v :=
      hd.congr_of_eventuallyEq heq
    refine ⟨hdf.differentiableAt, ?_⟩
    rw [hdf.deriv, Real.norm_eq_abs]
    have hs := G.vertical_real_speed sign j' l (atHeight sign z.re v) hret hvj'
    rw [atHeight_re] at hs
    cases sign <;> simpa [lateralSign, map_neg, g] using hs
  have hvar := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun v hv => (hbound v hv).1) (fun v hv => (hbound v hv).2)
    (convex_Icc (0 : ℝ) (signedHeight sign z))
    (left_mem_Icc.mpr hheight) (right_mem_Icc.mpr hheight)
  have hu : G.commonStart < z.re := by
    simpa only [(T.test t).geometry.common_start] using hz.1
  let root : Fin m := ⟨0, by have := j.isLt; omega⟩
  have hroot : (z.re : ℂ) ∈ (G.room sign root).domain :=
    G.root_ray root rfl sign z.re (by rwa [G.common_start])
  have hf0 : f 0 = P.referenceLog l z.re := by
    change (gluedLog (T.test t) sign l (atHeight sign z.re 0)).re = _
    have hat : atHeight sign z.re 0 = (z.re : ℂ) := by simp [atHeight]
    rw [hat, gluedLog_eq E (T.test t) (hrooms t) hroot,
      band_logarithm_eq_reference_on_real (A := T) t sign root l hroot]
    rfl
  have hfh : f (signedHeight sign z) = ((G.determination sign j).logarithm l z).re := by
    dsimp only [f]
    rw [atHeight_signedHeight, gluedLog_eq E (T.test t) (hrooms t) hz]
  rw [hf0, hfh, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg hheight] at hvar
  exact hvar.trans_eq (by ring)

end Hilbert16.OneRateLayers.PrefixLeadModulus
