import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.RateDefects
/-!
Selected join cutoffs extend smoothly by zero and one beyond their collars.
The constant half-collar buffers preserve all derivatives at both edges,
as needed for the logarithm interpolation in §3, lines 270–294 and 379–411.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

/-- Points strictly between both collar edges lie in its actual open room. -/
theorem mem_collar_of_between_edges {sign : Bool} (B : BandRoom sign) {z : ℂ}
    (hstart : B.start < z.re)
    (hleft : B.good z.re - B.collarWidth z.re < signedHeight sign z)
    (hright : signedHeight sign z < B.good z.re + B.collarWidth z.re) : z ∈ B.collar := by
  have horder := B.ordered z.re hstart
  have hside := B.side_positive z.re hstart
  exact ⟨⟨hstart, horder.1.trans hleft, by linarith [horder.2.1, horder.2.2]⟩,
    abs_lt.mpr ⟨by linarith, by linarith⟩⟩

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Extend the selected cutoff by its constant outer values beyond the two
collar edges. Its values within the collar are the original selected ones. -/
noncomputable def extendedJoinCutoff (G : CoupledFamily A E p ell) (i : ι)
    (sign : Bool) (j : Fin m) (hj : j < p) (z : ℂ) : ℂ := by
  classical
  exact if signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re -
      ((A.test i).geometry.room sign j).collarWidth z.re then 0
    else if ((A.test i).geometry.room sign j).good z.re +
      ((A.test i).geometry.room sign j).collarWidth z.re ≤ signedHeight sign z then 1
    else ((G.packet i sign).joinRule j hj).value z

/-- The extension preserves every selected cutoff value on its actual collar. -/
theorem extendedJoinCutoff_eq_on_collar (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} (hj : j < p) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).collar) :
    extendedJoinCutoff G i sign j hj z = ((G.packet i sign).joinRule j hj).value z := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  have hleft : ¬signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re -
      ((A.test i).geometry.room sign j).collarWidth z.re := by linarith
  have hright : ¬((A.test i).geometry.room sign j).good z.re +
      ((A.test i).geometry.room sign j).collarWidth z.re ≤ signedHeight sign z := by linarith
  simp only [extendedJoinCutoff, ite_eq_right hleft, ite_eq_right hright]

/-- The zero buffer of the selected cutoff survives its extension. -/
theorem extendedJoinCutoff_eq_zero_of_left_buffer (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} (hj : j < p) {z : ℂ}
    (hstart : (A.test i).geometry.commonStart < z.re)
    (hheight : signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re -
      ((A.test i).geometry.room sign j).collarWidth z.re / 2) :
    extendedJoinCutoff G i sign j hj z = 0 := by
  have hs : ((A.test i).geometry.room sign j).start < z.re := by
    rwa [(A.test i).geometry.common_start]
  have hw := ((A.test i).geometry.room sign j).collar_positive z.re hs
  by_cases hleft : signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re -
      ((A.test i).geometry.room sign j).collarWidth z.re
  · simp only [extendedJoinCutoff, ite_eq_left hleft]
  · have hright : signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
        ((A.test i).geometry.room sign j).collarWidth z.re := by linarith
    have hcollar := mem_collar_of_between_edges _ hs (lt_of_not_ge hleft) hright
    rw [extendedJoinCutoff_eq_on_collar G hj hcollar]
    exact (G.packet i sign).join_left j hj z hcollar hheight

/-- The one buffer of the selected cutoff survives its extension. -/
theorem extendedJoinCutoff_eq_one_of_right_buffer (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} (hj : j < p) {z : ℂ}
    (hstart : (A.test i).geometry.commonStart < z.re)
    (hheight : ((A.test i).geometry.room sign j).good z.re +
      ((A.test i).geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z) :
    extendedJoinCutoff G i sign j hj z = 1 := by
  have hs : ((A.test i).geometry.room sign j).start < z.re := by
    rwa [(A.test i).geometry.common_start]
  have hw := ((A.test i).geometry.room sign j).collar_positive z.re hs
  have hleft : ¬signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re -
      ((A.test i).geometry.room sign j).collarWidth z.re := by linarith
  by_cases hright : ((A.test i).geometry.room sign j).good z.re +
      ((A.test i).geometry.room sign j).collarWidth z.re ≤ signedHeight sign z
  · simp only [extendedJoinCutoff, ite_eq_right hleft, ite_eq_left hright]
  · have hcollar := mem_collar_of_between_edges _ hs (lt_of_not_ge hleft) (lt_of_not_ge hright)
    rw [extendedJoinCutoff_eq_on_collar G hj hcollar]
    exact (G.packet i sign).join_right j hj z hcollar hheight

/-- The strict zero buffer supplies an actual constant neighborhood. -/
theorem extendedJoinCutoff_eventuallyEq_zero (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} (hj : j < p) {z : ℂ}
    (hstart : (A.test i).geometry.commonStart < z.re)
    (hheight : signedHeight sign z < ((A.test i).geometry.room sign j).good z.re -
      ((A.test i).geometry.room sign j).collarWidth z.re / 2) :
    extendedJoinCutoff G i sign j hj =ᶠ[𝓝 z] (fun _ => 0) := by
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  have hwidth := (inner_collarWidth_continuousAt (A.test i).geometry sign j hjnext hstart).comp
    Complex.continuous_re.continuousAt
  have hgood : ContinuousAt (fun w : ℂ => ((A.test i).geometry.room sign j).good w.re) z :=
    (((A.test i).geometry.room sign j).continuous_good.comp Complex.continuous_re).continuousAt
  have hheightCont : ContinuousAt (signedHeight sign) z :=
    (continuous_const.mul Complex.continuous_im).continuousAt
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hstart,
    hheightCont.eventually_lt (hgood.sub (hwidth.div_const 2)) hheight] with w hw hbuffer
  exact extendedJoinCutoff_eq_zero_of_left_buffer G hj hw hbuffer.le

/-- The strict one buffer supplies an actual constant neighborhood. -/
theorem extendedJoinCutoff_eventuallyEq_one (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} (hj : j < p) {z : ℂ}
    (hstart : (A.test i).geometry.commonStart < z.re)
    (hheight : ((A.test i).geometry.room sign j).good z.re +
      ((A.test i).geometry.room sign j).collarWidth z.re / 2 < signedHeight sign z) :
    extendedJoinCutoff G i sign j hj =ᶠ[𝓝 z] (fun _ => 1) := by
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  have hwidth := (inner_collarWidth_continuousAt (A.test i).geometry sign j hjnext hstart).comp
    Complex.continuous_re.continuousAt
  have hgood : ContinuousAt (fun w : ℂ => ((A.test i).geometry.room sign j).good w.re) z :=
    (((A.test i).geometry.room sign j).continuous_good.comp Complex.continuous_re).continuousAt
  have hheightCont : ContinuousAt (signedHeight sign) z :=
    (continuous_const.mul Complex.continuous_im).continuousAt
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hstart,
    (hgood.add (hwidth.div_const 2)).eventually_lt hheightCont hheight] with w hw hbuffer
  exact extendedJoinCutoff_eq_one_of_right_buffer G hj hw hbuffer.le

/-- On the open collar the extension retains the whole original germ. -/
theorem extendedJoinCutoff_eventuallyEq_on_collar (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} (hj : j < p) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).collar) :
    extendedJoinCutoff G i sign j hj =ᶠ[𝓝 z] ((G.packet i sign).joinRule j hj).value := by
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  filter_upwards [(inner_collar_isOpen (A.test i).geometry sign j hjnext).mem_nhds hz] with w hw
  exact extendedJoinCutoff_eq_on_collar G hj hw

/-- The actual extension is smooth on the entire common forward half-plane,
including both collar edges. -/
theorem contDiffOn_extendedJoinCutoff (G : CoupledFamily A E p ell)
    (i : ι) (sign : Bool) (j : Fin m) (hj : j < p) :
    ContDiffOn ℝ (⊤ : ℕ∞) (extendedJoinCutoff G i sign j hj)
      {z : ℂ | (A.test i).geometry.commonStart < z.re} := by
  intro z hstart
  have hs : ((A.test i).geometry.room sign j).start < z.re := by
    rwa [(A.test i).geometry.common_start]
  have hw := ((A.test i).geometry.room sign j).collar_positive z.re hs
  by_cases hleft : signedHeight sign z < ((A.test i).geometry.room sign j).good z.re -
      ((A.test i).geometry.room sign j).collarWidth z.re / 2
  · exact ((contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℂ => (0 : ℂ)) z).congr_of_eventuallyEq
      (extendedJoinCutoff_eventuallyEq_zero G hj hstart hleft)).contDiffWithinAt
  · by_cases hright : ((A.test i).geometry.room sign j).good z.re +
        ((A.test i).geometry.room sign j).collarWidth z.re / 2 < signedHeight sign z
    · exact ((contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : ℂ => (1 : ℂ)) z).congr_of_eventuallyEq
        (extendedJoinCutoff_eventuallyEq_one G hj hstart hright)).contDiffWithinAt
    · have hcollar := mem_collar_of_between_edges ((A.test i).geometry.room sign j) hs
        (by have := le_of_not_gt hleft; linarith) (by have := le_of_not_gt hright; linarith)
      have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
      have hχ := ((G.packet i sign).joinRule j hj).smooth.contDiffAt
        ((inner_collar_isOpen (A.test i).geometry sign j hjnext).mem_nhds hcollar)
      exact (hχ.congr_of_eventuallyEq
        (extendedJoinCutoff_eventuallyEq_on_collar G hj hcollar)).contDiffWithinAt

/-- The extended cutoff has no derivative defect outside its original
collar on the common forward half-plane. -/
theorem pathDefect_extendedJoinCutoff_eq_zero_off_collar (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {j : Fin m} (hj : j < p) {z : ℂ}
    (hstart : (A.test i).geometry.commonStart < z.re)
    (hz : z ∉ ((A.test i).geometry.room sign j).collar) :
    pathDefect (extendedJoinCutoff G i sign j hj) z = 0 := by
  have hs : ((A.test i).geometry.room sign j).start < z.re := by
    rwa [(A.test i).geometry.common_start]
  have hw := ((A.test i).geometry.room sign j).collar_positive z.re hs
  by_cases hleft : signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re -
      ((A.test i).geometry.room sign j).collarWidth z.re
  · rw [pathDefect_congr (extendedJoinCutoff_eventuallyEq_zero G hj hstart (by linarith))]
    exact pathDefect_eq_zero_of_differentiableAt (differentiableAt_const (0 : ℂ))
  · have hright : ((A.test i).geometry.room sign j).good z.re +
        ((A.test i).geometry.room sign j).collarWidth z.re ≤ signedHeight sign z := by
      by_contra h
      exact hz (mem_collar_of_between_edges _ hs (lt_of_not_ge hleft) (lt_of_not_ge h))
    rw [pathDefect_congr (extendedJoinCutoff_eventuallyEq_one G hj hstart (by linarith))]
    exact pathDefect_eq_zero_of_differentiableAt (differentiableAt_const (1 : ℂ))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.extendedJoinCutoff_eq_on_collar
#print axioms Hilbert16.Separation.extendedJoinCutoff_eventuallyEq_zero
#print axioms Hilbert16.Separation.extendedJoinCutoff_eventuallyEq_one
#print axioms Hilbert16.Separation.contDiffOn_extendedJoinCutoff
#print axioms Hilbert16.Separation.pathDefect_extendedJoinCutoff_eq_zero_off_collar
