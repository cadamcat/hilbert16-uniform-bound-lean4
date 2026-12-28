import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.CollarTopology
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeightGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeights
/-!
# Local formulas of the extended seam cutoffs

The original left and right pins give constant neighbourhoods at both
collar edges. In the open collar the extension is the supplied cutoff.
Source: 03-separation.tex:270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}

theorem seam_extended_eq_on_collar (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar) :
    extendedSeamCutoff rule sign j hj z = (rule sign j hj).value z := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re := by linarith
  have hright : ¬(T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re ≤ signedHeight sign z := by linarith
  simp only [extendedSeamCutoff, ite_eq_right hleft, ite_eq_right hright]

theorem seam_extended_eq_zero_of_left_buffer (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re)
    (hheight : signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re / 2) :
    extendedSeamCutoff rule sign j hj z = 0 := by
  have hs : (T.geometry.room sign j).start < z.re := by
    rwa [T.geometry.common_start]
  have hw := (T.geometry.room sign j).collar_positive z.re hs
  by_cases hleft : signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re
  · simp only [extendedSeamCutoff, ite_eq_left hleft]
  · have hright : signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re := by linarith
    have hcollar := mem_collar_of_between_edges (T.geometry.room sign j) hs
      (lt_of_not_ge hleft) hright
    rw [seam_extended_eq_on_collar rule left right hj hcollar]
    exact left sign j hj z hcollar (by linarith)

theorem seam_extended_eq_one_of_right_buffer (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re)
    (hheight : (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z) :
    extendedSeamCutoff rule sign j hj z = 1 := by
  have hs : (T.geometry.room sign j).start < z.re := by
    rwa [T.geometry.common_start]
  have hw := (T.geometry.room sign j).collar_positive z.re hs
  have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re := by linarith
  by_cases hright : (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re ≤ signedHeight sign z
  · simp only [extendedSeamCutoff, ite_eq_right hleft, ite_eq_left hright]
  · have hcollar := mem_collar_of_between_edges (T.geometry.room sign j) hs
      (lt_of_not_ge hleft) (lt_of_not_ge hright)
    rw [seam_extended_eq_on_collar rule left right hj hcollar]
    exact right sign j hj z hcollar hheight

theorem seam_extended_eventuallyEq_zero (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re)
    (hheight : signedHeight sign z < (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re / 2) :
    extendedSeamCutoff rule sign j hj =ᶠ[𝓝 z] (fun _ => 0) := by
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  have hwidth := (inner_collarWidth_continuousAt T.geometry sign j hjnext hstart).comp
    Complex.continuous_re.continuousAt
  have hgood : ContinuousAt (fun w : ℂ => (T.geometry.room sign j).good w.re) z :=
    ((T.geometry.room sign j).continuous_good.comp Complex.continuous_re).continuousAt
  have hheightCont : ContinuousAt (signedHeight sign) z :=
    (continuous_const.mul Complex.continuous_im).continuousAt
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hstart,
    hheightCont.eventually_lt (hgood.sub (hwidth.div_const 2)) hheight] with w hw hbuffer
  exact seam_extended_eq_zero_of_left_buffer rule left right hj hw hbuffer.le

theorem seam_extended_eventuallyEq_one (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re)
    (hheight : (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re / 2 < signedHeight sign z) :
    extendedSeamCutoff rule sign j hj =ᶠ[𝓝 z] (fun _ => 1) := by
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  have hwidth := (inner_collarWidth_continuousAt T.geometry sign j hjnext hstart).comp
    Complex.continuous_re.continuousAt
  have hgood : ContinuousAt (fun w : ℂ => (T.geometry.room sign j).good w.re) z :=
    ((T.geometry.room sign j).continuous_good.comp Complex.continuous_re).continuousAt
  have hheightCont : ContinuousAt (signedHeight sign) z :=
    (continuous_const.mul Complex.continuous_im).continuousAt
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hstart,
    (hgood.add (hwidth.div_const 2)).eventually_lt hheightCont hheight] with w hw hbuffer
  exact seam_extended_eq_one_of_right_buffer rule left right hj hw hbuffer.le

theorem seam_extended_eventuallyEq_on_collar (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar) :
    extendedSeamCutoff rule sign j hj =ᶠ[𝓝 z] (rule sign j hj).value := by
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  filter_upwards [(inner_collar_isOpen T.geometry sign j hjnext).mem_nhds hz] with w hw
  exact seam_extended_eq_on_collar rule left right hj hw

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
