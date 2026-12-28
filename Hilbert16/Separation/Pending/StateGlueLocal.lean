import Hilbert16.Blueprint.CoupledCover
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.RateDefects
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.SeamExtension
import Hilbert16.Separation.StateGlue
import Hilbert16.Separation.StateSeams
/-!
# Local formulas of the gluing by state seams

The gluing is the band function near every closed pure piece, the two-piece
interpolation near every open collar, and smooth on the coupled domain when the
band functions are smooth on their rooms.
Source: 03-separation.tex:270–294.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {H : RateThreshold m}
  {p : Fin m}

private theorem seam_collar_lower_monotone {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    (geometry.room sign j).good u - (geometry.room sign j).collarWidth u ≤
      (geometry.room sign l).good u - (geometry.room sign l).collarWidth u := by
  rcases eq_or_lt_of_le hjl with rfl | h
  · rfl
  · have hsep := collar_edges_separated geometry sign hu h
    have hs : (geometry.room sign j).start < u := by rwa [geometry.common_start]
    have hw := (geometry.room sign j).collar_positive u hs
    linarith

private theorem seam_collar_upper_monotone {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    (geometry.room sign j).good u + (geometry.room sign j).collarWidth u ≤
      (geometry.room sign l).good u + (geometry.room sign l).collarWidth u := by
  rcases eq_or_lt_of_le hjl with rfl | h
  · rfl
  · have hsep := collar_edges_separated geometry sign hu h
    have hs : (geometry.room sign l).start < u := by rwa [geometry.common_start]
    have hw := (geometry.room sign l).collar_positive u hs
    linarith

private theorem seam_extended_eq_on_collar (σ : StateSeams T H p) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar) :
    σ.extended sign j hj z = (σ.rule sign j hj).value z := by
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re := by linarith
  have hright : ¬(T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re ≤ signedHeight sign z := by linarith
  simp only [StateSeams.extended, ite_eq_right hleft, ite_eq_right hright]

private theorem seam_extended_eq_zero_of_left_buffer (σ : StateSeams T H p) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re)
    (hheight : signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re / 2) :
    σ.extended sign j hj z = 0 := by
  have hs : (T.geometry.room sign j).start < z.re := by
    rwa [T.geometry.common_start]
  have hw := (T.geometry.room sign j).collar_positive z.re hs
  by_cases hleft : signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re
  · simp only [StateSeams.extended, ite_eq_left hleft]
  · have hright : signedHeight sign z < (T.geometry.room sign j).good z.re +
        (T.geometry.room sign j).collarWidth z.re := by linarith
    have hcollar := mem_collar_of_between_edges (T.geometry.room sign j) hs
      (lt_of_not_ge hleft) hright
    rw [seam_extended_eq_on_collar σ hj hcollar]
    exact σ.left sign j hj z hcollar (by linarith)

private theorem seam_extended_eq_one_of_right_buffer (σ : StateSeams T H p) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re)
    (hheight : (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re / 2 ≤ signedHeight sign z) :
    σ.extended sign j hj z = 1 := by
  have hs : (T.geometry.room sign j).start < z.re := by
    rwa [T.geometry.common_start]
  have hw := (T.geometry.room sign j).collar_positive z.re hs
  have hleft : ¬signedHeight sign z ≤ (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re := by linarith
  by_cases hright : (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re ≤ signedHeight sign z
  · simp only [StateSeams.extended, ite_eq_right hleft, ite_eq_left hright]
  · have hcollar := mem_collar_of_between_edges (T.geometry.room sign j) hs
      (lt_of_not_ge hleft) (lt_of_not_ge hright)
    rw [seam_extended_eq_on_collar σ hj hcollar]
    exact σ.right sign j hj z hcollar hheight

private theorem seam_extended_eventuallyEq_zero (σ : StateSeams T H p) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re)
    (hheight : signedHeight sign z < (T.geometry.room sign j).good z.re -
      (T.geometry.room sign j).collarWidth z.re / 2) :
    σ.extended sign j hj =ᶠ[𝓝 z] (fun _ => 0) := by
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  have hwidth := (inner_collarWidth_continuousAt T.geometry sign j hjnext hstart).comp
    Complex.continuous_re.continuousAt
  have hgood : ContinuousAt (fun w : ℂ => (T.geometry.room sign j).good w.re) z :=
    ((T.geometry.room sign j).continuous_good.comp Complex.continuous_re).continuousAt
  have hheightCont : ContinuousAt (signedHeight sign) z :=
    (continuous_const.mul Complex.continuous_im).continuousAt
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hstart,
    hheightCont.eventually_lt (hgood.sub (hwidth.div_const 2)) hheight] with w hw hbuffer
  exact seam_extended_eq_zero_of_left_buffer σ hj hw hbuffer.le

private theorem seam_extended_eventuallyEq_one (σ : StateSeams T H p) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hstart : T.geometry.commonStart < z.re)
    (hheight : (T.geometry.room sign j).good z.re +
      (T.geometry.room sign j).collarWidth z.re / 2 < signedHeight sign z) :
    σ.extended sign j hj =ᶠ[𝓝 z] (fun _ => 1) := by
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  have hwidth := (inner_collarWidth_continuousAt T.geometry sign j hjnext hstart).comp
    Complex.continuous_re.continuousAt
  have hgood : ContinuousAt (fun w : ℂ => (T.geometry.room sign j).good w.re) z :=
    ((T.geometry.room sign j).continuous_good.comp Complex.continuous_re).continuousAt
  have hheightCont : ContinuousAt (signedHeight sign) z :=
    (continuous_const.mul Complex.continuous_im).continuousAt
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hstart,
    (hgood.add (hwidth.div_const 2)).eventually_lt hheightCont hheight] with w hw hbuffer
  exact seam_extended_eq_one_of_right_buffer σ hj hw hbuffer.le

private theorem seam_extended_eventuallyEq_on_collar (σ : StateSeams T H p) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar) :
    σ.extended sign j hj =ᶠ[𝓝 z] (σ.rule sign j hj).value := by
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  filter_upwards [(inner_collar_isOpen T.geometry sign j hjnext).mem_nhds hz] with w hw
  exact seam_extended_eq_on_collar σ hj hw

private noncomputable def seamSequence (σ : StateSeams T H p) (sign : Bool) (z : ℂ)
    (a : ℕ) : ℂ :=
  if h : a < p.val then σ.extended sign ⟨a, h.trans p.isLt⟩ h z else 0

private theorem seamSequence_on_closed_piece (σ : StateSeams T H p) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j p)
    (a : Fin p.val) :
    (fun w => seamSequence σ sign w a.val) =ᶠ[𝓝 z]
      (fun _ => if a.val < j.val then 1 else 0) := by
  let s : Fin m := ⟨a.val, a.isLt.trans p.isLt⟩
  have hsp : s < p := a.isLt
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  have hs : (T.geometry.room sign s).start < z.re := by
    rwa [T.geometry.common_start]
  have hw := (T.geometry.room sign s).collar_positive z.re hs
  by_cases haj : a.val < j.val
  · have hjpos : 0 < j.val := by omega
    let prev : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hspre : s ≤ prev := by change a.val ≤ j.val - 1; omega
    have hmono := seam_collar_upper_monotone T.geometry sign hstart hspre
    have hbound := hz.2.1 hjpos
    have hbuffer : (T.geometry.room sign s).good z.re +
        (T.geometry.room sign s).collarWidth z.re / 2 < signedHeight sign z := by
      change (T.geometry.room sign prev).good z.re +
        (T.geometry.room sign prev).collarWidth z.re ≤ signedHeight sign z at hbound
      linarith
    simpa only [seamSequence, dite_eq_left a.isLt, ite_eq_left haj, s] using
      seam_extended_eventuallyEq_one σ hsp hstart hbuffer
  · have hjs : j ≤ s := le_of_not_gt haj
    have hjp : j < p := hjs.trans_lt hsp
    have hmono := seam_collar_lower_monotone T.geometry sign hstart hjs
    have hbound := hz.2.2 hjp
    have hbuffer : signedHeight sign z < (T.geometry.room sign s).good z.re -
        (T.geometry.room sign s).collarWidth z.re / 2 := by linarith
    simpa only [seamSequence, dite_eq_left a.isLt, ite_eq_right haj, s] using
      seam_extended_eventuallyEq_zero σ hsp hstart hbuffer

private theorem seamSequence_on_collar (σ : StateSeams T H p) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar)
    (a : Fin p.val) :
    (fun w => seamSequence σ sign w a.val) =ᶠ[𝓝 z]
      (fun w => if a.val < j.val then 1 else if a.val = j.val then
        (σ.rule sign j hj).value w else 0) := by
  let s : Fin m := ⟨a.val, a.isLt.trans p.isLt⟩
  have hsp : s < p := a.isLt
  have hstart : T.geometry.commonStart < z.re := by
    simpa only [T.geometry.common_start] using hz.1.1
  have hs : (T.geometry.room sign s).start < z.re := by
    rwa [T.geometry.common_start]
  have hw := (T.geometry.room sign s).collar_positive z.re hs
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  by_cases haj : a.val < j.val
  · have hsep := collar_edges_separated T.geometry sign hstart (show s < j from haj)
    have hbuffer : (T.geometry.room sign s).good z.re +
        (T.geometry.room sign s).collarWidth z.re / 2 < signedHeight sign z := by linarith
    simpa only [seamSequence, dite_eq_left a.isLt, ite_eq_left haj, s] using
      seam_extended_eventuallyEq_one σ hsp hstart hbuffer
  · by_cases heq : a.val = j.val
    · have hindex : (⟨a.val, a.isLt.trans p.isLt⟩ : Fin m) = j := Fin.ext heq
      simpa only [seamSequence, dite_eq_left a.isLt, ite_eq_right haj,
        ite_eq_left heq, hindex] using seam_extended_eventuallyEq_on_collar σ hj hz
    · have hjs : j < s := by change j.val < a.val; omega
      have hsep := collar_edges_separated T.geometry sign hstart hjs
      have hbuffer : signedHeight sign z < (T.geometry.room sign s).good z.re -
          (T.geometry.room sign s).collarWidth z.re / 2 := by linarith
      simpa only [seamSequence, dite_eq_left a.isLt, ite_eq_right haj,
        ite_eq_right heq, s] using seam_extended_eventuallyEq_zero σ hsp hstart hbuffer

private theorem seamGlue_closed (σ : StateSeams T H p) {sign : Bool} (v : Fin m → ℂ → ℂ)
    {j : Fin m} (hjp : j ≤ p) {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j p) :
    σ.glue sign v =ᶠ[𝓝 z] v j := by
  have hprofiles := eventually_all.mpr (seamSequence_on_closed_piece σ hz)
  filter_upwards [hprofiles] with w hw
  have hprevious : 0 < j.val → seamSequence σ sign w (j.val - 1) = 1 := by
    intro hjpos
    have hp : j.val - 1 < p.val := by change j.val ≤ p.val at hjp; omega
    simpa only [ite_eq_left (show j.val - 1 < j.val by omega)] using hw ⟨j.val - 1, hp⟩
  have hzero : ∀ a, j.val ≤ a → a < p.val → seamSequence σ sign w a = 0 := by
    intro a hja hap
    simpa only [ite_eq_right (not_lt.mpr hja)] using hw ⟨a, hap⟩
  have h := successiveInterpolation_on_piece (fun a => if h : a < m then v ⟨a, h⟩ w else 0)
    (seamSequence σ sign w) hjp hprevious hzero
  simp only [StateSeams.glue, dite_eq_left j.isLt] at h ⊢
  set_option maxRecDepth 8000 in
  exact h

private theorem seamGlue_collar (σ : StateSeams T H p) {sign : Bool} (v : Fin m → ℂ → ℂ)
    {j : Fin m} (hj : j < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar) :
    σ.glue sign v =ᶠ[𝓝 z] (fun w =>
      (1 - (σ.rule sign j hj).value w) * v j w +
      (σ.rule sign j hj).value w * v ⟨j.val + 1, by omega⟩ w) := by
  have hprofiles := eventually_all.mpr (seamSequence_on_collar σ hj hz)
  filter_upwards [hprofiles] with w hw
  have hprevious : 0 < j.val → seamSequence σ sign w (j.val - 1) = 1 := by
    intro hjpos
    have hp : j.val - 1 < p.val := by change j.val < p.val at hj; omega
    simpa only [ite_eq_left (show j.val - 1 < j.val by omega)] using hw ⟨j.val - 1, hp⟩
  have hzero : ∀ a, j.val < a → a < p.val → seamSequence σ sign w a = 0 := by
    intro a hja hap
    simpa only [ite_eq_right (not_lt.mpr hja.le), ite_eq_right (ne_of_gt hja)] using
      hw ⟨a, hap⟩
  have hχ : seamSequence σ sign w j.val = (σ.rule sign j hj).value w := by
    simpa only [lt_self_iff_false, ite_false, ite_eq_left rfl, ite_true] using
      hw ⟨j.val, hj⟩
  have h := successiveInterpolation_on_join (fun a => if h : a < m then v ⟨a, h⟩ w else 0)
    (seamSequence σ sign w) hj hprevious hzero
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  simp only [StateSeams.glue, hχ, dite_eq_left j.isLt, dite_eq_left hjnext] at h ⊢
  set_option maxRecDepth 8000 in
  exact h

theorem StateSeams.glue_local (σ : StateSeams T H p) (sign : Bool) (v : Fin m → ℂ → ℂ) :
    (∀ (j : Fin m), j ≤ p → ∀ z, z ∈ coupledClosedInterior T.geometry sign j p →
      σ.glue sign v =ᶠ[𝓝 z] v j) ∧
    (∀ (j : Fin m) (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      σ.glue sign v =ᶠ[𝓝 z] (fun w =>
        (1 - (σ.rule sign j hj).value w) * v j w +
          (σ.rule sign j hj).value w * v ⟨j.val + 1, by omega⟩ w)) ∧
    ((∀ j, ContDiffOn ℝ 1 (v j) (T.geometry.room sign j).domain) →
      ContDiffOn ℝ 1 (σ.glue sign v) (coupledDomain T.geometry sign p)) := by
  refine ⟨fun j hjp z hz => seamGlue_closed σ v hjp hz,
    fun j hj z hz => seamGlue_collar σ v hj hz, ?_⟩
  intro hv z hz
  rcases coupled_domain_closed_cover T.geometry sign p z hz with
    ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · have hvj := (hv j).contDiffAt
      ((bandRoom_domain_isOpen (T.geometry.room sign j)).mem_nhds hpiece.1)
    exact (hvj.congr_of_eventuallyEq (seamGlue_closed σ v hjp hpiece)).contDiffWithinAt
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    have hnext := (collar_inward_next T.geometry hjnext hcollar).1
    have ha := (hv j).contDiffAt
      ((bandRoom_domain_isOpen (T.geometry.room sign j)).mem_nhds hcollar.1)
    have hb := (hv next).contDiffAt
      ((bandRoom_domain_isOpen (T.geometry.room sign next)).mem_nhds hnext)
    have hχ := ((σ.rule sign j hj).smooth.contDiffAt
      ((inner_collar_isOpen T.geometry sign j hjnext).mem_nhds hcollar)).of_le
        (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
    have hmodel : ContDiffAt ℝ 1 (fun w =>
        (1 - (σ.rule sign j hj).value w) * v j w +
        (σ.rule sign j hj).value w * v next w) z :=
      ((contDiffAt_const.sub hχ).mul ha).add (hχ.mul hb)
    exact (hmodel.congr_of_eventuallyEq (seamGlue_collar σ v hj hcollar)).contDiffWithinAt

/-- Pointwise regularity of the gluing from the regularity, at the point, of the band functions it
reads near it. Source: 03-separation.tex:270–294. -/
theorem StateSeams.glue_contDiffAt (σ : StateSeams T H p) (sign : Bool) (v : Fin m → ℂ → ℂ)
    {z : ℂ} (hz : z ∈ coupledDomain T.geometry sign p)
    (hint : ∀ j, j ≤ p → z ∈ coupledClosedInterior T.geometry sign j p → ContDiffAt ℝ 1 (v j) z)
    (hcol : ∀ (j : Fin m) (hj : j < p), z ∈ (T.geometry.room sign j).collar →
      ContDiffAt ℝ 1 (v j) z ∧ ContDiffAt ℝ 1 (v ⟨j.val + 1, by omega⟩) z) :
    ContDiffAt ℝ 1 (σ.glue sign v) z := by
  rcases coupled_domain_closed_cover T.geometry sign p z hz with
    ⟨j, hjp, hpiece⟩ | ⟨j, hj, hcollar⟩
  · exact (hint j hjp hpiece).congr_of_eventuallyEq (seamGlue_closed σ v hjp hpiece)
  · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
    obtain ⟨ha, hb⟩ := hcol j hj hcollar
    have hχ := ((σ.rule sign j hj).smooth.contDiffAt
      ((inner_collar_isOpen T.geometry sign j hjnext).mem_nhds hcollar)).of_le
        (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
    have hmodel : ContDiffAt ℝ 1 (fun w =>
        (1 - (σ.rule sign j hj).value w) * v j w +
        (σ.rule sign j hj).value w * v ⟨j.val + 1, hjnext⟩ w) z :=
      ((contDiffAt_const.sub hχ).mul ha).add (hχ.mul hb)
    exact hmodel.congr_of_eventuallyEq (seamGlue_collar σ v hj hcollar)

end Hilbert16.Separation
