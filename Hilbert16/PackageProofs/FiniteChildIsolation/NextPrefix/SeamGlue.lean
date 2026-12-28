import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Interpolation
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamLocalCutoffs
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeightGeometry
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.SeamWeights
/-!
# Local formulas for interpolation through the original seams

The literal finite recursion is a pure band function near each closed
piece and the two adjacent band functions near each open collar.
Source: 03-separation.tex:270–294.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R} {p : Fin m}

def seamSequence (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar) (sign : Bool) (z : ℂ)
    (a : ℕ) : ℂ :=
  if h : a < p.val then extendedSeamCutoff rule sign ⟨a, h.trans p.isLt⟩ h z else 0

/-- Interpolate the band functions through the supplied original seams. -/
def seamGlue
    (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (sign : Bool) (v : Fin m → ℂ → ℂ) (z : ℂ) : ℂ :=
  successiveInterpolation (fun a => if h : a < m then v ⟨a, h⟩ z else 0)
    (seamSequence rule sign z) p.val

theorem seamSequence_on_closed_piece (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) {sign : Bool}
    {j : Fin m} {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j p)
    (a : Fin p.val) :
    (fun w => seamSequence rule sign w a.val) =ᶠ[𝓝 z]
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
    have hmono := seam_collar_upper_mono T.geometry sign hstart hspre
    have hbound := hz.2.1 hjpos
    have hbuffer : (T.geometry.room sign s).good z.re +
        (T.geometry.room sign s).collarWidth z.re / 2 < signedHeight sign z := by
      change (T.geometry.room sign prev).good z.re +
        (T.geometry.room sign prev).collarWidth z.re ≤ signedHeight sign z at hbound
      linarith
    simpa only [seamSequence, dite_eq_left a.isLt, ite_eq_left haj, s] using
      seam_extended_eventuallyEq_one rule left right hsp hstart hbuffer
  · have hjs : j ≤ s := le_of_not_gt haj
    have hjp : j < p := hjs.trans_lt hsp
    have hmono := seam_collar_lower_mono T.geometry sign hstart hjs
    have hbound := hz.2.2 hjp
    have hbuffer : signedHeight sign z < (T.geometry.room sign s).good z.re -
        (T.geometry.room sign s).collarWidth z.re / 2 := by linarith
    simpa only [seamSequence, dite_eq_left a.isLt, ite_eq_right haj, s] using
      seam_extended_eventuallyEq_zero rule left right hsp hstart hbuffer

theorem seamSequence_on_collar (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) {sign : Bool}
    {j : Fin m} (hj : j < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar)
    (a : Fin p.val) :
    (fun w => seamSequence rule sign w a.val) =ᶠ[𝓝 z]
      (fun w => if a.val < j.val then 1 else if a.val = j.val then
        (rule sign j hj).value w else 0) := by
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
      seam_extended_eventuallyEq_one rule left right hsp hstart hbuffer
  · by_cases heq : a.val = j.val
    · have hindex : (⟨a.val, a.isLt.trans p.isLt⟩ : Fin m) = j := Fin.ext heq
      simpa only [seamSequence, dite_eq_left a.isLt, ite_eq_right haj,
        ite_eq_left heq, hindex] using seam_extended_eventuallyEq_on_collar rule left right hj hz
    · have hjs : j < s := by change j.val < a.val; omega
      have hsep := collar_edges_separated T.geometry sign hstart hjs
      have hbuffer : signedHeight sign z < (T.geometry.room sign s).good z.re -
          (T.geometry.room sign s).collarWidth z.re / 2 := by linarith
      simpa only [seamSequence, dite_eq_left a.isLt, ite_eq_right haj,
        ite_eq_right heq, s] using seam_extended_eventuallyEq_zero rule left right hsp hstart hbuffer

theorem seamGlue_closed (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) {sign : Bool} (v : Fin m → ℂ → ℂ)
    {j : Fin m} (hjp : j ≤ p) {z : ℂ} (hz : z ∈ coupledClosedInterior T.geometry sign j p) :
    seamGlue rule sign v =ᶠ[𝓝 z] v j := by
  have hprofiles := eventually_all.mpr (seamSequence_on_closed_piece rule left right hz)
  filter_upwards [hprofiles] with w hw
  have hprevious : 0 < j.val → seamSequence rule sign w (j.val - 1) = 1 := by
    intro hjpos
    have hp : j.val - 1 < p.val := by change j.val ≤ p.val at hjp; omega
    simpa only [ite_eq_left (show j.val - 1 < j.val by omega)] using hw ⟨j.val - 1, hp⟩
  have hzero : ∀ a, j.val ≤ a → a < p.val → seamSequence rule sign w a = 0 := by
    intro a hja hap
    simpa only [ite_eq_right (not_lt.mpr hja)] using hw ⟨a, hap⟩
  have h := successiveInterpolation_on_piece (fun a => if h : a < m then v ⟨a, h⟩ w else 0)
    (seamSequence rule sign w) hjp hprevious hzero
  simp only [seamGlue, dite_eq_left j.isLt] at h ⊢
  set_option maxRecDepth 8000 in
  exact h

theorem seamGlue_collar (rule : ∀ sign (j : Fin m), j < p → SeamCutoff (T.geometry.room sign j).collar)
    (left : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      signedHeight sign z ≤ (T.geometry.room sign j).good z.re → (rule sign j hj).value z = 0)
    (right : ∀ sign j (hj : j < p) z, z ∈ (T.geometry.room sign j).collar →
      (T.geometry.room sign j).good z.re + (T.geometry.room sign j).collarWidth z.re / 2 ≤
        signedHeight sign z → (rule sign j hj).value z = 1) {sign : Bool} (v : Fin m → ℂ → ℂ)
    {j : Fin m} (hj : j < p) {z : ℂ} (hz : z ∈ (T.geometry.room sign j).collar) :
    seamGlue rule sign v =ᶠ[𝓝 z] (fun w =>
      (1 - (rule sign j hj).value w) * v j w +
      (rule sign j hj).value w * v ⟨j.val + 1, by omega⟩ w) := by
  have hprofiles := eventually_all.mpr (seamSequence_on_collar rule left right hj hz)
  filter_upwards [hprofiles] with w hw
  have hprevious : 0 < j.val → seamSequence rule sign w (j.val - 1) = 1 := by
    intro hjpos
    have hp : j.val - 1 < p.val := by change j.val < p.val at hj; omega
    simpa only [ite_eq_left (show j.val - 1 < j.val by omega)] using hw ⟨j.val - 1, hp⟩
  have hzero : ∀ a, j.val < a → a < p.val → seamSequence rule sign w a = 0 := by
    intro a hja hap
    simpa only [ite_eq_right (not_lt.mpr hja.le), ite_eq_right (ne_of_gt hja)] using
      hw ⟨a, hap⟩
  have hχ : seamSequence rule sign w j.val = (rule sign j hj).value w := by
    simpa only [lt_self_iff_false, ite_false, ite_eq_left rfl, ite_true] using
      hw ⟨j.val, hj⟩
  have h := successiveInterpolation_on_join (fun a => if h : a < m then v ⟨a, h⟩ w else 0)
    (seamSequence rule sign w) hj hprevious hzero
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  simp only [seamGlue, hχ, dite_eq_left j.isLt, dite_eq_left hjnext] at h ⊢
  set_option maxRecDepth 8000 in
  exact h

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
