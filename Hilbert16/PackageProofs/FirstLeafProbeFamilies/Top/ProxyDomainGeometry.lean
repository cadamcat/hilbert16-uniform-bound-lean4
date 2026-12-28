import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
/-!
# The full proxy domain between its two outer sides

The central room's lower boundary is controlled by the opposite good
contour. Together with the nested side contours this bounds both signed
heights, including points read through the other lateral determination.
Source: 03-separation.tex:270–294,321–433,825–848.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Nested contours give the ordering of the actual side heights. -/
theorem probe_side_height_strictMono (Q : AngularGeometry P) (sign : Bool)
    {u : ℝ} (hu : Q.commonStart < u) :
    StrictMono (fun j => (Q.room sign j).side u) := by
  cases m with
  | zero => exact fun i => Fin.elim0 i
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : (Q.room sign j.castSucc).start < u := by rwa [Q.common_start]
    have hn : (Q.room sign j.succ).start < u := by rwa [Q.common_start]
    have hnest := Q.contours_nested sign j.castSucc (Nat.succ_lt_succ j.isLt) u hu
    have hside := (Q.room sign j.castSucc).side_positive u hj
    have hnext := (Q.room sign j.succ).side_positive u hn
    have hcollar := (Q.room sign j.succ).collar_positive u hn
    have horder := ((Q.room sign j.succ).ordered u hn).2.1
    change (Q.room sign j.castSucc).side u + (Q.room sign j.castSucc).sideWidth u <
      (Q.room sign j.succ).good u - (Q.room sign j.succ).collarWidth u at hnest
    linarith

/-- Each stopped inner piece remains below the outer side. -/
theorem probe_coupled_below_side (Q : AngularGeometry P) {sign : Bool} {p : Fin m}
    {z : ℂ} (hz : z ∈ coupledDomain Q sign p) :
    signedHeight sign z < (Q.room sign p).side z.re := by
  obtain ⟨j, hjp, hj, hstop⟩ := hz
  have hstart : Q.commonStart < z.re := by simpa only [Q.common_start] using hj.1
  by_cases hlt : j < p
  · have hinner : signedHeight sign z < (Q.room sign j).good z.re +
        (Q.room sign j).collarWidth z.re := by simpa only [ite_eq_left hlt] using hstop
    have hwidth := (Q.room sign j).side_positive z.re hj.1
    have horder := ((Q.room sign j).ordered z.re hj.1).2.1
    exact (show signedHeight sign z < (Q.room sign j).side z.re by linarith).trans_le
      ((probe_side_height_strictMono Q sign hstart).monotone hjp)
  · simpa only [ite_eq_right hlt] using hstop

/-- The central lower edge bounds all the stopped pieces on that side. -/
theorem probe_coupled_above_root (Q : AngularGeometry P) {sign : Bool} {p r : Fin m}
    (hr : r.val = 0) {z : ℂ} (hz : z ∈ coupledDomain Q sign p) :
    (Q.room sign r).lower z.re < signedHeight sign z := by
  obtain ⟨j, -, hj, -⟩ := hz
  by_cases heq : j = r
  · simpa only [heq] using hj.2.1
  · have hjpos : 0 < j.val := by
      have hne : j.val ≠ r.val := fun h => heq (Fin.ext h)
      omega
    have hstart : Q.commonStart < z.re := by simpa only [Q.common_start] using hj.1
    have hrs : (Q.room sign r).start < z.re := by rwa [Q.common_start]
    have hroot := (Q.root_ray r hr sign z.re hrs).2.1
    simp only [signedHeight, Complex.ofReal_im, Complex.ofReal_re, mul_zero] at hroot
    let prev : Fin m := ⟨j.val - 1, by omega⟩
    have hprev : (Q.room sign prev).start < z.re := by rwa [Q.common_start]
    have hsmall := (Q.room sign prev).collar_small z.re hprev
    have hlow := hj.2.1
    rw [Q.entering_boundary sign j hjpos z.re hstart] at hlow
    change (Q.room sign prev).good z.re - (Q.room sign prev).collarWidth z.re <
      signedHeight sign z at hlow
    linarith

/-- Every actual full-domain point lies between both outer side graphs. -/
theorem probe_full_coupled_side_bounds (Q : AngularGeometry P) (p : Fin m)
    {z : ℂ} (hz : z ∈ fullCoupledDomain Q p) :
    ∀ sign, signedHeight sign z < (Q.room sign p).side z.re := by
  obtain ⟨s, hs⟩ := hz
  have ⟨j, _, hj, _⟩ := hs
  have hstart : Q.commonStart < z.re := by simpa only [Q.common_start] using hj.1
  let r : Fin m := ⟨0, by have := p.isLt; omega⟩
  have hrs : (Q.room (!s) r).start < z.re := by rwa [Q.common_start]
  have horder := ((Q.room (!s) r).ordered z.re hrs).2.1
  have hwidth := (Q.room (!s) r).collar_positive z.re hrs
  have hside := (Q.room (!s) r).side_positive z.re hrs
  have hgood : (Q.room (!s) r).good z.re < (Q.room (!s) p).side z.re :=
    (show (Q.room (!s) r).good z.re < (Q.room (!s) r).side z.re by linarith).trans_le
      ((probe_side_height_strictMono Q (!s) hstart).monotone (by change 0 ≤ p.val; omega))
  intro sign
  by_cases heq : sign = s
  · subst sign
    exact probe_coupled_below_side Q hs
  · have hsign : sign = !s := by cases sign <;> cases s <;> simp_all
    rw [hsign]
    have hflip : signedHeight (!s) z = -signedHeight s z := by
      cases s <;> simp [signedHeight, lateralSign]
    have hlower := probe_coupled_above_root Q (p := p) (r := r) rfl hs
    have hfirst := Q.first_lower r rfl s z.re hstart
    rw [hflip]
    linarith

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
