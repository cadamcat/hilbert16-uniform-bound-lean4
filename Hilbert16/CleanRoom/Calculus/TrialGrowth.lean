import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.GraphGrowth
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.CleanRoom.Calculus.ProvisionalBands
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.FlagContours.Slice
/-! # Growth at the points of a test on the real ray

The growth of a smooth function passes to limits of its inputs, with one constant and one level. So a lifted function
which grows at the strictly upward usable points of a region of heights grows at the input of every upward point of the
region: on the real ray the input is the limit of the inputs at the points just above.
Source: `02-flags.tex:352–364,401–407`; `04-calculus.tex:110–127,197–213,944–963`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open Hilbert16.FlagContours (atHeight_re signedHeight_atHeight atHeight_signedHeight)
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The growth of a function smooth on an open set passes to limits of inputs in the set, with one constant and one
level. Source: `04-calculus.tex:197–213,944–963`. -/
theorem GrowthAt.of_tendsto {d : ℕ} {h : ComplexSpace (d + k) → ℂ} {U : Set (ComplexSpace (d + k))}
    (openU : IsOpen U) (smooth : ContDiffOn ℝ (⊤ : ℕ∞) h U) {x : ComplexSpace (d + k)} (hx : x ∈ U) {j : Fin m}
    {K f : ℝ} {α : Type} {l : Filter α} [l.NeBot] {y : α → ComplexSpace (d + k)} (tend : Tendsto y l (𝓝 x))
    (grows : ∀ᶠ a in l, GrowthAt F h (y a) j K f) : GrowthAt F h x j K f := by
  have at_x : ContDiffAt ℝ (⊤ : ℕ∞) h x := smooth.contDiffAt (openU.mem_nhds hx)
  have cont (v : ComplexSpace (d + k)) : Tendsto (fun a => fderiv ℝ h (y a) v) l (𝓝 (fderiv ℝ h x v)) :=
    (((at_x.fderiv_right (m := 0) (by simp)).continuousAt).clm_apply continuousAt_const).tendsto.comp tend
  refine ⟨at_x.differentiableAt (by simp), fun v ord late => ?_, fun v early => ?_⟩
  · have zero : ∀ᶠ a in l, fderiv ℝ h (y a) v = 0 := grows.mono fun a g => g.2.1 v ord late
    exact tendsto_nhds_unique (cont v) (tendsto_const_nhds.congr' (zero.mono fun a e => e.symm))
  · exact le_of_tendsto ((continuous_norm.tendsto _).comp (cont v)) (grows.mono fun a g => g.2.2 v early)

/-- A lifted function which grows at the inputs of a test at the strictly upward usable points of an open region of
far points grows at the input of every upward point of the region where the input is continuous on the real ray.
Source: `02-flags.tex:352–364,401–407`; `04-calculus.tex:110–127,944–963`. -/
theorem growth_of_upward {n : ℕ} {b : Space n} {Q : PacketRequest m n k b} (T : PacketTest F n b Q) {Tag : Type}
    {H : LiftedFunction Tag (n + k)} {τ : Tag} {sign : Bool} {j : Fin m} {s K : ℝ} {region : Set ℂ}
    (openR : IsOpen region) (late : ∀ w ∈ region, s < w.re)
    (posUsable : ∀ w ∈ region, 0 < signedHeight sign w → w ∈ usablePacketBand T sign j)
    (grow : ∀ w, s < w.re → w ∈ usablePacketBand T sign j → 0 < signedHeight sign w →
      ∀ r : RepresentativeAt H τ (T.input w), GrowthAt F (H.value r.representative) (T.input w) j K
        (T.path.referenceLog j w.re))
    {z : ℂ} (hz : z ∈ region) (upward : 0 ≤ signedHeight sign z)
    (cont : signedHeight sign z = 0 → ContinuousAt T.input z) :
    ∀ r : RepresentativeAt H τ (T.input z), GrowthAt F (H.value r.representative) (T.input z) j K
      (T.path.referenceLog j z.re) := by
  intro r
  rcases upward.lt_or_eq with pos | zero
  · exact grow z (late z hz) (posUsable z hz pos) pos r
  have path : Tendsto (fun t : ℝ => atHeight sign z.re t) (𝓝[>] 0) (𝓝 z) := by
    have c : Continuous fun t : ℝ => atHeight sign z.re t := by
      unfold atHeight
      fun_prop
    have e : atHeight sign z.re 0 = z := by
      have h := atHeight_signedHeight sign z
      rw [← zero] at h
      exact h
    have t := c.tendsto 0
    rw [e] at t
    exact t.mono_left nhdsWithin_le_nhds
  have inputs : Tendsto (fun t => T.input (atHeight sign z.re t)) (𝓝[>] 0) (𝓝 (T.input z)) :=
    (cont zero.symm).tendsto.comp path
  refine GrowthAt.of_tendsto (H.domain_open r.representative) (H.smooth r.representative) r.contains inputs ?_
  have inRegion : ∀ᶠ t in 𝓝[>] (0 : ℝ), atHeight sign z.re t ∈ region := path.eventually (openR.mem_nhds hz)
  have inDom : ∀ᶠ t in 𝓝[>] (0 : ℝ), T.input (atHeight sign z.re t) ∈ H.domain r.representative :=
    inputs.eventually ((H.domain_open _).mem_nhds r.contains)
  filter_upwards [inRegion, inDom, self_mem_nhdsWithin] with t ht hd tpos
  have up : 0 < signedHeight sign (atHeight sign z.re t) := by
    rw [signedHeight_atHeight]
    exact tpos
  have re : (atHeight sign z.re t).re = z.re := atHeight_re sign z.re t
  have g := grow _ (late _ ht) (posUsable _ ht up) up ⟨r.representative, hd, r.same_lift⟩
  rw [re] at g
  exact g

/-- The input of a test is continuous at a point of the domains of its ordinary test and of its free path.
Source: `02-flags.tex:288–336`. -/
theorem PacketTest.input_continuousAt {n : ℕ} {b : Space n} {Q : PacketRequest m n k b} (T : PacketTest F n b Q)
    {z : ℂ} (inOrd : z ∈ T.ordinary.domain) (inPath : z ∈ T.path.domain) : ContinuousAt T.input z := by
  refine continuousAt_pi.mpr fun c => ?_
  refine Fin.addCases (fun a => ?_) (fun l => ?_) c
  · simp only [PacketTest.input, Fin.append_left]
    exact continuousAt_pi.mp (T.ordinary.holomorphic z inOrd).differentiableAt.continuousAt a
  · simp only [PacketTest.input, Fin.append_right]
    exact (analyticAt_cexp.comp ((analyticAt_pi_iff.mp (T.path.freeLog_analytic z inPath)) l)).continuousAt

#print axioms GrowthAt.of_tendsto
#print axioms growth_of_upward
#print axioms PacketTest.input_continuousAt

end Hilbert16.CleanRoom
