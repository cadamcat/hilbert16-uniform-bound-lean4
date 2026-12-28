import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlueGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstSeamPins
import Hilbert16.Separation.RateDefects
/-!
# Smooth gluing of the first two actual band functions

The literal weighted interpolation is locally a pure piece outside the
active transition. Inside it both original rooms are present. This gives
real regularity on the full original coupled domain and local identities
at the original closed-piece endpoints.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The literal two-piece interpolation with the actual smooth width. -/
def probeFirstGlue {sign : Bool} (B : BandRoom sign) (w : ℝ → ℝ)
    (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 - probeFirstCutoff B w z) * f z + probeFirstCutoff B w z * g z

theorem probeFirstGlue_inner_local {sign : Bool} (B : BandRoom sign) (w : ℝ → ℝ)
    (hpos : ∀ u, B.start < u → 0 < w u) (f g : ℂ → ℂ) {z : ℂ}
    (hz : B.start < z.re) (h : signedHeight sign z < B.good z.re) :
    probeFirstGlue B w f g =ᶠ[𝓝 z] f := by
  filter_upwards [probeFirstCutoff_eventually_zero B w hpos hz h] with v hv
  simp only [probeFirstGlue, hv, sub_zero, one_mul, zero_mul, add_zero]

theorem probeFirstGlue_outer_local {sign : Bool} (B : BandRoom sign) (w : ℝ → ℝ)
    (hw : Continuous w) (hpos : ∀ u, B.start < u → 0 < w u) (f g : ℂ → ℂ) {z : ℂ}
    (hz : B.start < z.re) (h : B.good z.re + w z.re / 2 < signedHeight sign z) :
    probeFirstGlue B w f g =ᶠ[𝓝 z] g := by
  filter_upwards [probeFirstCutoff_eventually_one B w hw hpos hz h] with v hv
  simp only [probeFirstGlue, hv, sub_self, zero_mul, one_mul, zero_add]

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The active pieces give smoothness at the point. The inner piece
is used only below the top of its collar. Source: 03-separation.tex:270–294. -/
theorem probeFirstGlue_contDiffAt (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1)
    (w : ℝ → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwidth : ∀ u, (G.room sign r).start < u →
      0 < w u ∧ w u ≤ (G.room sign r).collarWidth u)
    (f g : ℂ → ℂ) (z : ℂ) (hz : z ∈ coupledDomain G sign p)
    (hf : z ∈ (G.room sign r).domain →
      signedHeight sign z < (G.room sign r).good z.re + (G.room sign r).collarWidth z.re →
        ContDiffAt ℝ 1 f z)
    (hg : z ∈ (G.room sign p).domain → ContDiffAt ℝ 1 g z) :
    ContDiffAt ℝ 1 (probeFirstGlue (G.room sign r) w f g) z := by
  have hrooms := probe_first_coupled_rooms G sign r p hr hp z hz
  have hstart : (G.room sign r).start < z.re := by
    simpa only [G.common_start] using hrooms.1
  have hpositive := (hwidth z.re hstart).1
  have hminorant := (hwidth z.re hstart).2
  have hcollar := (G.room sign r).collar_positive z.re hstart
  have hpos := fun u hu => (hwidth u hu).1
  by_cases hlow : signedHeight sign z < (G.room sign r).good z.re
  · have hroot := hrooms.2.1 (by linarith)
    have h := hf hroot (by linarith)
    exact (h.congr_of_eventuallyEq
      (probeFirstGlue_inner_local _ w hpos f g hstart hlow))
  · by_cases hhigh : (G.room sign r).good z.re + w z.re / 2 < signedHeight sign z
    · have houter := hrooms.2.2 (by linarith)
      have h := hg houter
      exact (h.congr_of_eventuallyEq
        (probeFirstGlue_outer_local _ w hw.continuous hpos f g hstart hhigh))
    · have hroot := hrooms.2.1 (by linarith)
      have houter := hrooms.2.2 (by linarith)
      have hinner := hf hroot (by linarith)
      have houter' := hg houter
      have hχ : ContDiffAt ℝ 1 (probeFirstCutoff (G.room sign r) w) z :=
        ((probeFirstCutoff_contDiffOn _ w hw hpos).of_le (by simp)).contDiffAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hstart)
      exact (((contDiffAt_const.sub hχ).mul hinner).add (hχ.mul houter'))

/-- Band rates are smooth throughout their original rooms, so the
interpolated rates are smooth on the coupled domain. Source: 03-separation.tex:270–294. -/
theorem probeFirstGlue_contDiffOn (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1)
    (w : ℝ → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwidth : ∀ u, (G.room sign r).start < u →
      0 < w u ∧ w u ≤ (G.room sign r).collarWidth u)
    (f g : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f (G.room sign r).domain)
    (hg : ContDiffOn ℝ 1 g (G.room sign p).domain) :
    ContDiffOn ℝ 1 (probeFirstGlue (G.room sign r) w f g) (coupledDomain G sign p) := by
  intro z hz
  exact (probeFirstGlue_contDiffAt G sign r p hr hp w hw hwidth f g z hz
    (fun h _ => hf.contDiffAt ((Hilbert16.Separation.bandRoom_domain_isOpen _).mem_nhds h))
    (fun h => hg.contDiffAt ((Hilbert16.Separation.bandRoom_domain_isOpen _).mem_nhds h))).contDiffWithinAt

/-- The same interpolation is locally the named pure band function at
every closed pure piece, including both original collar endpoints. -/
theorem probe_first_glue_closed (G : AngularGeometry P) (sign : Bool)
    (r p : Fin m) (hr : r.val = 0) (hp : p.val = 1)
    (w : ℝ → ℝ) (hw : Continuous w)
    (hwidth : ∀ u, (G.room sign r).start < u →
      0 < w u ∧ w u ≤ (G.room sign r).collarWidth u)
    (v : Fin m → ℂ → ℂ) (j : Fin m) (hj : j ≤ p) (z : ℂ)
    (hz : z ∈ coupledClosedInterior G sign j p) :
    probeFirstGlue (G.room sign r) w (v r) (v p) =ᶠ[𝓝 z] v j := by
  have hstart : (G.room sign r).start < z.re := by
    rw [G.common_start]
    simpa only [G.common_start] using hz.1.1
  have hpos := fun u hu => (hwidth u hu).1
  rcases probe_first_closed_heights G sign r p hr hp j hj z hz with
    ⟨hjr, hlow⟩ | ⟨hjp, hhigh⟩
  · subst j
    exact probeFirstGlue_inner_local _ w hpos (v r) (v p) hstart hlow
  · subst j
    exact probeFirstGlue_outer_local _ w hw hpos (v r) (v p) hstart
      (by have := hwidth z.re hstart; linarith)

/-- Every original band scale is continuously differentiable on its room. -/
theorem probe_band_scale_contDiffOn (G : AngularGeometry P) (sign : Bool) (j l : Fin m) :
    ContDiffOn ℝ 1 ((G.determination sign j).scale l) (G.room sign j).domain := by
  rw [(Hilbert16.Separation.bandRoom_domain_isOpen (G.room sign j)).contDiffOn_iff]
  intro z hz
  have hlog : ContDiffAt ℝ 1 ((G.determination sign j).logarithm l) z :=
    (((G.determination sign j).logarithm_smooth l).of_le (by simp)).contDiffAt
      ((G.determination sign j).domain_open.mem_nhds (G.domain_inside sign j hz))
  exact Complex.contDiff_exp.contDiffAt.comp z hlog

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
