import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Seam cutoff constructors and piece-coverage helpers

A `SeamCutoff` restricts along collar inclusions while retaining its literal
value function (`SeamCutoff.mono`), and any smooth center and width functions on
the open forward ray produce an explicit `SeamCutoff` on `B.collar` via
`Real.smoothTransition` with exact `0`/`1` outer half-collar pins. We also
record the direct evaluation-domain coverage of coupled pieces from requested
raw band labels (`PacketEvaluation.coupledPieceCoverage_of_rawLabels`).
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

/-- Restricting a seam cutoff to a smaller collar preserves its literal value
function and smoothness. Source: 03-separation.tex:270–294,1065–1116. -/
def SeamCutoff.mono {domain domain' : Set ℂ} (h : domain' ⊆ domain)
    (S : SeamCutoff domain) : SeamCutoff domain' where
  value := S.value
  smooth := S.smooth.mono h
  real_range := fun z hz => S.real_range z (h hz)

@[simp]
theorem SeamCutoff.mono_value {domain domain' : Set ℂ} (h : domain' ⊆ domain)
    (S : SeamCutoff domain) :
    (S.mono h).value = S.value := rfl

/-- Explicit real-valued transition formula across a vertical collar with
center `g z.re` and active width `w z.re`. -/
def seamCutoffValue (sign : Bool) (g w : ℝ → ℝ) (z : ℂ) : ℂ :=
  ((Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re) : ℝ) : ℂ)

theorem contDiff_signedHeight (sign : Bool) {n : WithTop ℕ∞} :
    ContDiff ℝ n (signedHeight sign) := by
  unfold signedHeight
  exact contDiff_const.mul Complex.imCLM.contDiff

theorem seamCutoffValue_contDiffOn {n : ℕ∞} {sign : Bool} {g w : ℝ → ℝ} {S : ℝ}
    (hg : ContDiffOn ℝ n g (Set.Ioi S))
    (hw : ContDiffOn ℝ n w (Set.Ioi S))
    (hw_pos : ∀ u, S < u → 0 < w u) :
    ContDiffOn ℝ n (seamCutoffValue sign g w) {z : ℂ | S < z.re} := by
  have hre : ContDiffOn ℝ n (fun z : ℂ => z.re) {z : ℂ | S < z.re} :=
    Complex.reCLM.contDiff.contDiffOn
  have hmaps : Set.MapsTo (fun z : ℂ => z.re) {z : ℂ | S < z.re} (Set.Ioi S) :=
    fun _ hz => hz
  have hg_comp : ContDiffOn ℝ n (fun z : ℂ => g z.re) {z : ℂ | S < z.re} :=
    hg.comp hre hmaps
  have hw_comp : ContDiffOn ℝ n (fun z : ℂ => w z.re) {z : ℂ | S < z.re} :=
    hw.comp hre hmaps
  have hheight : ContDiffOn ℝ n (signedHeight sign) {z : ℂ | S < z.re} :=
    (contDiff_signedHeight sign).contDiffOn
  have hnum : ContDiffOn ℝ n (fun z : ℂ => signedHeight sign z - g z.re)
      {z : ℂ | S < z.re} :=
    hheight.sub hg_comp
  have hquot : ContDiffOn ℝ n
      (fun z : ℂ => (signedHeight sign z - g z.re) / w z.re)
      {z : ℂ | S < z.re} :=
    hnum.div hw_comp (fun z hz => ne_of_gt (hw_pos z.re hz))
  have harg : ContDiffOn ℝ n
      (fun z : ℂ => (1 / 2 : ℝ) + (signedHeight sign z - g z.re) / w z.re)
      {z : ℂ | S < z.re} :=
    contDiffOn_const.add hquot
  have hreal : ContDiffOn ℝ n
      (fun z : ℂ => Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re))
      {z : ℂ | S < z.re} :=
    Real.smoothTransition.contDiff.comp_contDiffOn harg
  exact Complex.ofRealCLM.contDiff.comp_contDiffOn hreal

theorem seamCutoffValue_mem_real_Icc (sign : Bool) (g w : ℝ → ℝ) (z : ℂ) :
    seamCutoffValue sign g w z ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition (1 / 2 + (signedHeight sign z - g z.re) / w z.re),
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩

theorem seamCutoffValue_eq_zero_of_le {sign : Bool} {g w : ℝ → ℝ} {z : ℂ}
    (hw : 0 < w z.re)
    (h : signedHeight sign z ≤ g z.re - w z.re / 2) :
    seamCutoffValue sign g w z = 0 := by
  unfold seamCutoffValue
  have hle : 1 / 2 + (signedHeight sign z - g z.re) / w z.re ≤ 0 := by
    have hdiv : (signedHeight sign z - g z.re) / w z.re ≤ -(1 / 2) := by
      rw [div_le_iff₀ hw]
      linarith
    linarith
  rw [Real.smoothTransition.zero_of_nonpos hle, Complex.ofReal_zero]

theorem seamCutoffValue_eq_one_of_le {sign : Bool} {g w : ℝ → ℝ} {z : ℂ}
    (hw : 0 < w z.re)
    (h : g z.re + w z.re / 2 ≤ signedHeight sign z) :
    seamCutoffValue sign g w z = 1 := by
  unfold seamCutoffValue
  have hge : 1 ≤ 1 / 2 + (signedHeight sign z - g z.re) / w z.re := by
    have hdiv : 1 / 2 ≤ (signedHeight sign z - g z.re) / w z.re := by
      rw [le_div_iff₀ hw]
      linarith
    linarith
  rw [Real.smoothTransition.one_of_one_le hge, Complex.ofReal_one]

/-- $C^\infty$ seam cutoff (`ContDiffOn ℝ (⊤ : ℕ∞) value domain`, i.e. smooth of
order `∞` rather than real-analytic `ω = (⊤ : WithTop ℕ∞)`).
Source: 03-separation.tex:270–294. -/
structure SmoothSeamCutoff (domain : Set ℂ) where
  value : ℂ → ℂ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) value domain
  real_range : ∀ z ∈ domain, value z ∈ Complex.ofReal '' Set.Icc (0 : ℝ) 1

/-- Construct a $C^\infty$ seam cutoff on `B.collar` from any $C^\infty$ center
`g` and positive $C^\infty$ width `w` on `Set.Ioi B.start`.
Source: 03-separation.tex:270–294. -/
def BandRoom.smoothSeamCutoffOf {sign : Bool} (B : BandRoom sign)
    (g w : ℝ → ℝ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi B.start))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi B.start))
    (hw_pos : ∀ u, B.start < u → 0 < w u) :
    SmoothSeamCutoff B.collar where
  value := seamCutoffValue sign g w
  smooth := (seamCutoffValue_contDiffOn hg hw hw_pos).mono (fun _ hz => hz.1.1)
  real_range := fun z _ => seamCutoffValue_mem_real_Icc sign g w z

theorem BandRoom.smoothSeamCutoffOf_join_left {sign : Bool} (B : BandRoom sign)
    (g w : ℝ → ℝ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi B.start))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi B.start))
    (hw_pos : ∀ u, B.start < u → 0 < w u)
    (hleft : ∀ u, B.start < u → B.good u - B.collarWidth u / 2 ≤ g u - w u / 2)
    {z : ℂ} (hz : z ∈ B.collar)
    (h : signedHeight sign z ≤ B.good z.re - B.collarWidth z.re / 2) :
    (B.smoothSeamCutoffOf g w hg hw hw_pos).value z = 0 :=
  seamCutoffValue_eq_zero_of_le (hw_pos z.re hz.1.1) (h.trans (hleft z.re hz.1.1))

theorem BandRoom.smoothSeamCutoffOf_join_right {sign : Bool} (B : BandRoom sign)
    (g w : ℝ → ℝ)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Set.Ioi B.start))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (Set.Ioi B.start))
    (hw_pos : ∀ u, B.start < u → 0 < w u)
    (hright : ∀ u, B.start < u → g u + w u / 2 ≤ B.good u + B.collarWidth u / 2)
    {z : ℂ} (hz : z ∈ B.collar)
    (h : B.good z.re + B.collarWidth z.re / 2 ≤ signedHeight sign z) :
    (B.smoothSeamCutoffOf g w hg hw hw_pos).value z = 1 :=
  seamCutoffValue_eq_one_of_le (hw_pos z.re hz.1.1) ((hright z.re hz.1.1).trans h)

/-- When a band room's `good` and `collarWidth` functions are $C^\infty$ on
`Set.Ioi B.start`, `B.smoothSeamCutoffOfRoom` directly gives a
`SmoothSeamCutoff B.collar` satisfying `join_left` and `join_right`. -/
def BandRoom.smoothSeamCutoffOfRoom {sign : Bool} (B : BandRoom sign)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) B.good (Set.Ioi B.start))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) B.collarWidth (Set.Ioi B.start)) :
    SmoothSeamCutoff B.collar :=
  B.smoothSeamCutoffOf B.good B.collarWidth hg hw B.collar_positive

theorem BandRoom.smoothSeamCutoffOfRoom_join_left {sign : Bool} (B : BandRoom sign)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) B.good (Set.Ioi B.start))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) B.collarWidth (Set.Ioi B.start))
    {z : ℂ} (hz : z ∈ B.collar)
    (h : signedHeight sign z ≤ B.good z.re - B.collarWidth z.re / 2) :
    (B.smoothSeamCutoffOfRoom hg hw).value z = 0 :=
  B.smoothSeamCutoffOf_join_left B.good B.collarWidth hg hw B.collar_positive
    (fun _ _ => le_rfl) hz h

theorem BandRoom.smoothSeamCutoffOfRoom_join_right {sign : Bool} (B : BandRoom sign)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) B.good (Set.Ioi B.start))
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) B.collarWidth (Set.Ioi B.start))
    {z : ℂ} (hz : z ∈ B.collar)
    (h : B.good z.re + B.collarWidth z.re / 2 ≤ signedHeight sign z) :
    (B.smoothSeamCutoffOfRoom hg hw).value z = 1 :=
  B.smoothSeamCutoffOf_join_right B.good B.collarWidth hg hw B.collar_positive
    (fun _ _ => le_rfl) hz h

/-- Every requested raw band label `(sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels`
covers the admitted part of its band (at or below the side, in the working window) in
the evaluation domain `E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩`
by `E.requested_band`. Source: 03-separation.tex:91–147,270–294,1065–1116. -/
theorem PacketEvaluation.coupledPieceCoverage_of_rawLabels
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (E : PacketEvaluation C T)
    {p : Fin m} {ell : Space m}
    (hraw : ∀ sign (j : Fin m), j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R.labels)
    (sign : Bool) (j : Fin m) (hj : j ≤ p) :
    T.admittedRegion E.coverageThreshold sign j .band ⊆
      E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
  E.requested_band sign j (prefixCoefficients ell j) (hraw sign j hj)

end Hilbert16.Blueprint
