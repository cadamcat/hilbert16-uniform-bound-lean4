import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CentralAnalytic
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlue
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlueDefect
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlueGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstSeamPins
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstSourceGeometry
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.WeightedSource
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.Separation.RateDefects
/-!
# Finite actual sources for the first glued child

The original outer sources are multiplied by the actual bounded cutoff.
Appending the actual new join source gives the exact defect everywhere
on the original coupled domain, with one common source bound.
Source: 03-separation.tex:174–205,270–294,1065–1116,1335–1365.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Hilbert16.Blueprint
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}
  {E : PacketEvaluation C T} {sign : Bool} {p : Fin m} {H : RateThreshold m} {N : ℕ}

/-- The finite list of weighted original sources followed by the new join. -/
def probeFirstSources (S : Fin N → PacketSource E sign p H) (χ : ℂ → ℂ)
    (hχ : ∀ z, ‖χ z‖ ≤ 1) (J : PacketSource E sign p H) :
    Fin (N + 1) → PacketSource E sign p H :=
  Fin.lastCases J (fun q => probeWeightedSource (S q) χ hχ)

theorem probeFirstSources_sum (S : Fin N → PacketSource E sign p H) (χ : ℂ → ℂ)
    (hχ : ∀ z, ‖χ z‖ ≤ 1) (J : PacketSource E sign p H) (z : ℂ) :
    (∑ q, (probeFirstSources S χ hχ J q).value z) =
      χ z * (∑ q, (S q).value z) + J.value z := by
  rw [Fin.sum_univ_castSucc]
  simp only [probeFirstSources, Fin.lastCases_castSucc, Fin.lastCases_last,
    probeWeightedSource, Finset.mul_sum]

/-- All bounds are retained under cutoff multiplication and finite append. -/
theorem probeFirstSources_bounds (S : Fin N → PacketSource E sign p H) (χ : ℂ → ℂ)
    (hχ : ∀ z, ‖χ z‖ ≤ 1) (J : PacketSource E sign p H) (c K : ℝ)
    (hS : ∀ q, c ≤ (S q).precision ∧ (S q).prefactor ≤ K ∧ c ≤ (S q).costLower)
    (q : Fin (N + 1)) :
    min c (min J.precision J.costLower) ≤ (probeFirstSources S χ hχ J q).precision ∧
      (probeFirstSources S χ hχ J q).prefactor ≤ max K J.prefactor ∧
      min c (min J.precision J.costLower) ≤ (probeFirstSources S χ hχ J q).costLower := by
  refine Fin.lastCases ?_ (fun i => ?_) q
  · simpa only [probeFirstSources, Fin.lastCases_last] using
      (show min c (min J.precision J.costLower) ≤ J.precision ∧
        J.prefactor ≤ max K J.prefactor ∧
        min c (min J.precision J.costLower) ≤ J.costLower from
        ⟨(min_le_right _ _).trans (min_le_left _ _), le_max_right _ _,
          (min_le_right _ _).trans (min_le_right _ _)⟩)
  · simpa only [probeFirstSources, Fin.lastCases_castSucc, probeWeightedSource] using
      (show min c (min J.precision J.costLower) ≤ (S i).precision ∧
        (S i).prefactor ≤ max K J.prefactor ∧
        min c (min J.precision J.costLower) ≤ (S i).costLower from
        ⟨(min_le_left _ _).trans (hS i).1,
          (hS i).2.1.trans (le_max_left _ _), (min_le_left _ _).trans (hS i).2.2⟩)

/-- These concrete finite sources lie in the original outer band and
sum to the glued defect on the whole original coupled domain. -/
theorem probe_first_source_collection (E : PacketEvaluation C T) (sign : Bool)
    (p : Fin m) (hp : p.val = 1) (hroot : C.firstBand ≤ p) (ell : Space m)
    (piece : ∀ j : Fin m, j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (regular : ∀ j (hj : j ≤ p), ContDiffOn ℝ 1 ((piece j hj).jet [])
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (w : ℝ → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwidth : ∀ u, (T.geometry.room sign C.firstBand).start < u →
      0 < w u ∧ w u ≤ (T.geometry.room sign C.firstBand).collarWidth u)
    (S : Fin N → PacketSource E sign p H)
    (hsupport : ∀ q, Function.support (S q).value ⊆ (T.geometry.room sign p).domain)
    (hexact : ∀ z ∈ T.admittedRegion H sign p .band,
      fderiv ℝ ((piece p le_rfl).jet []) z Complex.I -
        Complex.I * fderiv ℝ ((piece p le_rfl).jet []) z 1 = ∑ q, (S q).value z)
    (J : PacketSource E sign p H)
    (hJ : ∀ z ∈ (T.geometry.room sign C.firstBand).collar, J.value z =
      ((piece p le_rfl).jet [] z - (piece C.firstBand hroot).jet [] z) *
        (fderiv ℝ (probeFirstCutoff (T.geometry.room sign C.firstBand) w) z Complex.I -
          Complex.I * fderiv ℝ (probeFirstCutoff (T.geometry.room sign C.firstBand) w) z 1))
    (hJoff : ∀ z, z ∉ (T.geometry.room sign C.firstBand).collar → J.value z = 0) :
    let source := probeFirstSources S (probeFirstCutoff (T.geometry.room sign C.firstBand) w)
      (probeFirstCutoff_norm_le _ _) J
    (∀ q, Function.support (source q).value ⊆ (T.geometry.room sign p).domain) ∧
      ∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re →
      fderiv ℝ (probeFirstGlue (T.geometry.room sign C.firstBand) w
        ((piece C.firstBand hroot).jet []) ((piece p le_rfl).jet [])) z Complex.I -
        Complex.I * fderiv ℝ (probeFirstGlue (T.geometry.room sign C.firstBand) w
          ((piece C.firstBand hroot).jet []) ((piece p le_rfl).jet [])) z 1 =
        ∑ q, (source q).value z := by
  dsimp only
  constructor
  · intro q
    refine Fin.lastCases ?_ (fun i => ?_) q
    · intro z hz
      apply probe_first_collar_outer T.geometry sign C.firstBand p C.firstBand_zero hp
      by_contra h
      have hv := hJoff z h
      have hn : J.value z ≠ 0 := by
        simpa only [probeFirstSources, Fin.lastCases_last, Function.mem_support] using hz
      exact hn hv
    · simp only [probeFirstSources, Fin.lastCases_castSucc]
      exact (probeWeightedSource_support (S i) _ _).trans (hsupport i)
  · intro z hz hu
    have hdom (j : Fin m) (hj : j ≤ p) (hz : z ∈ (T.geometry.room sign j).domain)
        (hside : signedHeight sign z ≤ (T.geometry.room sign j).side z.re) :
        z ∈ (T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
      ⟨hz, hdomain j hj z ⟨⟨hz, hside⟩, hu⟩⟩
    have hcentral (hroom : z ∈ (T.geometry.room sign C.firstBand).domain)
        (htop : signedHeight sign z < (T.geometry.room sign C.firstBand).good z.re +
          (T.geometry.room sign C.firstBand).collarWidth z.re) :
        AnalyticAt ℂ ((piece C.firstBand hroot).jet []) z :=
      probe_coupled_central_analytic E sign p ell (piece C.firstBand hroot) z
        (hdom _ hroot hroom (by
          linarith [(T.geometry.room sign C.firstBand).ordered z.re hroom.1 |>.2.1,
            (T.geometry.room sign C.firstBand).side_positive z.re hroom.1]))
    have hside := (Hilbert16.PackageProofs.SourceEnvelope.coupledDomain_below_outer_side _ hz).le
    have houterSmooth (hroom : z ∈ (T.geometry.room sign p).domain) :
        ContDiffAt ℝ 1 ((piece p le_rfl).jet []) z :=
      (regular p le_rfl).contDiffAt
        (((Hilbert16.Separation.bandRoom_domain_isOpen _).inter
          (E.domain_open sign _)).mem_nhds (hdom _ le_rfl hroom hside))
    rw [probe_first_glue_defect T.geometry sign C.firstBand p C.firstBand_zero hp
      w hw hwidth _ _ J.value hJ hJoff z hz hcentral houterSmooth, probeFirstSources_sum]
    by_cases houter : z ∈ (T.geometry.room sign p).domain
    · rw [hexact z ⟨⟨houter, hside⟩, hu⟩]
    · have hrooms := probe_first_coupled_rooms T.geometry sign C.firstBand p
        C.firstBand_zero hp z hz
      have hstart : (T.geometry.room sign C.firstBand).start < z.re := by
        simpa only [T.geometry.common_start] using hrooms.1
      have hheight : signedHeight sign z ≤ (T.geometry.room sign C.firstBand).good z.re := by
        have hn := mt hrooms.2.2 houter
        have hpos := (T.geometry.room sign C.firstBand).collar_positive z.re hstart
        linarith
      rw [probeFirstCutoff_zero _ w (fun u hu => (hwidth u hu).1) hstart hheight]
      simp

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
