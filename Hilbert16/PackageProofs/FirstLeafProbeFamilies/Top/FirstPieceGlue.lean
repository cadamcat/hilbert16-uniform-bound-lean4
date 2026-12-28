import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CentralAnalytic
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.FirstGlue
import Hilbert16.PackageProofs.SourceEnvelope.Top.SourceGeometry
import Hilbert16.Separation.RateDefects
/-!
# The actual first-child function and rates on the coupled domain

The same explicit interpolation glues the actual formula jets and the
actual band scales. Closed-piece local identities retain their original
values, and the central function remains holomorphic.
Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The actual first-step pieces and scales supply a smooth coupled
function and rates, with exact interpolation and closed-piece identities. -/
theorem probe_first_piece_gluing (E : PacketEvaluation C T) (sign : Bool)
    (p : Fin m) (hp : p.val = 1) (hroot : C.firstBand ≤ p) (ell : Space m)
    (H : RateThreshold m)
    (piece : ∀ j : Fin m, j ≤ p → FormulaEvaluation E (coupledFormula sign j p ell)
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (hdomain : ∀ j : Fin m, j ≤ p → ∀ z ∈ T.admittedRegion H sign j .band,
      z ∈ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)
    (regular : ∀ j (hj : j ≤ p), ContDiffOn ℝ 1 ((piece j hj).jet [])
      ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩))
    (w : ℝ → ℝ) (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hwidth : ∀ u, (T.geometry.room sign C.firstBand).start < u →
      0 < w u ∧ w u ≤ (T.geometry.room sign C.firstBand).collarWidth u) :
    ∃ (value : ℂ → ℂ) (rate : Fin m → ℂ → ℂ),
      value = probeFirstGlue (T.geometry.room sign C.firstBand) w
        ((piece C.firstBand hroot).jet []) ((piece p le_rfl).jet []) ∧
      (∀ l, rate l = probeFirstGlue (T.geometry.room sign C.firstBand) w
        ((T.geometry.determination sign C.firstBand).scale l)
        ((T.geometry.determination sign p).scale l)) ∧
      (∀ z ∈ coupledDomain T.geometry sign p, T.InWindow H z.re → ContDiffAt ℝ 1 value z) ∧
      (∀ z ∈ coupledInterior T.geometry sign C.firstBand p ∩ coupledDomain T.geometry sign p,
        T.InWindow H z.re → AnalyticAt ℂ value z) ∧
      (∀ j (hj : j ≤ p) z, z ∈ coupledClosedInterior T.geometry sign j p →
        value =ᶠ[𝓝 z] (piece j hj).jet []) ∧
      (∀ l, ContDiffOn ℝ 1 (rate l) (coupledDomain T.geometry sign p)) ∧
      ∀ l j, j ≤ p → ∀ z, z ∈ coupledClosedInterior T.geometry sign j p →
        rate l =ᶠ[𝓝 z] (T.geometry.determination sign j).scale l := by
  classical
  let v : Fin m → ℂ → ℂ := fun j => if hj : j ≤ p then (piece j hj).jet [] else 0
  let value := probeFirstGlue (T.geometry.room sign C.firstBand) w
    ((piece C.firstBand hroot).jet []) ((piece p le_rfl).jet [])
  let rate := fun l => probeFirstGlue (T.geometry.room sign C.firstBand) w
    ((T.geometry.determination sign C.firstBand).scale l)
    ((T.geometry.determination sign p).scale l)
  have hlocal : ∀ j (hj : j ≤ p) z, z ∈ coupledClosedInterior T.geometry sign j p →
      value =ᶠ[𝓝 z] (piece j hj).jet [] := by
    intro j hj z hz
    simpa only [value, v, dite_eq_left hroot, dite_eq_left le_rfl, dite_eq_left hj] using
      probe_first_glue_closed T.geometry sign C.firstBand p C.firstBand_zero hp
        w hw.continuous hwidth v j hj z hz
  refine ⟨value, rate, rfl, (fun _ => rfl), ?_, ?_, hlocal, ?_, ?_⟩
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
    exact probeFirstGlue_contDiffAt T.geometry sign C.firstBand p C.firstBand_zero hp
      w hw hwidth _ _ z hz
      (fun hr ht => ((hcentral hr ht).restrictScalars (𝕜 := ℝ)).contDiffAt) houterSmooth
  · intro z hz hu
    have hclosed : z ∈ coupledClosedInterior T.geometry sign C.firstBand p :=
      ⟨hz.1.1, (fun h => (hz.1.2.1 h).le), fun h => (hz.1.2.2 h).le⟩
    have hrp : C.firstBand < p := by rw [Fin.lt_def, C.firstBand_zero, hp]; decide
    have hside : signedHeight sign z ≤ (T.geometry.room sign C.firstBand).side z.re := by
      have hs := hz.1.1.1
      linarith [hz.1.2.2 hrp, (T.geometry.room sign C.firstBand).ordered z.re hs |>.2.1,
        (T.geometry.room sign C.firstBand).side_positive z.re hs,
        (T.geometry.room sign C.firstBand).collar_positive z.re hs]
    exact (probe_coupled_central_analytic E sign p ell (piece C.firstBand hroot)
      z ⟨hz.1.1, hdomain _ hroot z ⟨⟨hz.1.1, hside⟩, hu⟩⟩).congr
        (hlocal C.firstBand hroot z hclosed).symm
  · intro l
    exact probeFirstGlue_contDiffOn T.geometry sign C.firstBand p C.firstBand_zero hp
      w hw hwidth _ _ (probe_band_scale_contDiffOn T.geometry sign C.firstBand l)
      (probe_band_scale_contDiffOn T.geometry sign p l)
  · intro l j hj z hz
    exact probe_first_glue_closed T.geometry sign C.firstBand p C.firstBand_zero hp
      w hw.continuous hwidth (fun j => (T.geometry.determination sign j).scale l) j hj z hz

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
