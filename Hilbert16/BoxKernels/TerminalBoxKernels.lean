import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.Single
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame2
import Hilbert16.Blueprint.Terminal.Smallness.FitsFrame4
import Hilbert16.Blueprint.Terminal.Smallness.TerminalAnalyticFrame
import Hilbert16.BoxKernels.DampedMixed.Kernel
import Hilbert16.BoxKernels.FramedSimpleRootRegionClockAtClock
import Hilbert16.BoxKernels.NozeroSplit
import Hilbert16.BoxKernels.SimpleNonzero.Catalog
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.FormExists
import Hilbert16.BoxKernels.SimpleZero.MixExplicit
import Hilbert16.BoxKernels.SimpleZero.Skeleton
import Hilbert16.Preparation.Statements
/-!
# Terminal catalogs for framed boxes

A framed box is either a nozero box or a simple-root box. The simple-root
branch keeps the region-time clock linearizer. Each branch then supplies a
finite terminal catalog, with the time exponent split at zero.
Source: 10-terminal.tex:126–359.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint

/-- Every region point of a simple-root box carries the region-time clock
linearizer. Source: 10-terminal.tex:211–218. -/
theorem terminal_box_simple_clock_ready
    {d a : ℕ} {A : PolynomialFieldFamily d a}
    {P : ScalarIdentityPiece A} {ε : ℝ}
    (F : TerminalAnalyticFrame)
    (N : TerminalBoxForm P ε)
    (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ, (∀ x ∈ P.region,
        let p := fun j : Fin a => x (Fin.castAdd 2 j)
        let X := N.profiles.value p (P.coordinate x).1 1
        N.factor.value p X (root p X) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
        |(P.coordinate x).2 - root p X| < ε ∧
        N.factor.value p 0 (root p 0) = 0 ∧
        F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
        ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin)
    (hε : 0 < ε)
    {x : Space (a + 2)} (hx : x ∈ P.region) :
    type_of% (exists_framed_simple_root_region_clock_at_clock F N hsimple hε hx) :=
  exists_framed_simple_root_region_clock_at_clock F N hsimple hε hx

/-- A nozero box below the frame tolerance has a finite terminal catalog.
Source: 10-terminal.tex:143–194. -/
theorem terminal_box_nozero_catalog (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : TerminalBoxForm P ε,
        N.profiles.FitsFrame F →
        N.factor.FitsFrame F →
        N.clockPower ∈ F.clockPowers →
        (∃ center : Space a → ℝ, ∀ x ∈ P.region,
          |(P.coordinate x).2 - center (fun i => x (Fin.castAdd 2 i))| < ε ∧
          F.regularMargin ≤ |N.factor.value (fun j => x (Fin.castAdd 2 j))
            (N.profiles.value (fun j => x (Fin.castAdd 2 j)) (P.coordinate x).1 1)
            (P.coordinate x).2|) →
        P.HasLiteralChartAtlas →
        Nonempty (TerminalPieceCatalog P) :=
  terminal_box_nozero_catalog_of_cases F

/-- A simple-root box with zero time exponent has a finite terminal catalog.
Source: 10-terminal.tex:220–264. -/
theorem terminal_box_simple_zero_exponent_catalog (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ) (hε : 0 < ε), ε ≤ η →
      ∀ N : TerminalBoxForm P ε,
        N.profiles.FitsFrame F →
        N.factor.FitsFrame F →
        N.clockPower ∈ F.clockPowers →
        ∀ (hsimple : ∃ root : Space a → Space N.profiles.count → ℝ, (∀ x ∈ P.region,
            let p := fun j : Fin a => x (Fin.castAdd 2 j)
            let X := N.profiles.value p (P.coordinate x).1 1
            N.factor.value p X (root p X) = 0 ∧
            F.regularMargin ≤ |deriv (N.factor.value p X) (root p X)| ∧
            |(P.coordinate x).2 - root p X| < ε ∧
            N.factor.value p 0 (root p 0) = 0 ∧
            F.regularMargin ≤ |deriv (N.factor.value p 0) (root p 0)|) ∧
            ScalarRootProfileRoom P N.profiles N.factor root F.regularMargin),
          N.clockPower = 0 →
          (∀ (x : Space (a + 2)) (hx : x ∈ P.region),
            type_of% (terminal_box_simple_clock_ready F N hsimple hε hx)) →
          P.HasLiteralChartAtlas →
          Nonempty (TerminalPieceCatalog P) := by
  obtain ⟨R, M, hR, hM, hform₀⟩ := exists_simple_zero_form F
  obtain ⟨κl, hκl, hlib⟩ := damped_low_library
  obtain ⟨δ, hδ, hlow⟩ := exists_zero_room_lower F κl hκl hR hM
  obtain ⟨η, hη, hform⟩ := hform₀ (δ / 2) (by positivity)
  refine ⟨η, hη, ?_⟩
  intro d a A P ε hε hle N hprof hfactor hclock hsimple hlam _ hchart
  obtain ⟨n, Fm, hFm, hcov⟩ := hform d a A P ε hε hle N hprof hfactor hclock hsimple hlam
  obtain ⟨L0⟩ := hchart
  have hlowN : δ ≤ dampedLow κl (zeroRoomData N.factor.ordinaryCount N.profiles.count
      N.profiles.clockPower (2 * M) R) :=
    hlow _ _ _ (by have := hfactor.1; omega) hprof.1
      (fun j => Finset.mem_image.mpr ⟨_, hprof.2 j, rfl⟩)
  refine simple_zero_catalog_of_forms κl hκl hlib Fm hcov (δ := δ) (fun i => ?_) (fun i => ?_) L0
  · rw [(hFm i).1, (hFm i).2.1]; exact hlowN
  · linarith [(hFm i).2.2]

end Hilbert16.BoxKernels

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Blueprint Hilbert16.BoxKernels

/-- Small nozero boxes and simple-root boxes have finite terminal catalogs.
Source: 10-terminal.tex:126–359. -/
theorem terminal_box_kernels_proof (F : TerminalAnalyticFrame) :
    ∃ η : ℝ, 0 < η ∧ ∀ (d a : ℕ) (A : PolynomialFieldFamily d a)
      (P : ScalarIdentityPiece A) (ε : ℝ), 0 < ε → ε ≤ η →
      ∀ N : TerminalBoxForm P ε, N.FitsFrame F →
        Preparation.GloballySubanalyticOn P.region
          (fun x => N.amplitude (fun i => x (Fin.castAdd 2 i))) →
        P.HasLiteralChartAtlas → Nonempty (TerminalPieceSplit P ε) := by
  obtain ⟨η₀, hη₀, hnozero⟩ := terminal_box_nozero_catalog F
  obtain ⟨ηz, hηz, hzero⟩ := terminal_box_simple_zero_exponent_catalog F
  obtain ⟨ηn, hηn, hnonzero⟩ := terminal_box_simple_nonzero_exponent_split F
  refine ⟨min η₀ (min ηz ηn), lt_min hη₀ (lt_min hηz hηn), ?_⟩
  intro d a A P ε hε hle N hfit hamp hchart
  have hle₀ : ε ≤ η₀ := hle.trans (min_le_left _ _)
  have hlezn : ε ≤ min ηz ηn := hle.trans (min_le_right _ _)
  have hlez : ε ≤ ηz := hlezn.trans (min_le_left _ _)
  have hlen : ε ≤ ηn := hlezn.trans (min_le_right _ _)
  have hsingle : TerminalPieceCatalog P → TerminalPieceSplit P ε :=
    TerminalPieceSplit.single (Or.inr (Or.inl ⟨N⟩))
  rcases hfit with ⟨hprof, hfactor, hclock, halt⟩
  rcases halt with hcenter | hsimple
  · exact (hnozero d a A P ε hε hle₀ N hprof hfactor hclock hcenter hchart).map hsingle
  · rcases eq_or_ne N.clockPower 0 with hpow | hpow
    · exact (hzero d a A P ε hε hlez N hprof hfactor hclock hsimple hpow
        (fun x hx => terminal_box_simple_clock_ready F N hsimple hε hx) hchart).map hsingle
    · exact hnonzero d a A P ε hε hlen N hprof hfactor hclock hsimple hpow hamp hchart

end Hilbert16.Blueprint.Packages

#print axioms Hilbert16.BoxKernels.terminal_box_simple_clock_ready
#print axioms Hilbert16.Blueprint.Packages.terminal_box_kernels_proof
