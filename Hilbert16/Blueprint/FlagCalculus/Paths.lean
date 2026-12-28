import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.PathConstruction.Construction
import Hilbert16.PackageProofs.PathEstimates.Construction
import Hilbert16.PackageProofs.PathEstimatesOnPath.Construction
import Hilbert16.PackageProofs.RetainedContours.Construction
import Hilbert16.PackageProofs.RetainedContours.Construction.Buffered
import Hilbert16.PackageProofs.UniformContours.SourceInputs
noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- Explicit capped and uncapped free paths pass through a subsequence of
anchors and remain independent of all later ordinary tests.
Source: 02-flags.tex:288–350. -/
theorem flag_path_construction {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : Saturated A) (hm : 0 < m) (B : ℝ) (hB : 0 ≤ B) :
    Nonempty (ExplicitFlagPaths A B) :=
  Hilbert16.PackageProofs.PathConstruction.flag_path_construction_proof A hA hm B hB

/-- Sufficient finite Taylor control gives uniform real/angular estimates,
free-input jet bounds and the exceptional entering-collar speed bound.
Source: 02-flags.tex:366–407,409–553,793–835. -/
theorem flag_path_estimates {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (hA : Saturated A) {B : ℝ} (hB : 0 ≤ B)
    (X : ExplicitFlagPaths A B) (N : ℕ) :
    ∃ J : ℕ, N + 2 ≤ J ∧ ∀ V : ControlledPathVariations X J,
      Nonempty (UniformPathEstimates V N) :=
  Hilbert16.PackageProofs.PathEstimates.flag_path_estimates_proof hA hB X N

/-- Nested good contours and buffered sides are constructed from the actual
angular estimates, with the original lifted band determinations retained.
Source: 02-flags.tex:581–727. -/
theorem flag_buffered_contours {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimates P D N width start)
    (hwidth : 4 ≤ width) (A K : ℝ) (hA : 0 < A) (hK : 2 ≤ K ∧ K ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hcompat : ∃ S1 : ℝ, H.BandCompatible S1) :
    Nonempty (ContourConstruction H A K epsilonCeiling) :=
  Hilbert16.PackageProofs.RetainedContours.buffered_contours_of_compatible
    H hwidth A K hA hK epsilonCeiling hepsilon hcompat

/-- Contour selection is uniform for a controlled finite request and allows
arbitrarily small fixed good-contour margins before later normalizations.
Source: 02-flags.tex:581–727; 03-separation.tex:91–109,191–204. -/
theorem flag_uniform_contours {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} {B : ℝ} {X : ExplicitFlagPaths A B} {J N : ℕ}
    {V : ControlledPathVariations X J} (U : UniformPathEstimates V N) (hB : 0 < B)
    (weight power : ℝ) (hweight : 0 < weight) (hpower : 2 ≤ power ∧ power ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (hA : Saturated A) (hJ : 2 ≤ J) :
    Nonempty (UniformContourConstruction U weight power epsilonCeiling) :=
  Hilbert16.PackageProofs.UniformContours.flag_uniform_contours_of_source_inputs
    U hB weight power hweight hpower epsilonCeiling hepsilon hA hJ

/-- On every selected explicit path whose angular ranges are controlled, each
further fixed order is available sufficiently far towards infinity on that same
path, for controlled variations of sufficient order. The start may depend on the
member; no uniformity over the members is claimed.
Source: 04-calculus.tex:36–39; 03-separation.tex:106–109; 02-flags.tex:286, 366–407. -/
theorem flag_path_estimates_on_path {m k : ℕ} {F : FlagSignature m k}
    {A : FlagSequence F} (hA : Saturated A) {B : ℝ} (hB : 0 ≤ B)
    (X : ExplicitFlagPaths A B) (N : ℕ) :
    ∃ J : ℕ, N + 2 ≤ J ∧ ∀ (V : ControlledPathVariations X J) (q : ℕ), V.first ≤ q →
      ∃ S : ℝ, (V.path q).anchor - B ≤ S ∧
        Nonempty (PathEstimates (V.path q) (V.determination q) N V.width S) := by
  exact Hilbert16.PackageProofs.PathEstimatesOnPath.flag_path_estimates_on_path_proof hA hB X N

/-- A later contour construction on the same path keeps the good contours and
margins already chosen at a finite set of retained joins. The later request may
start farther out, raise the side weight and use other ceilings elsewhere;
the extra angular room chosen before the proxies contains the later sides.
As for every contour construction, the determinations of consecutive bands are
compared on the angular scale of the earlier band (`hcompat`: the first-jet
background sensitivity is below the phase gain of the next node).
Source: 03-separation.tex:46–58,106–109; 02-flags.tex:581–727;
`hcompat`: 02-flags.tex:735–747,775–781 (Lemma flags-background), 03-separation.tex:115–125. -/
theorem flag_retained_contours {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} {D : Bool → Fin m → BandDetermination P}
    {N : ℕ} {width start : ℝ} (H : PathEstimates P D N width start)
    (hwidth : 4 ≤ width) (G : AngularGeometry P)
    (hdet : ∀ sign j, G.determination sign j = D sign j)
    (hstart : G.commonStart ≤ start)
    (A K : ℝ) (hA : 0 < A) (hK : 2 ≤ K ∧ K ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j)
    (joins : Finset (Fin m)) (hjoins : ∀ j ∈ joins, epsilonCeiling j = G.epsilon j)
    (hsmall : ∀ j ∈ joins, G.epsilon j ≤ 1 / 2)
    (hcompat : ∃ S1 : ℝ, H.BandCompatible S1) :
    ∃ W : ContourConstruction H A K epsilonCeiling,
      ∀ j ∈ joins, W.geometry.epsilon j = G.epsilon j ∧
        ∀ sign u, (W.geometry.room sign j).start < u →
          (W.geometry.room sign j).good u = (G.room sign j).good u :=
  Hilbert16.PackageProofs.RetainedContours.flag_retained_contours_proof H hwidth G hdet hstart A K hA hK
    epsilonCeiling hepsilon joins hjoins hsmall hcompat

end Packages

/-- The explicit-path, estimate and contour packages compose with the
quantifier order required for later independent ordinary tests. The final
construction contains the shared `AngularGeometry` records directly. -/
theorem flag_angular_geometry {m k : ℕ} {F : FlagSignature m k}
    (A : FlagSequence F) (hA : Saturated A) (hm : 0 < m) (B : ℝ) (hB : 0 < B)
    (N : ℕ) (weight power : ℝ) (hweight : 0 < weight) (hpower : 2 ≤ power ∧ power ≤ 4)
    (epsilonCeiling : Fin m → ℝ) (hepsilon : ∀ j, 0 < epsilonCeiling j) :
    ∃ X : ExplicitFlagPaths A B, ∃ J : ℕ, N + 2 ≤ J ∧
      ∀ V : ControlledPathVariations X J, ∃ U : UniformPathEstimates V N,
        Nonempty (UniformContourConstruction U weight power epsilonCeiling) := by
  let X := (Packages.flag_path_construction A hA hm B hB.le).some
  obtain ⟨J, hJ, hestimates⟩ := Packages.flag_path_estimates hA hB.le X N
  refine ⟨X, J, hJ, ?_⟩
  intro V
  let U := (hestimates V).some
  exact ⟨U, Packages.flag_uniform_contours U hB weight power hweight hpower epsilonCeiling hepsilon hA (by omega)⟩

#print axioms Packages.flag_path_construction
#print axioms Packages.flag_path_estimates
#print axioms Packages.flag_buffered_contours
#print axioms Packages.flag_uniform_contours
#print axioms Packages.flag_path_estimates_on_path
#print axioms Packages.flag_retained_contours
#print axioms flag_angular_geometry

end Hilbert16.Blueprint
