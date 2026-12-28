import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Buffered
import Hilbert16.PackageProofs.RetainedContours.Construction.ContourRestrict
import Hilbert16.PackageProofs.RetainedContours.Construction.GoodUnique
noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- A later contour construction on the same path keeps the good contours and
margins already chosen at a finite set of retained joins. The later request may
start farther out, raise the side weight and use other ceilings elsewhere;
the extra angular room chosen before the proxies contains the later sides.
As for every contour construction, the determinations of consecutive bands are
compared on the angular scale of the earlier band (`hcompat`: the first-jet
background sensitivity is below the phase gain of the next node).
Source: 03-separation.tex:46–58,106–109; 02-flags.tex:581–727;
`hcompat`: 02-flags.tex:735–747,775–781 (Lemma flags-background), 03-separation.tex:115–125. -/
theorem flag_retained_contours_proof {m k : ℕ} {F : FlagSignature m k}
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
          (W.geometry.room sign j).good u = (G.room sign j).good u := by
  classical
  obtain ⟨W₀⟩ := buffered_contours_of_compatible H hwidth A K hA hK epsilonCeiling hepsilon
    hcompat
  have heps : ∀ j ∈ joins, W₀.geometry.epsilon j = G.epsilon j := fun j hj => by
    rw [W₀.epsilon_eq j (by rw [hjoins j hj]; exact hsmall j hj), hjoins j hj]
  have hev : ∀ᶠ u in atTop, ∀ p : Bool × Fin m, p.2 ∈ joins →
      (W₀.geometry.room p.1 p.2).good u = (G.room p.1 p.2).good u := by
    rw [eventually_all]
    intro p
    by_cases hp : p.2 ∈ joins
    · exact (good_eventually_eq H hwidth W₀.geometry G W₀.determination hdet p.1 p.2
        (heps p.2 hp)).mono fun u hu _ => hu
    · exact Eventually.of_forall fun u h => absurd h hp
  obtain ⟨U, hU⟩ := eventually_atTop.1 hev
  obtain ⟨W, -, hWe, hWr⟩ := ContourConstruction.exists_restrict W₀ (max U W₀.geometry.commonStart) (le_max_right _ _)
  refine ⟨W, fun j hj => ⟨by rw [hWe]; exact heps j hj, fun sign u hu => ?_⟩⟩
  rw [(hWr sign j).1]
  rw [(hWr sign j).2] at hu
  exact hU u (le_trans (le_max_left _ _) hu.le) (sign, j) hj

end Hilbert16.PackageProofs.RetainedContours
