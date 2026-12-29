import Hilbert16.Blueprint.FlagGeometry
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonTails
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ComparisonSideCosine
/-!
# Band membership of foreign sides

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {P : FreePath F}

theorem ec_atHeight_re (sign : Bool) (u v : ℝ) : (atHeight sign u v).re = u := by
  simp [atHeight]

theorem ec_atHeight_im (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).im = lateralSign sign * v := by
  simp [atHeight]

theorem ec_signedHeight_atHeight (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

theorem ec_atHeight_mem_band_iff {sign : Bool} (room : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ room.domain ↔
      room.start < u ∧ room.lower u < v ∧ v < room.upper u := by
  simp only [BandRoom.domain, mem_ofPred_eq, ec_atHeight_re, ec_signedHeight_atHeight]

theorem ec_good_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.good u) ∈ room.domain := by
  apply (ec_atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

theorem ec_side_height_mem_band {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : atHeight sign u (room.side u) ∈ room.domain := by
  apply (ec_atHeight_mem_band_iff room _ _).mpr
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  exact ⟨hu, by linarith, by linarith⟩

/-- The good contour lies below the side. -/
theorem ec_good_lt_side {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : room.good u < room.side u := by
  have horder := room.ordered u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  linarith [horder.2.1]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods
