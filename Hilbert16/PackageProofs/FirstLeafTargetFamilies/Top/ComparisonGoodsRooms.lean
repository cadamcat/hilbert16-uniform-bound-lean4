import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonLogRates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonSideCosine
/-!
# Band membership of foreign sides

Source: 02-flags.tex:581–597,672–690; 03-separation.tex:1080–1092.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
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

/-- The side lies strictly above the height zero. -/
theorem ec_side_pos {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : 0 < room.side u := by
  have horder := room.ordered u hu
  have hg := room.collar_small u hu
  have hc := room.collar_positive u hu
  have hs := room.side_positive u hu
  linarith [horder.2.1]

/-- The side lies below the top of the room. -/
theorem ec_side_lt_upper {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : room.side u < room.upper u := by
  have horder := room.ordered u hu
  have hs := room.side_positive u hu
  linarith [horder.2.2]

/-- The bottom of the good collar lies below the side. -/
theorem ec_good_sub_collar_lt_side {sign : Bool} (room : BandRoom sign) {u : ℝ}
    (hu : room.start < u) : room.good u - room.collarWidth u < room.side u := by
  have h := ec_good_lt_side room hu
  have hc := room.collar_positive u hu
  linarith

/-- A smaller foreign side belongs to this band once the preceding good contours
have crossed. The initial band uses its real ray. -/
theorem foreign_side_domain {P1 : FreePath F} (Ha : AngularGeometry P) (Hb : AngularGeometry P1)
    {sign : Bool} {j : Fin m} {u : ℝ}
    (hstart : ∀ i, i ≤ j → (Ha.room sign i).start < u ∧ (Hb.room sign i).start < u)
    (hprev : ∀ i, i < j → (Ha.room sign i).good u < (Hb.room sign i).side u)
    (hle : (Hb.room sign j).side u ≤ (Ha.room sign j).side u) :
    atHeight sign u ((Hb.room sign j).side u) ∈ (Ha.room sign j).domain := by
  have hstarta := (hstart j le_rfl).1
  have hstartb := (hstart j le_rfl).2
  have hpos := ec_side_pos (Hb.room sign j) hstartb
  refine (ec_atHeight_mem_band_iff _ _ _).mpr
    ⟨hstarta, ?_, hle.trans_lt (ec_side_lt_upper _ hstarta)⟩
  by_cases hj0 : j.val = 0
  · have hray := Ha.root_ray j hj0 sign u hstarta
    have hmem0 : atHeight sign u 0 ∈ (Ha.room sign j).domain := by
      simpa [atHeight] using hray
    have hlow := ((ec_atHeight_mem_band_iff _ _ _).mp hmem0).2.1
    linarith
  · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
    let p : Fin m := ⟨j.val - 1, by omega⟩
    have hpval : p.val = j.val - 1 := rfl
    have hpm : p.val + 1 < m := by rw [hpval]; omega
    have hpj : p < j := by change p.val < j.val; rw [hpval]; omega
    have hcommona : Ha.commonStart < u := by rwa [Ha.common_start] at hstarta
    have hcommonb : Hb.commonStart < u := by rwa [Hb.common_start] at hstartb
    have hloweq := Ha.entering_boundary sign j hjpos u hcommona
    change (Ha.room sign j).lower u =
      (Ha.room sign p).good u - (Ha.room sign p).collarWidth u at hloweq
    have hcon := Hb.contours_nested sign p hpm u hcommonb
    have hidx : (⟨p.val + 1, hpm⟩ : Fin m) = j := Fin.ext (by change p.val + 1 = j.val; omega)
    rw [hidx] at hcon
    have hswi := (Hb.room sign p).side_positive u (hstart p hpj.le).2
    have hmid := ec_good_sub_collar_lt_side (Hb.room sign j) hstartb
    have hcw := (Ha.room sign p).collar_positive u (hstart p hpj.le).1
    have hcross := hprev p hpj
    rw [hloweq]
    linarith

end Hilbert16.PackageProofs.FirstLeafTargetFamilies.CollarComparison.Goods
