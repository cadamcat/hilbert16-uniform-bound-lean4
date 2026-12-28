import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.ControlledResponse.CutParameters
import Hilbert16.OneRateLayers.PathSupply.Pending.BandRoomCut
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryWithRooms
/-! # Chart cuts retaining side functions and contours -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.InversePackets.DatumEstimates.ControlledResponse
open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply

/-- A smaller geometry in the chart rooms keeps the side functions, retained
contours and determinations. Source: 02-flags.tex:581–634; 04-calculus.tex:46–77. -/
theorem exists_retained_chartCut_with_samples {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = max G.bufferPower 6 ∧
      G'.sideDefining = G.sideDefining ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j u, G'.commonStart < u →
        (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
        (G'.room sign j).sideWidth u ≤
          2 / (G'.constant * P.rate j u * (1 + P.referenceLog j u) ^ G'.bufferPower)) ∧
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, G'.commonStart < u →
        -(1 / P.rate j u) ≤ (G'.room sign j).lower u) ∧
      ∀ sign j z, z ∈ (G.room sign j).domain →
        (j.val = 0 → -(1 / P.rate j z.re) < signedHeight sign z) →
        signedHeight sign z < (G.room sign j).side z.re + 2 *
          (1 / (G.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ max G.bufferPower 6)) →
        z ∈ (G'.room sign j).domain := by
  classical
  obtain ⟨lam, w, lo, hwcont, hloCont, hlampos, hwpos, hwle, hlolt, hlamEq, hwEq, hloEq⟩ :=
    chartCut_parameters G
  let bp : ℕ := max G.bufferPower 6
  have hbp : G.bufferPower ≤ bp := le_max_left _ _
  let cut (sign : Bool) (j : Fin m) :=
    BandRoom.exists_cut (G.room sign j) (w j) (lo sign j) (hwcont j) (hloCont sign j)
      (fun u hu => hwpos j u)
      (fun u hu => hwle sign j u (by rw [← G.common_start sign j]; exact hu))
      (fun u hu => hlolt sign j u (by rw [← G.common_start sign j]; exact hu))
  let R : (sign : Bool) → Fin m → BandRoom sign := fun sign j => Classical.choose (cut sign j)
  have hR (sign : Bool) (j : Fin m) := Classical.choose_spec (cut sign j)
  have hstart : ∀ sign j, (R sign j).start = G.commonStart := by
    intro sign j
    exact (hR sign j).1.trans (G.common_start sign j)
  have hgood : ∀ sign j, (R sign j).good = (G.room sign j).good := by
    intro sign j
    rcases hR sign j with ⟨_, _, hg, _, _, _, _⟩
    exact hg
  have hside : ∀ sign j, (R sign j).side = (G.room sign j).side := by
    intro sign j
    rcases hR sign j with ⟨_, _, _, hs, _, _, _⟩
    exact hs
  have hcollar : ∀ sign j, (R sign j).collarWidth = (G.room sign j).collarWidth := by
    intro sign j
    rcases hR sign j with ⟨_, _, _, _, _, hc, _⟩
    exact hc
  have hdom : ∀ sign j, (R sign j).domain ⊆ (G.room sign j).domain := by
    intro sign j z hz
    rcases hR sign j with ⟨hs, hl, _, _, hu, _, _⟩
    change (R sign j).start < z.re ∧ (R sign j).lower z.re <
      signedHeight sign z ∧ signedHeight sign z < (R sign j).upper z.re at hz
    rw [hs, hl, hu] at hz
    exact ⟨hz.1, (le_max_left _ _).trans_lt hz.2.1, hz.2.2.trans_le (min_le_left _ _)⟩
  have hsw : ∀ sign j u, G.commonStart < u →
      (R sign j).sideWidth u ≤ (G.room sign j).sideWidth u := by
    intro sign j u hu
    rcases hR sign j with ⟨_, _, _, _, _, _, hw⟩
    rw [hw]
    exact hwle sign j u hu
  have hswl : ∀ sign j u, G.commonStart < u →
      1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤ (R sign j).sideWidth u := by
    intro sign j u hu
    rcases hR sign j with ⟨_, _, _, _, _, _, hw⟩
    rw [hw]
    rw [hwEq sign j u hu]
  have hentering : ∀ sign (j : Fin m) (hj : 0 < j.val) u, G.commonStart < u →
      (R sign j).lower u =
        (R sign ⟨j.val - 1, by omega⟩).good u -
          (R sign ⟨j.val - 1, by omega⟩).collarWidth u := by
    intro sign j hj u hu
    let p : Fin m := ⟨j.val - 1, by omega⟩
    rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
    rw [hl]
    dsimp only
    have hjne : j.val ≠ 0 := by omega
    rw [hloEq sign j u hu, if_neg hjne]
    rw [G.entering_boundary sign j hj u hu]
    rw [hgood sign p, hcollar sign p]
    simp [p]
  have hcutAbove : ∀ sign j u, G.commonStart < u →
      (G.room sign j).good u - (G.room sign j).collarWidth u <
        (G.room sign j).side u + 2 * w j u := by
    intro sign j u hu
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hord := (G.room sign j).ordered u hroom
    have hc := (G.room sign j).collar_positive u hroom
    have hw := hwpos j u
    have hsidew := (G.room sign j).side_positive u hroom
    have hgoodCollar := hord.2.1
    have hnear : (G.room sign j).good u - (G.room sign j).collarWidth u <
        (G.room sign j).good u + (G.room sign j).collarWidth u := by linarith
    have hfar : (G.room sign j).side u - (G.room sign j).sideWidth u <
        (G.room sign j).side u + 2 * w j u := by linarith
    exact hnear.trans (hgoodCollar.trans hfar)
  have henteringOverlap : ∀ (sign : Bool) (j : Fin m) (hj : 0 < j.val),
      (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain := by
    intro sign j hj z hz
    let p : Fin m := ⟨j.val - 1, by omega⟩
    have hzPrevDomain : z ∈ (G.room sign p).domain := hdom sign p hz.1
    have hzClose : |signedHeight sign z - (G.room sign p).good z.re| <
        (G.room sign p).collarWidth z.re := by
      have hzCloseR : |signedHeight sign z - (R sign p).good z.re| <
          (R sign p).collarWidth z.re := by
        change z ∈ (R sign p).domain ∧
          |signedHeight sign z - (R sign p).good z.re| < (R sign p).collarWidth z.re at hz
        exact hz.2
      rw [hgood sign p, hcollar sign p] at hzCloseR
      exact hzCloseR
    have hzOldCollar : z ∈ (G.room sign p).collar := ⟨hzPrevDomain, hzClose⟩
    have hzNextOld : z ∈ (G.room sign j).domain := G.entering_overlap sign j hj hzOldCollar
    rcases hzNextOld with ⟨hzStart, hzLower, hzUpper⟩
    have hu : G.commonStart < z.re := by rw [← G.common_start sign j]; exact hzStart
    have hordPrev := (G.room sign p).ordered z.re (by rw [G.common_start]; exact hu)
    have hheightPrev : signedHeight sign z <
        (G.room sign p).side z.re + (G.room sign p).sideWidth z.re := by
      have hclose := (abs_lt.mp hzClose).2
      have hwidth := (G.room sign p).side_positive z.re (by rw [G.common_start]; exact hu)
      linarith
    have hpnext : p.val + 1 < m := by dsimp [p]; omega
    have hnest := G.contours_nested sign p hpnext z.re hu
    have hpSucc : (⟨p.val + 1, hpnext⟩ : Fin m) = j := by
      apply Fin.ext
      dsimp [p]
      omega
    rw [hpSucc] at hnest
    have hheightNext : signedHeight sign z < (G.room sign j).side z.re + 2 * w j z.re :=
      (hheightPrev.trans hnest).trans (hcutAbove sign j z.re hu)
    rcases hR sign j with ⟨hs, hl, _, _, hup, _, _⟩
    have hlowerEq : (R sign j).lower z.re = (G.room sign j).lower z.re := by
      rw [hl]
      dsimp only
      rw [hloEq sign j z.re hu, if_neg (show j.val ≠ 0 by omega), max_self]
    change (R sign j).start < z.re ∧ (R sign j).lower z.re <
      signedHeight sign z ∧ signedHeight sign z < (R sign j).upper z.re
    rw [hs, hlowerEq, hup]
    exact ⟨hzStart, hzLower, lt_min hzUpper hheightNext⟩
  have hfringeOverlap : ∀ (sign : Bool) (j : Fin m) (hj : j.val + 1 < m),
      (R sign j).fringe ⊆ (R sign ⟨j.val + 1, hj⟩).domain := by
    intro sign j hj z hz
    let n : Fin m := ⟨j.val + 1, hj⟩
    have hzOwnDomain : z ∈ (G.room sign j).domain := hdom sign j hz.1
    have hzOldFringe : z ∈ (G.room sign j).fringe := by
      refine ⟨hzOwnDomain, ?_⟩
      constructor
      · simpa [hgood sign j, hcollar sign j] using hz.2.1
      · simpa [hside sign j] using hz.2.2
    have hzNextOld : z ∈ (G.room sign n).domain := G.fringe_overlap sign j hj hzOldFringe
    rcases hzNextOld with ⟨hzStart, hzLower, hzUpper⟩
    have hu : G.commonStart < z.re := by rw [← G.common_start sign n]; exact hzStart
    have hsideBound : signedHeight sign z ≤ (G.room sign j).side z.re := by
      simpa [hside sign j] using hz.2.2
    have hnest := G.contours_nested sign j hj z.re hu
    have hnextGood : (G.room sign n).good z.re - (G.room sign n).collarWidth z.re <
        (G.room sign n).side z.re + 2 * w n z.re := hcutAbove sign n z.re hu
    have hheightNext : signedHeight sign z < (G.room sign n).side z.re + 2 * w n z.re := by
      have hside : (G.room sign j).side z.re <
          (G.room sign n).good z.re - (G.room sign n).collarWidth z.re := by
        have hw := (G.room sign j).side_positive z.re (by rw [G.common_start]; exact hu)
        linarith
      exact (hsideBound.trans_lt (hside.trans hnextGood))
    rcases hR sign n with ⟨hs, hl, _, _, hup, _, _⟩
    have hlowerEq : (R sign n).lower z.re = (G.room sign n).lower z.re := by
      rw [hl]
      dsimp only
      rw [hloEq sign n z.re hu, if_neg (show n.val ≠ 0 by dsimp [n]; omega), max_self]
    change (R sign n).start < z.re ∧ (R sign n).lower z.re <
      signedHeight sign z ∧ signedHeight sign z < (R sign n).upper z.re
    rw [hs, hlowerEq, hup]
    exact ⟨hzStart, hzLower, lt_min hzUpper hheightNext⟩
  have hroot : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → (u : ℂ) ∈ (R sign j).domain := by
    intro j hj sign u hu
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hzold := G.root_ray j hj sign u hroom
    rcases hzold with ⟨_, hlowOld, hupOld⟩
    have hzbounds : (G.room sign j).lower u < 0 ∧ 0 < (G.room sign j).upper u := by
      simpa [signedHeight] using And.intro hlowOld hupOld
    have hgood := (G.room sign j).collar_small u hroom
    have hord := (G.room sign j).ordered u hroom
    have hside : 0 < (G.room sign j).side u := by
      have hw := (G.room sign j).side_positive u hroom
      have hc := (G.room sign j).collar_positive u hroom
      have hgap := hord.2.1
      linarith
    have hlow : max ((G.room sign j).lower u) (lo sign j u) < 0 := by
      apply max_lt hzbounds.1
      rw [hloEq sign j u hu, if_pos hj]
      exact neg_lt_zero.mpr (one_div_pos.mpr ((hlamEq sign j u hu) ▸ hlampos j u))
    have htop : 0 < (G.room sign j).side u + 2 * w j u := by
      nlinarith [hside, hwpos j u]
    have hup : 0 < min ((G.room sign j).upper u)
        ((G.room sign j).side u + 2 * w j u) := lt_min hzbounds.2 htop
    rcases hR sign j with ⟨hs, hl, _, _, hupp, _, _⟩
    change (R sign j).start < (u : ℂ).re ∧ (R sign j).lower (u : ℂ).re <
      signedHeight sign (u : ℂ) ∧ signedHeight sign (u : ℂ) < (R sign j).upper (u : ℂ).re
    rw [hs, hl, hupp]
    simp only [Complex.ofReal_re, Complex.ofReal_im, signedHeight, mul_zero]
    exact ⟨hroom, hlow, hup⟩
  have hfirst : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → -(R sign j).lower u ≤ (R (!sign) j).good u := by
    intro j hj sign u hu
    rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
    rw [hl, hgood (!sign) j]
    dsimp only
    have hold := G.first_lower j hj sign u hu
    have hmax := le_max_left ((G.room sign j).lower u) (lo sign j u)
    linarith
  obtain ⟨Z, hroomEq, hcommon, hdetermination, hweight, hpower, hepsilon, hconstant,
      herror, hjet, hpolylog, hbuffer⟩ :=
    AngularGeometry.exists_withRooms G R bp hbp hstart hgood hside hcollar hdom hsw hswl
      hentering henteringOverlap hfringeOverlap hroot hfirst
  let G' : AngularGeometry P := { Z with
    sideDefining := G.sideDefining
    side_equation := by
      intro sign j u hu
      rw [hroomEq, hside sign j]
      apply G.side_equation sign j u
      simpa only [G.common_start, Z.common_start, hcommon] using hu
    side_approximation := by
      intro sign j z hz
      rw [hdetermination, hweight, hpower, herror]
      exact G.side_approximation sign j z (hdom sign j (by simpa only [hroomEq] using hz))
    inward_positive := by
      intro sign j z hz hbelow
      apply G.inward_positive sign j z (hdom sign j (by simpa only [hroomEq] using hz))
      simpa only [hroomEq, hside sign j] using hbelow }
  refine ⟨G', hcommon, hdetermination, hweight, hpower, hepsilon, hconstant, herror,
    hjet, hpolylog, hbuffer, rfl, ?_, ?_, ?_, ?_⟩
  · intro sign j
    change (Z.room sign j).good = _ ∧ (Z.room sign j).side = _ ∧
      (Z.room sign j).collarWidth = _ ∧ (Z.room sign j).domain ⊆ _
    rw [hroomEq]
    exact ⟨hgood sign j, hside sign j, hcollar sign j, hdom sign j⟩
  · intro sign j u hu
    have hRwidth := hR sign j
    rcases hRwidth with ⟨_, _, _, hs, hup, _, hw⟩
    constructor
    · rw [hroomEq, hup, hs, hw]
      exact min_le_right _ _
    · rw [hroomEq, hw, hconstant, hbuffer]
      rw [hwEq sign j u (by rw [← hcommon]; exact hu)]
      have hroom : (G.room sign j).start < u := by
        rw [G.common_start]
        exact (by rw [← hcommon]; exact hu)
      have hden : 0 < G.constant * P.rate j u *
          (1 + P.referenceLog j u) ^ bp := by
        exact mul_pos (mul_pos G.constant_positive (G.rates_positive sign j u hroom))
          (pow_pos (by linarith [G.reference_positive sign j j u hroom]) _)
      exact div_le_div_of_nonneg_right (by norm_num) hden.le
  · intro sign j hj u hu
    have huG : G.commonStart < u := by rw [hcommon] at hu; exact hu
    have hrate := hlamEq sign j u huG
    rw [hroomEq]
    calc
      -(1 / P.rate j u) = lo sign j u := by rw [hloEq sign j u huG, if_pos hj]
      _ ≤ (R sign j).lower u := by
        rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
        rw [hl]
        exact le_max_right _ _
  · intro sign j z inside root upper
    have past : G.commonStart < z.re := (G.common_start sign j).symm.trans_lt inside.1
    change z ∈ (Z.room sign j).domain
    rw [hroomEq]
    obtain ⟨hs, hl, _, _, hup, _, _⟩ := hR sign j
    have lowerCut :
        (R sign j).lower z.re = max ((G.room sign j).lower z.re)
          (if j.val = 0 then -(1 / P.rate j z.re) else (G.room sign j).lower z.re) := by
      calc
        _ = max ((G.room sign j).lower z.re) (lo sign j z.re) := congrFun hl z.re
        _ = _ := by rw [hloEq sign j z.re past]
    have upperCut :
        (R sign j).upper z.re = min ((G.room sign j).upper z.re)
          ((G.room sign j).side z.re + 2 *
            (1 / (G.constant * P.rate j z.re * (1 + P.referenceLog j z.re) ^ max G.bufferPower 6))) := by
      calc
        _ = min ((G.room sign j).upper z.re) ((G.room sign j).side z.re + 2 * w j z.re) := congrFun hup z.re
        _ = _ := by rw [hwEq sign j z.re past]
    change (R sign j).start < z.re ∧ (R sign j).lower z.re < signedHeight sign z ∧
      signedHeight sign z < (R sign j).upper z.re
    rw [hs, lowerCut, upperCut]
    refine ⟨inside.1, max_lt inside.2.1 ?_, lt_min inside.2.2 upper⟩
    split_ifs with first
    · exact root first
    · exact inside.2.1

/-- A smaller geometry in the chart rooms keeps the side functions,
retained contours and determinations.
Source: 02-flags.tex:581–634; 04-calculus.tex:46–77. -/
theorem exists_retained_chartCut {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = max G.bufferPower 6 ∧
      G'.sideDefining = G.sideDefining ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).side = (G.room sign j).side ∧
        (G'.room sign j).collarWidth = (G.room sign j).collarWidth ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j u, G'.commonStart < u →
        (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
        (G'.room sign j).sideWidth u ≤
          2 / (G'.constant * P.rate j u * (1 + P.referenceLog j u) ^ G'.bufferPower)) ∧
      ∀ sign (j : Fin m), j.val = 0 → ∀ u, G'.commonStart < u →
        -(1 / P.rate j u) ≤ (G'.room sign j).lower u := by
  obtain ⟨G', start, det, weight, power, angle, constant, error, jet, logPower, buffer, defining,
    rooms, outer, lower, _⟩ := exists_retained_chartCut_with_samples G
  exact ⟨G', start, det, weight, power, angle, constant, error, jet, logPower, buffer, defining, rooms, outer, lower⟩

#print axioms exists_retained_chartCut_with_samples

end Hilbert16.InversePackets.DatumEstimates.ControlledResponse
