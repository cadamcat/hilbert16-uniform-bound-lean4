import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.OneRateLayers.PathSupply.Pending.BandRoomCut
import Hilbert16.OneRateLayers.PathSupply.Pending.GeometryWithRooms
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

private theorem AngularGeometry.exists_withRooms_local {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (G : AngularGeometry P) (R : (sign : Bool) → Fin m → BandRoom sign)
    (bp : ℕ) (hbp : G.bufferPower ≤ bp)
    (hstart : ∀ sign j, (R sign j).start = G.commonStart)
    (hgood : ∀ sign j, (R sign j).good = (G.room sign j).good)
    (hside : ∀ sign j, (R sign j).side = (G.room sign j).side)
    (hcollar : ∀ sign j, (R sign j).collarWidth = (G.room sign j).collarWidth)
    (hdom : ∀ sign j, (R sign j).domain ⊆ (G.room sign j).domain)
    (hsw : ∀ sign j u, G.commonStart < u →
      (R sign j).sideWidth u ≤ (G.room sign j).sideWidth u)
    (hswl : ∀ sign j u, G.commonStart < u →
      1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤ (R sign j).sideWidth u)
    (hentering : ∀ sign (j : Fin m) (h : 0 < j.val) u, G.commonStart < u →
      (R sign j).lower u =
        (R sign ⟨j.val - 1, by omega⟩).good u -
          (R sign ⟨j.val - 1, by omega⟩).collarWidth u)
    (hentering_overlap : ∀ (sign : Bool) (j : Fin m) (h : 0 < j.val),
      (R sign ⟨j.val - 1, by omega⟩).collar ⊆ (R sign j).domain)
    (hfringe_overlap : ∀ (sign : Bool) (j : Fin m) (h : j.val + 1 < m),
      (R sign j).fringe ⊆ (R sign ⟨j.val + 1, h⟩).domain)
    (hroot : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → (u : ℂ) ∈ (R sign j).domain)
    (hfirst : ∀ j : Fin m, j.val = 0 → ∀ (sign : Bool) (u : ℝ),
      G.commonStart < u → -(R sign j).lower u ≤ (R (!sign) j).good u) :
    ∃ G' : AngularGeometry P, G'.room = R ∧
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = bp ∧ G'.sideDefining = G.sideDefining := by
  have hroomStart : ∀ sign j u, (R sign j).start < u → (G.room sign j).start < u := by
    intro sign j u hu
    rw [G.common_start sign j]
    rw [hstart sign j] at hu
    exact hu
  have hcollarSub : ∀ sign j, (R sign j).collar ⊆ (G.room sign j).collar := by
    intro sign j z hz
    rcases hz with ⟨hzdom, hclose⟩
    refine ⟨hdom sign j hzdom, ?_⟩
    simpa only [hgood sign j, hcollar sign j] using hclose
  have hfringeSub : ∀ sign j, (R sign j).fringe ⊆ (G.room sign j).fringe := by
    intro sign j z hz
    rcases hz with ⟨hzdom, ⟨hbelowGood, hbelowSide⟩⟩
    refine ⟨hdom sign j hzdom, ?_⟩
    exact ⟨by simpa only [hgood sign j, hcollar sign j] using hbelowGood,
      by simpa only [hside sign j] using hbelowSide⟩
  let G' : AngularGeometry P := {
    G with
    room := R
    common_start := hstart
    domain_inside := fun sign j z hz => G.domain_inside sign j (hdom sign j hz)
    path_domain := fun sign j z hz => G.path_domain sign j (hdom sign j hz)
    bufferPower := bp
    reference_positive := fun sign j i u hu =>
      G.reference_positive sign j i u (hroomStart sign j u hu)
    real_rate_bounds := fun sign j i u hu =>
      G.real_rate_bounds sign j i u (hroomStart sign j u hu)
    real_rate_order := fun sign j i l u hu hil =>
      G.real_rate_order sign j i l u (hroomStart sign j u hu) hil
    real_gap_bounds := fun sign j i l u hu hil =>
      G.real_gap_bounds sign j i l u (hroomStart sign j u hu) hil
    relative_gap_speed := fun sign j i h u hu =>
      G.relative_gap_speed sign j i h u (hroomStart sign j u hu)
    reference_jet_bounds := fun sign j i r u hr hrle hu =>
      G.reference_jet_bounds sign j i r u hr hrle (hroomStart sign j u hu)
    gap_jet_bounds := fun sign j i l r u hil hr hrle hu =>
      G.gap_jet_bounds sign j i l r u hil hr hrle (hroomStart sign j u hu)
    second_rate_small := fun sign j i u hu =>
      G.second_rate_small sign j i u (hroomStart sign j u hu)
    angular_width := fun sign j z hz => G.angular_width sign j z (hdom sign j hz)
    angular_real := fun sign j i z hji hz => G.angular_real sign j i z hji (hdom sign j hz)
    angular_imaginary := fun sign j i z hji hz =>
      G.angular_imaginary sign j i z hji (hdom sign j hz)
    angular_gap := fun sign j i l z hji hil hz =>
      G.angular_gap sign j i l z hji hil (hdom sign j hz)
    angular_speed := fun sign j i z hji hz => G.angular_speed sign j i z hji (hdom sign j hz)
    vertical_real_speed := fun sign j i z hji hz =>
      G.vertical_real_speed sign j i z hji (hdom sign j hz)
    horizontal_phase := fun sign j => (G.horizontal_phase sign j).imp fun _ =>
      Exists.imp fun _ h z hz hU => h z (hdom sign j hz) hU
    free_path_jets := fun sign j l r z hjl hr hz =>
      G.free_path_jets sign j l r z hjl hr (hdom sign j hz)
    collar_width_lower := fun sign j u hu =>
      by
        simpa only [hcollar sign j] using
          G.collar_width_lower sign j u (hroomStart sign j u hu)
    collar_width_upper := fun sign j u hu =>
      by
        simpa only [hcollar sign j] using
          G.collar_width_upper sign j u (hroomStart sign j u hu)
    collar_width_quarter := fun sign j u hu => by
      simpa only [hcollar sign j] using G.collar_width_quarter sign j u (hroomStart sign j u hu)
    side_width_lower := fun sign j u hu =>
      hswl sign j u (by rw [← hstart sign j]; exact hu)
    rates_positive := fun sign j u hu => G.rates_positive sign j u (hroomStart sign j u hu)
    good_equation := by
      intro sign j u hu
      simpa only [hgood sign j] using
        G.good_equation sign j u (hroomStart sign j u hu)
    good_phase := by
      intro sign j u hu
      simpa only [hgood sign j] using G.good_phase sign j u (hroomStart sign j u hu)
    side_equation := by
      intro sign j u hu
      simpa only [hside sign j] using G.side_equation sign j u (hroomStart sign j u hu)
    side_approximation := fun sign j z hz =>
      G.side_approximation sign j z (hdom sign j hz)
    good_cost := fun sign j z hz => G.good_cost sign j z (hcollarSub sign j hz)
    retained_buffer := by
      intro sign j i z hij hz
      have hu := hroomStart sign j z.re hz.1
      have hlog := G.reference_positive sign j i z.re hu
      have hbase : 1 ≤ 1 + P.referenceLog i z.re := by linarith
      have hpow : (1 + P.referenceLog i z.re) ^ G.bufferPower ≤
          (1 + P.referenceLog i z.re) ^ bp := pow_le_pow_right₀ hbase hbp
      have hquot : P.scale i z.re / (1 + P.referenceLog i z.re) ^ bp ≤
          P.scale i z.re / (1 + P.referenceLog i z.re) ^ G.bufferPower :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (pow_pos (by linarith) _ ) hpow
      exact hquot.trans (G.retained_buffer sign j i z hij (hdom sign j hz))
    side_buffer := fun sign j z hz => G.side_buffer sign j z (hfringeSub sign j hz)
    later_ratio := fun sign j i l z hji hil hz =>
      G.later_ratio sign j i l z hji hil (hfringeSub sign j hz)
    later_join_cost := fun sign j i z hji hz =>
      G.later_join_cost sign j i z hji (hcollarSub sign j hz)
    exceptional_speed_bound := fun sign j h z hz =>
      G.exceptional_speed_bound sign j h z (hdom sign j hz)
    exceptional_large_speed := fun sign j h u hu hlarge =>
      G.exceptional_large_speed sign j h u (hroomStart sign j u hu) hlarge
    entering_boundary := hentering
    contours_nested := by
      intro sign j hj u hu
      have hOld := G.contours_nested sign j hj u hu
      calc
        (R sign j).side u + (R sign j).sideWidth u ≤
            (G.room sign j).side u + (G.room sign j).sideWidth u := by
          rw [hside sign j]
          exact add_le_add le_rfl (hsw sign j u hu)
        _ < (G.room sign ⟨j.val + 1, hj⟩).good u -
            (G.room sign ⟨j.val + 1, hj⟩).collarWidth u := hOld
        _ = (R sign ⟨j.val + 1, hj⟩).good u -
            (R sign ⟨j.val + 1, hj⟩).collarWidth u := by
          rw [hgood sign ⟨j.val + 1, hj⟩, hcollar sign ⟨j.val + 1, hj⟩]
    inward_positive := by
      intro sign j z hz hbelow
      have hbelowOld : signedHeight sign z < (G.room sign j).side z.re := by
        simpa only [hside sign j] using hbelow
      exact G.inward_positive sign j z (hdom sign j hz) hbelowOld
    inward_buffer := by
      intro sign j z hz hbelow
      have hbelowOld : signedHeight sign z ≤ (G.room sign j).side z.re := by
        simpa only [hside sign j] using hbelow
      simpa using G.inward_buffer sign j z (hdom sign j hz) hbelowOld
    entering_overlap := hentering_overlap
    fringe_overlap := hfringe_overlap
    first_lower := fun j hj sign u hu => hfirst j hj sign u hu
    root_ray := by
      intro j hj sign u hu
      exact hroot j hj sign u (by rw [← hstart sign j]; exact hu)
  }
  refine ⟨G', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  exact ⟨rfl, rfl, rfl⟩

/- Proof sketch. `C := G.constant`, `bp := max G.bufferPower 6`, `λ j u := max (P.rate j u) (1 / C)`
(continuous: `Hilbert16.FlagContours.rate_continuous`), `w j u := 1 / (C * λ j u *
(max (1 + P.referenceLog j u) 1) ^ bp)` (continuous, positive), `lo j u := if j.val = 0 then
-(1 / λ j u) else (G.room sign j).lower u`. For `u > commonStart` (`G.common_start`): `1 < L_j u`
(`reference_positive`) and `L_j/C ≤ Λ_j` (`real_rate_bounds`) give `λ j u = Λ_j u` and
`max (1 + L) 1 = 1 + L`, so `w ≤ sideWidth` from `side_width_lower` (`(1+L)^bufferPower ≤ (1+L)^bp`).
`lo < good - collar`: band 0 `-(1/λ) < 0 < good - collar` (`collar_small`); other bands `ordered`.
Rooms `R sign j` from `BandRoom.exists_cut (G.room sign j) (w j) (lo sign j)` (`choose`). Then
`AngularGeometry.exists_withRooms G R bp`: domain ⊆ (`le_max_left`, `min_le_left`); `hsw`, `hswl` from
the equalities above; `hentering`: `lo j = lower` for `j ≠ 0` (`max_self`) and the old `entering_boundary`;
`hentering_overlap`: a point of the collar of band `j-1` lies in the old domain of band `j` (old
`entering_overlap`) and has height `< good_{j-1} + collar_{j-1} < side_{j-1} + sw_{j-1} < good_j - collar_j
< side_j + 2 w_j` (`ordered`, `contours_nested`); `hfringe_overlap`: old `fringe_overlap`, `lo (j+1) = lower`,
height `≤ side_j < good_{j+1} - collar_{j+1} < side_{j+1} + 2 w_{j+1}`; `hroot`: old `root_ray`,
`-(1/λ) < 0`, `0 < good_0 < side_0 < side_0 + 2 w_0`. The three last conclusions: `min_le_right`,
`w ≤ 2 w` with `λ = Λ`, and `le_max_right` with `λ 0 u = Λ_0 u`. -/
/-- The chart cut of an angular geometry: rooms ending within twice their side
width above the side, side widths at their minimal size for a buffer power at
least six, and a first band reaching below the real ray only within height
`1/Λ_0`. All other data are kept. -/
theorem AngularGeometry.exists_chartCut_retainingCollars {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = max G.bufferPower 6 ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j u, G'.commonStart < u →
        (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
        (G'.room sign j).sideWidth u ≤
          2 / (G'.constant * P.rate j u * (1 + P.referenceLog j u) ^ G'.bufferPower)) ∧
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, G'.commonStart < u →
        -(1 / P.rate j u) ≤ (G'.room sign j).lower u) ∧
      (∀ sign j, (G'.room sign j).side = (G.room sign j).side) ∧
      G'.sideDefining = G.sideDefining ∧
      (∀ sign j, (G'.room sign j).collarWidth = (G.room sign j).collarWidth) := by
  let bp : ℕ := max G.bufferPower 6
  let lam : Fin m → ℝ → ℝ := fun j u => max (P.rate j u) (1 / G.constant)
  let w : Fin m → ℝ → ℝ := fun j u =>
    1 / (G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp)
  let lo : Bool → Fin m → ℝ → ℝ := fun sign j u =>
    if j.val = 0 then -(1 / lam j u) else (G.room sign j).lower u
  have hbp : G.bufferPower ≤ bp := by
    dsimp [bp]
    exact le_max_left _ _
  have hlamcont (j : Fin m) : Continuous (lam j) := by
    dsimp [lam]
    exact (Hilbert16.FlagContours.rate_continuous P j).max continuous_const
  have hlampos (j : Fin m) (u : ℝ) : 0 < lam j u := by
    dsimp [lam]
    exact lt_of_lt_of_le (div_pos one_pos G.constant_positive) (le_max_right _ _)
  have hbasecont (j : Fin m) : Continuous (fun u => max (1 + P.referenceLog j u) 1) := by
    exact (continuous_const.add (P.referenceLog_smooth j).continuous).max continuous_const
  have hdencont (j : Fin m) :
      Continuous (fun u => G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp) := by
    exact (continuous_const.mul (hlamcont j)).mul ((hbasecont j).pow bp)
  have hdenpos (j : Fin m) (u : ℝ) :
      0 < G.constant * lam j u * (max (1 + P.referenceLog j u) 1) ^ bp := by
    have hbase : 0 < max (1 + P.referenceLog j u) 1 :=
      lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact mul_pos (mul_pos G.constant_positive (hlampos j u)) (pow_pos hbase bp)
  have hwcont (j : Fin m) : Continuous (w j) := by
    dsimp [w]
    exact continuous_const.div (hdencont j) (fun u => (hdenpos j u).ne')
  have hloCont (sign : Bool) (j : Fin m) : Continuous (lo sign j) := by
    by_cases hj : j.val = 0
    · simp only [lo, hj, ↓reduceIte]
      exact (continuous_const.div (hlamcont j) (fun u => (hlampos j u).ne')).neg
    · simp only [lo, hj, ↓reduceIte]
      exact (G.room sign j).continuous_lower
  have hbaseEq (sign : Bool) (j : Fin m) (u : ℝ)
      (hu : G.commonStart < u) : max (1 + P.referenceLog j u) 1 = 1 + P.referenceLog j u := by
    apply max_eq_left
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hlog := G.reference_positive sign j j u hroom
    linarith
  have hlamEq (sign : Bool) (j : Fin m) (u : ℝ)
      (hu : G.commonStart < u) : lam j u = P.rate j u := by
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hlog := G.reference_positive sign j j u hroom
    have hrate := (G.real_rate_bounds sign j j u hroom).1
    have hdiv : 1 / G.constant < P.referenceLog j u / G.constant :=
      div_lt_div_of_pos_right hlog G.constant_positive
    dsimp [lam]
    exact max_eq_left (hdiv.le.trans hrate)
  have hwpos (j : Fin m) (u : ℝ) : 0 < w j u := by
    dsimp [w]
    exact div_pos one_pos (hdenpos j u)
  have hwle (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
      w j u ≤ (G.room sign j).sideWidth u := by
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    have hlog := G.reference_positive sign j j u hroom
    have hrate := (G.real_rate_bounds sign j j u hroom).1
    have hratePos := G.rates_positive sign j u hroom
    have hpow : (1 + P.referenceLog j u) ^ G.bufferPower ≤
        (1 + P.referenceLog j u) ^ bp :=
      pow_le_pow_right₀ (by linarith) hbp
    have hden : G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower ≤
        G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg G.constant_positive.le hratePos.le)
    have hrecip :
        1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ bp) ≤
          1 / (G.constant * P.rate j u * (1 + P.referenceLog j u) ^ G.bufferPower) :=
      one_div_le_one_div_of_le
        (mul_pos (mul_pos G.constant_positive hratePos) (pow_pos (by linarith) _)) hden
    dsimp [w]
    rw [hlamEq sign j u hu, hbaseEq sign j u hu]
    exact hrecip.trans (G.side_width_lower sign j u hroom)
  have hlolt (sign : Bool) (j : Fin m) (u : ℝ) (hu : G.commonStart < u) :
      lo sign j u < (G.room sign j).good u - (G.room sign j).collarWidth u := by
    have hroom : (G.room sign j).start < u := by rw [G.common_start]; exact hu
    by_cases hj : j.val = 0
    · have hc := (G.room sign j).collar_small u hroom
      have hgood : 0 < (G.room sign j).good u - (G.room sign j).collarWidth u := by
        linarith
      have hnegative : -(1 / lam j u) < 0 := neg_lt_zero.mpr (one_div_pos.mpr (hlampos j u))
      simpa [lo, hj] using hnegative.trans hgood
    · have hord := (G.room sign j).ordered u hroom
      simpa [lo, hj] using hord.1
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
    dsimp [w]
    rw [hlamEq sign j u hu, hbaseEq sign j u hu]
  have hentering : ∀ sign (j : Fin m) (hj : 0 < j.val) u, G.commonStart < u →
      (R sign j).lower u =
        (R sign ⟨j.val - 1, by omega⟩).good u -
          (R sign ⟨j.val - 1, by omega⟩).collarWidth u := by
    intro sign j hj u hu
    let p : Fin m := ⟨j.val - 1, by omega⟩
    rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
    rw [hl]
    have hjne : j.val ≠ 0 := by omega
    simp only [lo, if_neg hjne]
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
      simp [lo, show j.val ≠ 0 by omega]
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
      simp [lo, show n.val ≠ 0 by dsimp [n]; omega]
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
      simpa [lo, hj] using (neg_lt_zero.mpr (one_div_pos.mpr (hlampos j u)))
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
  obtain ⟨G', hroomEq, hcommon, hdetermination, hweight, hpower, hepsilon, hconstant,
      herror, hjet, hpolylog, hbuffer, hdefining⟩ :=
    AngularGeometry.exists_withRooms_local G R bp hbp hstart hgood hside hcollar hdom hsw hswl
      hentering henteringOverlap hfringeOverlap hroot hfirst
  refine ⟨G', hcommon, hdetermination, hweight, hpower, hepsilon, hconstant, herror,
    hjet, hpolylog, hbuffer, ?_, ?_, ?_, ?_, hdefining, ?_⟩
  · intro sign j
    constructor
    · rw [hroomEq]
      exact hgood sign j
    · rw [hroomEq]
      exact hdom sign j
  · intro sign j u hu
    have hRwidth := hR sign j
    rcases hRwidth with ⟨_, _, _, hs, hup, _, hw⟩
    constructor
    · rw [hroomEq, hup, hs, hw]
      exact min_le_right _ _
    · rw [hroomEq, hw, hconstant, hbuffer]
      dsimp [w]
      rw [hlamEq sign j u (by rw [← hcommon]; exact hu),
        hbaseEq sign j u (by rw [← hcommon]; exact hu)]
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
      -(1 / P.rate j u) = lo sign j u := by simp [lo, hj, hrate]
      _ ≤ (R sign j).lower u := by
        rcases hR sign j with ⟨_, hl, _, _, _, _, _⟩
        rw [hl]
        exact le_max_right _ _

  · intro sign j
    rw [hroomEq]
    exact hside sign j
  · intro sign j
    rw [hroomEq]
    exact hcollar sign j

/-- The buffered cut of an angular geometry with its source controls. -/
theorem AngularGeometry.exists_chartCut_with_source_controls {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = max G.bufferPower 6 ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j u, G'.commonStart < u →
        (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
        (G'.room sign j).sideWidth u ≤
          2 / (G'.constant * P.rate j u * (1 + P.referenceLog j u) ^ G'.bufferPower)) ∧
      (∀ sign (j : Fin m), j.val = 0 → ∀ u, G'.commonStart < u →
        -(1 / P.rate j u) ≤ (G'.room sign j).lower u) ∧
      (∀ sign j, (G'.room sign j).side = (G.room sign j).side) ∧
      G'.sideDefining = G.sideDefining := by
  obtain ⟨H, start, det, weight, power, angle, constant, error, jet, logPower, buffer,
    rooms, width, root, sides, defining, _⟩ := AngularGeometry.exists_chartCut_retainingCollars G
  exact ⟨H, start, det, weight, power, angle, constant, error, jet, logPower, buffer,
    rooms, width, root, sides, defining⟩

/-- The buffered cut of an angular geometry on the original good contours. -/
theorem AngularGeometry.exists_chartCut {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) :
    ∃ G' : AngularGeometry P,
      G'.commonStart = G.commonStart ∧ G'.determination = G.determination ∧
      G'.sideWeight = G.sideWeight ∧ G'.sidePower = G.sidePower ∧ G'.epsilon = G.epsilon ∧
      G'.constant = G.constant ∧ G'.error = G.error ∧ G'.jetOrder = G.jetOrder ∧
      G'.polylogPower = G.polylogPower ∧ G'.bufferPower = max G.bufferPower 6 ∧
      (∀ sign j, (G'.room sign j).good = (G.room sign j).good ∧
        (G'.room sign j).domain ⊆ (G.room sign j).domain) ∧
      (∀ sign j u, G'.commonStart < u →
        (G'.room sign j).upper u ≤ (G'.room sign j).side u + 2 * (G'.room sign j).sideWidth u ∧
        (G'.room sign j).sideWidth u ≤
          2 / (G'.constant * P.rate j u * (1 + P.referenceLog j u) ^ G'.bufferPower)) ∧
      ∀ sign (j : Fin m), j.val = 0 → ∀ u, G'.commonStart < u →
        -(1 / P.rate j u) ≤ (G'.room sign j).lower u := by
  obtain ⟨B, start, det, weight, power, angle, constant, error, jets, logPower, buffer, rooms, width, root, _, _⟩ :=
    AngularGeometry.exists_chartCut_with_source_controls G
  exact ⟨B, start, det, weight, power, angle, constant, error, jets, logPower, buffer, rooms, width, root⟩

#print axioms AngularGeometry.exists_chartCut_retainingCollars
#print axioms AngularGeometry.exists_chartCut_with_source_controls

end Hilbert16.OneRateLayers.PathSupply
