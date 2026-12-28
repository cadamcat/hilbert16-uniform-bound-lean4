import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.ClockValue
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledRegions
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.InnerMaximum
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.Pending.CoupledPieceGrowth
import Hilbert16.Separation.Pending.CoupledValueNearBand
import Hilbert16.Separation.Pending.InnerLastRegion
import Hilbert16.Separation.Pending.InnerRateApproximation
import Hilbert16.Separation.Pending.OppositeHeight
import Hilbert16.Separation.Pending.OuterCoupledGrowth
import Hilbert16.Separation.Pending.RootCoupledGrowth
/-!
# The last inner level

The conclusion at the last inner level `p - 1`, measured by the proxy `Ẑ_p`,
gives the coupled growth bound on the replaced inner bands, measured by the
coupled rate of index `p`. Above the good contour of band `p - 1` the coupled
function is the outer formula up to the join error; on the closed outer piece it
is the raw outer packet. Points of a central room on the other side of the
real ray are read through the other lateral determination.
Source: 03-separation.tex:276–277, 452–454, 478–481, 497.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- A point of the coupled domain on the negative side of its own lateral sign
lies in the coupled domain of the other sign: the central room of one side
does not reach beyond the other side's coupled domain. The constructed rooms
satisfy `lower ≥ -good / 4`; the geometry records the first-band bound
`-lower ≤ good` of the other side (`AngularGeometry.first_lower`).
Source: 03-separation.tex:276–277; 02-flags.tex:581–634. -/
theorem coupledDomain_opposite_of_neg_height {P : FreePath F} (geom : AngularGeometry P)
    (p : Fin m) {sign : Bool} {z : ℂ} (hz : z ∈ coupledDomain geom sign p)
    (hneg : signedHeight sign z < 0) :
    z ∈ coupledDomain geom (!sign) p :=
  coupledDomain_opposite_of_neg_height_of_lower geom p geom.first_lower hz hneg

/-- `log⁺` of a perturbation. -/
theorem logPlusNorm_add_le (x e : ℂ) :
    logPlusNorm (x + e) ≤ logPlusNorm x + Real.log (1 + ‖e‖) := by
  unfold logPlusNorm
  have h1 : 0 < max 1 ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)
  have h2 : 0 < 1 + ‖e‖ := by positivity
  rw [← Real.log_mul h1.ne' h2.ne']
  apply Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
  apply max_le
  · nlinarith [le_max_left 1 ‖x‖, norm_nonneg e]
  · calc ‖x + e‖ ≤ ‖x‖ + ‖e‖ := norm_add_le _ _
      _ ≤ max 1 ‖x‖ * (1 + ‖e‖) := by
          nlinarith [le_max_left 1 ‖x‖, le_max_right 1 ‖x‖, norm_nonneg e]

/-- The entering exceptional constant of the next index. -/
theorem enteringExceptional_eq_of_succ (P : FreePath F) {p q : Fin m}
    (hqp : q.val + 1 = p.val) : P.enteringExceptional p = P.exceptional q := by
  unfold FreePath.enteringExceptional
  rw [dif_pos (by omega)]
  congr 1
  exact Fin.ext (by simp only; omega)

/-- On the closed outer piece the coupled function is the raw outer packet and
the coupled rate is the outer scale. -/
theorem inner_last_outer_piece (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (i : ι) (sign : Bool) {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hC : z ∈ coupledClosedInterior (A.test i).geometry sign p p)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    logPlusNorm ((G.packet i sign).value z) ≤
        G.bounds.constant * ((G.packet i sign).rate p z).re +
          G.bounds.constant * (A.test i).path.enteringExceptional p ∧
      (SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re →
        logPlusNorm ((G.packet i sign).value z) ≤
          G.bounds.constant * ((G.packet i sign).rate p z).re) := by
  have hroom : z ∈ ((A.test i).geometry.room sign p).domain := hC.1
  have hlabel := Q.raw_labels sign p le_rfl
  have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
    ⟨hroom, (coupledClosedInterior_below_own_side (A.test i).geometry le_rfl hC hz).le⟩
  have hdom : z ∈ (E i).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ :=
    (G.bounds.coverage i z hwin).1 sign _ (Or.inl ⟨p, _, rfl, hlabel, hbelow⟩)
  have hv : (G.packet i sign).value z =
      ((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
    rw [((G.packet i sign).closed_interior_local p le_rfl z hC hz hwin).eq_of_nhds]
    exact rootGrowth_outer_formula_jet_nil (E i) sign p ell ((G.packet i sign).piece p le_rfl)
      ⟨hroom, hdom⟩
  have hr : (G.packet i sign).rate p z = ((A.test i).geometry.determination sign p).scale p z :=
    ((G.packet i sign).closed_rate_local p le_rfl p z le_rfl hC hz).eq_of_nhds
  rw [hv, hr]
  exact ⟨G.bounds.raw_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨⟨hbelow, hwin⟩, Or.inl ⟨p, _, rfl, hlabel, hbelow⟩⟩,
    fun hsafeCol => hsafeCol.growth sign p (prefixCoefficients ell p) [] Q.zeroth z hbelow rfl
      hwin (Or.inl ⟨p, _, rfl, hlabel, hbelow⟩)⟩

set_option maxHeartbeats 400000 in
/-- The last inner level gives the bound on the replaced inner bands of the
coupled domain, measured by the coupled rate of index `p`, with the safe-column
version on columns safe for the raw packets. Above the good contour of band
`p - 1` the coupled function is the outer child up to the join error.
Source: 03-separation.tex:276–277, 452–454, 478–481, 497. -/
theorem coupledInnerGrowth_within_of_last (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (hlast : innerNext p q hq = p) {S_g S_s : ℝ}
    (hgrowth : InnerLevelGrowthWithin G (Q.inner_proxies hp) q hq S_g)
    (hsafe : InnerLevelSafeWithin G (Q.inner_proxies hp) q hq S_s) :
    ∃ H : CoupledInnerGrowth G, H.backstep ≤ S_g + S_s + 1 := by
  set M := Q.inner_proxies hp with hMdef
  have hqp : q.val + 1 = p.val := by
    have := congrArg Fin.val hlast; simpa [innerNext] using this
  obtain ⟨K₁, s₁, H₁, hK₁, hs₁, hs₁le, hH₁, hg⟩ := hgrowth
  obtain ⟨K₂, s₂, H₂, hK₂, hs₂, hs₂le, hH₂, hs⟩ := hsafe
  obtain ⟨H₇, hH₇, hrate⟩ := inner_rate_approximation G Q hp q hq hlast
  -- the bounds' threshold and those of the three inner statements, read at the point
  let Hin : RateThreshold m :=
    ⟨G.bounds.threshold.comparisons ++ H₁.comparisons ++ H₂.comparisons ++ H₇.comparisons⟩
  set Kb := G.bounds.constant with hKbdef
  have hKb : 0 < Kb := G.bounds.constant_positive
  set Kp := G.bounds.constant + ∑ l, |ell l| with hKpdef
  have hKp : 0 ≤ Kp := by positivity
  set Lc := Real.log (1 + G.commonBound) with hLcdef
  have hLc : 0 ≤ Lc := Real.log_nonneg (by linarith [G.commonBound_positive])
  set K := 2 * K₁ + 2 * K₂ + 2 * Kp + Lc + Kb + 1 with hKdef
  have hK : 0 < K := by positivity
  set bstep := s₁ + s₂ + 1 with hbdef
  -- the bound at a point on the nonnegative side of its sign
  have hpoint : ∀ i sign z, (A.test i).workingAnchor - R.backstep + bstep ≤ z.re →
      z ∈ coupledDomain (A.test i).geometry sign p → 0 ≤ signedHeight sign z →
      Hin.Ready (A.test i).path z.re →
      logPlusNorm ((G.packet i sign).value z) ≤
          K * ((G.packet i sign).rate p z).re + K * (A.test i).path.enteringExceptional p ∧
        (SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re →
          logPlusNorm ((G.packet i sign).value z) ≤ K * ((G.packet i sign).rate p z).re) := by
    intro i sign z hre hz hnn hready
    set geom := (A.test i).geometry with hgeom
    have hcw : geom.commonStart = (A.test i).workingAnchor - R.backstep :=
      (A.test i).geometry_backstep
    have hstart : geom.commonStart < z.re := by linarith
    have hreadyG : G.bounds.threshold.Ready (A.test i).path z.re :=
      ready_of_subset (fun e he => by simp [Hin, he]) hready
    have hready₁ : H₁.Ready (A.test i).path z.re := ready_of_subset (fun e he => by simp [Hin, he]) hready
    have hready₂ : H₂.Ready (A.test i).path z.re := ready_of_subset (fun e he => by simp [Hin, he]) hready
    have hready₇ : H₇.Ready (A.test i).path z.re := ready_of_subset (fun e he => by simp [Hin, he]) hready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re := ⟨by linarith, hreadyG⟩
    have hDeq := enteringExceptional_eq_of_succ (A.test i).path hqp
    have hD : 0 ≤ (A.test i).path.enteringExceptional p := enteringExceptional_nonneg _ p
    have hval := fullCoupledValue_eqOn Q i sign hz
    have hlabel := Q.raw_labels sign p le_rfl
    rcases inner_last_region geom hqp hz hstart hnn with hA | ⟨hB1, hB2, hB3⟩ | hC
    · -- below the good contour of band `p - 1`
      have hW : z ∈ innerGoodDomain geom q := by
        refine ⟨hstart, ?_⟩
        intro sign'
        by_cases hs' : sign' = sign
        · subst hs'; exact hA
        · have hgood := ((geom.room sign' q).collar_small z.re
            (by rw [geom.common_start]; exact hstart)).1
          have hneg : signedHeight sign' z = -signedHeight sign z := by
            cases sign <;> cases sign' <;> simp_all [signedHeight, lateralSign]
          linarith
      have hcpos := (geom.room sign q).collar_positive z.re
        (by rw [geom.common_start]; exact hstart)
      obtain ⟨hR1, hR2, -⟩ := hrate i sign z hready₇ hz hnn (by linarith)
      have hZre : (M.scale i (innerNext p q hq) z).re ≤ ((G.packet i sign).rate p z).re + 1 / 2 := by
        rw [hlast]
        have := (abs_le.mp ((Complex.abs_re_le_norm _).trans hR2)).2
        simp only [Complex.sub_re] at this; linarith
      constructor
      · have h1 := hg i z hW (by linarith) hready₁
        rw [hval] at h1
        rw [hDeq]
        have : K₁ * (M.scale i (innerNext p q hq) z).re ≤
            K₁ * (((G.packet i sign).rate p z).re + 1 / 2) := by gcongr
        have hE := exceptional_nonneg (P := (A.test i).path) q
        nlinarith
      · intro hsafeCol
        have h1 := hs i z.re (by linarith) hready₂ hsafeCol z hW rfl
        rw [hval] at h1
        have : K₂ * (M.scale i (innerNext p q hq) z).re ≤
            K₂ * (((G.packet i sign).rate p z).re + 1 / 2) := by gcongr
        nlinarith
    · -- the upper half of the entering collar
      obtain ⟨hR1, -, hR3⟩ := hrate i sign z hready₇ hz hnn hB2
      have hR3' := hR3 hB3
      have hZre : ((geom.determination sign p).scale p z).re ≤
          ((G.packet i sign).rate p z).re + 1 := by
        have := (abs_le.mp ((Complex.abs_re_le_norm _).trans hR3')).2
        simp only [Complex.sub_re] at this; linarith
      have hnear := coupled_value_near_band G i sign p le_rfl hz hB3 hstart
        (fun h => absurd h (lt_irrefl p)) hwin
      have hside : signedHeight sign z ≤ (geom.room sign p).side z.re := by
        have hsu : geom.commonStart < z.re := hstart
        have h1 := ((geom.room sign q).ordered z.re (by rw [geom.common_start]; exact hsu)).2.1
        have h2 := (geom.room sign q).side_positive z.re (by rw [geom.common_start]; exact hsu)
        have hp1 : q.val + 1 < m := by omega
        have h3 := geom.contours_nested sign q hp1 z.re hsu
        have hpe : (⟨q.val + 1, hp1⟩ : Fin m) = p := Fin.ext hqp
        rw [hpe] at h3
        have h4 := ((geom.room sign p).ordered z.re (by rw [geom.common_start]; exact hsu)).2.1
        have h5 := (geom.room sign p).collar_positive z.re (by rw [geom.common_start]; exact hsu)
        have h6 := (geom.room sign p).side_positive z.re (by rw [geom.common_start]; exact hsu)
        linarith
      obtain ⟨hpg, hps⟩ := coupled_piece_growth G Q i sign p le_rfl hB3 hside
        (fun h => absurd h (lt_irrefl p)) hwin
      have hsplit : (G.packet i sign).value z = ((G.packet i sign).piece p le_rfl).jet [] z +
          ((G.packet i sign).value z - ((G.packet i sign).piece p le_rfl).jet [] z) := by ring
      have hlog := logPlusNorm_add_le (((G.packet i sign).piece p le_rfl).jet [] z)
        ((G.packet i sign).value z - ((G.packet i sign).piece p le_rfl).jet [] z)
      rw [← hsplit] at hlog
      have hLc' : Real.log (1 + ‖(G.packet i sign).value z -
          ((G.packet i sign).piece p le_rfl).jet [] z‖) ≤ Lc :=
        Real.log_le_log (by positivity) (by linarith)
      have hZ0 : 0 ≤ ((geom.determination sign p).scale p z).re := outer_scale_re_nonneg geom sign p hB3
      constructor
      · have : Kp * ((geom.determination sign p).scale p z).re ≤
            Kp * (((G.packet i sign).rate p z).re + 1) := by gcongr
        nlinarith
      · intro hsafeCol
        have h1 := hps hsafeCol
        have : Kp * ((geom.determination sign p).scale p z).re ≤
            Kp * (((G.packet i sign).rate p z).re + 1) := by gcongr
        nlinarith
    · -- the closed outer piece
      obtain ⟨h1, h2⟩ := inner_last_outer_piece G Q i sign hz hC hwin
      have hroom : z ∈ (geom.room sign p).domain := hC.1
      have hr : (G.packet i sign).rate p z = (geom.determination sign p).scale p z :=
        ((G.packet i sign).closed_rate_local p le_rfl p z le_rfl hC hz).eq_of_nhds
      have hZ0 : 0 ≤ ((G.packet i sign).rate p z).re := by
        rw [hr]; exact outer_scale_re_nonneg geom sign p hroom
      have hKbK : Kb ≤ K := by simp only [hKdef]; linarith
      refine ⟨h1.trans ?_, fun hsafeCol => (h2 hsafeCol).trans ?_⟩
      · gcongr
      · gcongr
  -- both signs
  have hboth : ∀ i sign z, (A.test i).workingAnchor - R.backstep + bstep ≤ z.re →
      z ∈ coupledDomain (A.test i).geometry sign p →
      Hin.Ready (A.test i).path z.re →
      logPlusNorm ((G.packet i sign).value z) ≤
          K * ((G.packet i sign).rate p z).re + K * (A.test i).path.enteringExceptional p ∧
        (SafeColumn (E i) G.bounds.threshold G.bounds.constant z.re →
          logPlusNorm ((G.packet i sign).value z) ≤ K * ((G.packet i sign).rate p z).re) := by
    intro i sign z hre hz hready
    by_cases hnn : 0 ≤ signedHeight sign z
    · exact hpoint i sign z hre hz hnn hready
    · push Not at hnn
      have hz' := coupledDomain_opposite_of_neg_height (A.test i).geometry p hz hnn
      have hflip : signedHeight (!sign) z = -signedHeight sign z := by
        cases sign <;> simp [signedHeight, lateralSign]
      have hnn' : 0 ≤ signedHeight (!sign) z := by rw [hflip]; linarith
      have hveq : (G.packet i sign).value z = (G.packet i (!sign)).value z := by
        cases sign
        · exact (Q.value_overlap i ⟨hz', hz⟩).symm
        · exact Q.value_overlap i ⟨hz, hz'⟩
      have hreq : (G.packet i sign).rate p z = (G.packet i (!sign)).rate p z := by
        cases sign
        · exact (Q.rate_overlap i p le_rfl ⟨hz', hz⟩).symm
        · exact Q.rate_overlap i p le_rfl ⟨hz, hz'⟩
      rw [hveq, hreq]
      exact hpoint i (!sign) z hre hz' hnn' hready
  refine ⟨{
    constant := K
    constant_positive := hK
    raw_constant_le := by simp only [hKdef]; linarith [hK₁, hK₂, hKp, hLc]
    backstep := bstep
    backstep_nonnegative := by positivity
    threshold := Hin
    threshold_expressions :=
      gate_append (gate_append (gate_append G.bounds.threshold_expressions hH₁) hH₂) hH₇
    source_ready := fun _ _ h => ready_of_subset (fun e he => by simp [Hin, he]) h
    growth := fun i sign z hre hz _ hready => (hboth i sign z hre hz hready).1
    safe_columns := ?_ }, ?_⟩
  intro i a ha _ hready
  have hcw := (A.test i).geometry_backstep
  obtain ⟨u, hu, hsafeCol⟩ := G.bounds.safe_columns i a
    (by have : 0 ≤ bstep := by positivity
        linarith) (fun u hu => ready_of_subset (fun e he => by simp [Hin, he]) (hready u hu))
  refine ⟨u, hu, hsafeCol, ?_⟩
  intro sign z hz hzu _ hready'
  have hre : (A.test i).workingAnchor - R.backstep + bstep ≤ z.re := by
    rw [hzu]; linarith [hu.1]
  exact (hboth i sign z hre hz hready').2 (hzu ▸ hsafeCol)
  change bstep ≤ S_g + S_s + 1
  linarith

/-- The last inner level gives the bound on the replaced inner bands (`coupledInnerGrowth_within_of_last` without the
bounds of the widths). Source: 03-separation.tex:276–277, 452–454, 478–481, 497. -/
theorem coupledInnerGrowth_of_last (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (hlast : innerNext p q hq = p)
    (hgrowth : InnerLevelGrowth G (Q.inner_proxies hp) q hq)
    (hsafe : InnerLevelSafe G (Q.inner_proxies hp) q hq) :
    Nonempty (CoupledInnerGrowth G) := by
  obtain ⟨S_g, hg⟩ := hgrowth.within
  obtain ⟨S_s, hs⟩ := hsafe.within
  obtain ⟨H, -⟩ := coupledInnerGrowth_within_of_last G Q hp q hq hlast hg hs
  exact ⟨H⟩

end Hilbert16.Separation
