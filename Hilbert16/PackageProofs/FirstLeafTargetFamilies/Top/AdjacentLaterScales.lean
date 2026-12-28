import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.AdjacentScaleUpper
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.BandComparisons
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.CutoffEnvelope
import Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.CutoffFringe
import Hilbert16.PackageProofs.TerminalIsolation.Thresholds
import Hilbert16.Separation.JoinEnvelope
/-!
# Uniform adjacent later scales on old collars

One numerical threshold controls every later real phase and every
adjacent background difference throughout the selected family.
Source: 03-separation.tex:270–294,1065–1116,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

theorem leaf_adjacent_later_scale_bound {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (hm : 0 < m)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : RateThreshold m, familyGate A H ∧
      ∀ j (hj : j.val + 1 < m) q sign (z : ℂ),
        z ∈ ((A.test q).geometry.room sign j).collar →
        H.Ready (A.test q).path z.re →
        (A.test q).geometry.error.value z.re ≤ η ∧
        ∀ l : Fin m, (⟨j.val + 1, hj⟩ : Fin m) ≤ l →
          0 ≤ (((A.test q).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z).re ∧
          (((A.test q).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z).re ≤
            2 * η * (A.test q).path.joinCost j z.re ∧
          ‖((A.test q).geometry.determination sign j).scale l z -
            ((A.test q).geometry.determination sign ⟨j.val + 1, hj⟩).scale l z‖ ≤
            B.constant * Real.exp (-B.joinPrecision / 2 *
              (A.test q).path.joinCost j z.re) := by
  let δ : ℝ := min η 1
  have hδ : 0 < δ := lt_min hη one_pos
  have hδ_eta : δ ≤ η := min_le_left _ _
  have hδ_one : δ ≤ 1 := min_le_right _ _
  obtain ⟨D, hD, hmult⟩ := exists_band_difference_multiplier F
  let cabs : ℝ := B.joinPrecision / 8
  have hcabs : 0 < cabs := div_pos B.joinPrecision_positive (by norm_num)
  obtain ⟨Tcost, hTcost1, hTcost⟩ :=
    Hilbert16.Separation.exists_exp_half_le_scaled_exp_div_of_polylog A.commonBound cabs
      A.polylogBound A.commonBound_positive hcabs
  obtain ⟨Tlin, hTlin1, hTlin⟩ :=
    exists_exp_div_pow_ge_affine 1 1 (2 * D) 0 0 one_pos one_pos
  let X : ℝ := max 1 (cabs * B.constant / δ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hXone : 1 ≤ X := le_max_left _ _
  let T₀ : ℝ := max (max (2 * Tlin) Tcost)
    (max (2 * Real.log X) 1)
  have hT₀lin : 2 * Tlin ≤ T₀ := by
    dsimp [T₀]
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hT₀cost : Tcost ≤ T₀ := by
    dsimp [T₀]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hT₀size : 2 * Real.log X ≤ T₀ := by
    dsimp [T₀]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hT₀one : 1 ≤ T₀ := by
    dsimp [T₀]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have herrEv : ∀ᶠ u : ℝ in atTop, A.geometry_error.value u < δ :=
    A.geometry_error.tends_zero.eventually (Iio_mem_nhds hδ)
  obtain ⟨U, hU⟩ := eventually_atTop.1 herrEv
  have hm : 0 < m := by omega
  let last : Fin m := ⟨m - 1, by omega⟩
  let gaps : List (RateExpression m × ℝ) :=
    ((Finset.univ.filter fun pair : Fin m × Fin m => pair.1 < pair.2).toList.map
      fun pair => ((.add (.logarithm pair.1)
        (.mul (.constant (-1)) (.logarithm pair.2))), 0))
  let logLevels : List (RateExpression m × ℝ) :=
    Finset.univ.toList.map fun r : Fin m => (.logarithm r, T₀)
  let logs : List (RateExpression m × ℝ) :=
    logLevels ++ [(.logarithm last, Real.exp U)]
  let H : RateThreshold m := ⟨B.threshold.comparisons ++ (gaps ++ logs)⟩
  have hgapmem (i k : Fin m) (hik : i < k) :
      ((.add (.logarithm i) (.mul (.constant (-1)) (.logarithm k))), 0) ∈ gaps := by
    apply List.mem_map.mpr
    refine ⟨(i, k), Finset.mem_toList.mpr ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
  have hloglastmem : (.logarithm last, Real.exp U) ∈ H.comparisons := by
    change (.logarithm last, Real.exp U) ∈ B.threshold.comparisons ++ (gaps ++ logs)
    exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (by simp [logs])))
  have hgate : familyGate A H := by
    intro e he
    change e ∈ B.threshold.comparisons ++ (gaps ++ logs) at he
    rcases List.mem_append.mp he with heB | heRest
    · exact B.threshold_expressions e heB
    · rcases List.mem_append.mp heRest with heGap | heLogs
      · obtain ⟨pair, hp, rfl⟩ := List.mem_map.mp heGap
        have hp' : pair ∈ Finset.univ.filter (fun t : Fin m × Fin m => t.1 < t.2) :=
          Finset.mem_toList.mp hp
        have hlt := (Finset.mem_filter.mp hp').2
        obtain ⟨t, ht, hte⟩ := A.gap_comparisons pair.1 pair.2 hlt
        exact ⟨t, ht, hte.symm⟩
      · rcases List.mem_append.mp heLogs with hlevels | htail
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hlevels
          obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons r
          exact ⟨t, ht, hte.symm⟩
        · have heq : e = (.logarithm last, Real.exp U) := by
            simpa [logs, List.mem_singleton] using htail
          subst e
          obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons last
          exact ⟨t, ht, hte.symm⟩
  refine ⟨H, ⟨hgate, ?_⟩⟩
  intro j hj q sign z hz hready
  let next : Fin m := ⟨j.val + 1, hj⟩
  have hlogjmem : (.logarithm j, T₀) ∈ H.comparisons := by
    change (.logarithm j, T₀) ∈ B.threshold.comparisons ++ (gaps ++ logs)
    exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map.mpr
        ⟨j, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)))
  let T := A.test q
  let G := T.geometry
  let P := T.path
  let J := P.joinCost j z.re
  let f := P.referenceLog j z.re
  have hreadyB : B.threshold.Ready P z.re := by
    intro e he
    exact hready e (List.mem_append_left _ he)
  have hstart : P.start < z.re := by
    calc
      P.start ≤ G.commonStart := G.path_start
      _ = (G.room sign j).start := (G.common_start sign j).symm
      _ < z.re := hz.1.1
  have hlast : P.smallestNode = last := by
    apply Fin.ext
    have hs := P.smallest_last
    dsimp [last]
    omega
  have hloglast : P.referenceLog last z.re = Real.exp z.re := by
    rw [← hlast]
    exact P.smallest_log z.re hstart
  have hUready : U ≤ z.re := by
    have h := hready (.logarithm last, Real.exp U) hloglastmem
    rw [RateExpression.eval, hloglast] at h
    exact Real.exp_le_exp.mp h
  have herror : G.error.value z.re ≤ δ := by
    exact (A.geometry_error_bound q z.re ((A.test q).cut_le_re_of_mem_room hz.1)).trans (hU z.re hUready).le
  have herror_one : G.error.value z.re ≤ 1 := herror.trans hδ_one
  have hroomstart : (G.room sign j).start < z.re := hz.1.1
  have hrate : 0 < P.rate j z.re := G.rates_positive sign j z.re hroomstart
  have hJnonneg : 0 ≤ J := by
    dsimp [J, FreePath.joinCost, FreePath.scale]
    exact div_nonneg (Real.exp_pos _).le hrate.le
  have hfj : T₀ ≤ f := by
    have h := hready (.logarithm j, T₀) hlogjmem
    simpa [RateExpression.eval, f] using h
  have hf_one : 1 ≤ f := hT₀one.trans hfj
  have hf_pos : 0 < f := zero_lt_one.trans_le hf_one
  have hgeom_const : G.constant ≤ A.commonBound := A.geometry_bound q
  have hpoly : G.polylogPower ≤ A.polylogBound := A.polylog_bound q
  have hpowbase : 1 ≤ 1 + Real.log f := by
    linarith [Real.log_nonneg hf_one]
  have hpow : (1 + Real.log f) ^ G.polylogPower ≤
      (1 + Real.log f) ^ A.polylogBound := pow_le_pow_right₀ hpowbase hpoly
  have hrateupper : P.rate j z.re ≤
      A.commonBound * f * (1 + Real.log f) ^ A.polylogBound := by
    calc
      P.rate j z.re ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower :=
        (G.real_rate_bounds sign j j z.re hroomstart).2
      _ ≤ A.commonBound * f * (1 + Real.log f) ^ G.polylogPower := by
        have hcf := mul_le_mul_of_nonneg_right hgeom_const hf_pos.le
        exact mul_le_mul_of_nonneg_right hcf (pow_nonneg (by linarith [Real.log_nonneg hf_one]) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow
        (mul_nonneg A.commonBound_positive.le hf_pos.le)
  have hExpHalf : Real.exp (f / 2) ≤ cabs * J := by
    have h := hTcost f (P.rate j z.re) (hT₀cost.trans hfj) hrate hrateupper
    simpa [J, f, FreePath.joinCost, FreePath.scale] using h
  have hXbound : cabs * B.constant / δ ≤ X := le_max_right _ _
  have hlogX : Real.log X ≤ f / 2 := by
    dsimp [T₀] at hfj
    have hsize : 2 * Real.log X ≤ f := le_trans hT₀size hfj
    linarith
  have hexpX : X ≤ Real.exp (f / 2) := by
    rw [← Real.exp_log hXpos]
    exact Real.exp_le_exp.mpr hlogX
  have hJlarge : B.constant / δ ≤ J := by
    have hmul : cabs * (B.constant / δ) ≤ cabs * J := by
      calc
        cabs * (B.constant / δ) = cabs * B.constant / δ := by ring
        _ ≤ X := hXbound
        _ ≤ Real.exp (f / 2) := hexpX
        _ ≤ cabs * J := hExpHalf
    exact le_of_mul_le_mul_left hmul hcabs
  have hTlinear : D * f ≤ Real.exp (f / 2) := by
    have h := hTlin (f / 2) (by have := hT₀lin.trans hfj; linarith)
    norm_num at h
    nlinarith
  have hDcost : D * f ≤ B.joinPrecision / 8 * J := by
    calc
      D * f ≤ Real.exp (f / 2) := hTlinear
      _ ≤ cabs * J := hExpHalf
      _ = B.joinPrecision / 8 * J := by rfl
  have horder : Antitone (fun r : Fin m => P.referenceLog r z.re) := by
    intro r s hrs
    rcases lt_or_eq_of_le hrs with hlt | heq
    · have hmem :
          ((.add (.logarithm r) (.mul (.constant (-1)) (.logarithm s))), 0) ∈ H.comparisons := by
        change _ ∈ B.threshold.comparisons ++ (gaps ++ logs)
        exact List.mem_append_right _ (List.mem_append_left _ (hgapmem r s hlt))
      have hgap := hready _ hmem
      dsimp [RateExpression.eval] at hgap
      linarith
    · rw [heq]
  have hdiff_exp (r : Fin m) (hr : next ≤ r) :
      D * P.referenceLog r z.re - B.joinPrecision * J ≤
        -(B.joinPrecision / 2) * J := by
    have hjnext : j ≤ next := by
      apply Fin.le_iff_val_le_val.mpr
      dsimp [next]
      exact Nat.le_succ _
    have hfr : P.referenceLog r z.re ≤ f := horder (hjnext.trans hr)
    have hDfr : D * P.referenceLog r z.re ≤ D * f :=
      mul_le_mul_of_nonneg_left hfr hD.le
    nlinarith
  have hnextDomain : z ∈ (G.room sign next).domain :=
    (collar_inward_next G hj hz).1
  have hnextUpper (r : Fin m) (hr : next ≤ r) :
      ‖(G.determination sign j).scale r z - (G.determination sign next).scale r z‖ ≤
        B.constant * Real.exp (-(B.joinPrecision / 2) * J) := by
    have hbackground (l : Fin m) (_hl : r ≤ l) :
        ‖(G.determination sign j).background z l -
          (G.determination sign next).background z l‖ ≤
          B.constant * Real.exp (-B.joinPrecision * J) := by
      have h := B.background_join q sign j hj l z hz hreadyB
      rw [(E q).background_identity sign j l z hz.1,
        (E q).background_identity sign next l z hnextDomain] at h
      simpa [J] using h
    have hjnext : j ≤ next := by
      apply Fin.le_iff_val_le_val.mpr
      dsimp [next]
      exact Nat.le_succ _
    have hjr : j ≤ r := hjnext.trans hr
    obtain ⟨hlog, hscale⟩ := hmult P G sign sign j next r r r z
      (B.constant * Real.exp (-B.joinPrecision * J)) hz.1 hnextDomain
      hjr hr
      (by change r.val ≤ r.val + 1; omega) le_rfl horder herror_one
      (mul_nonneg B.constant_positive.le (Real.exp_pos _).le) hbackground
    have hsc := hscale le_rfl
    have hExp : Real.exp (D * P.referenceLog r z.re) *
        (B.constant * Real.exp (-B.joinPrecision * J)) =
        B.constant * Real.exp (D * P.referenceLog r z.re - B.joinPrecision * J) := by
      rw [sub_eq_add_neg, Real.exp_add, neg_mul]
      ring
    calc
      _ ≤ Real.exp (D * P.referenceLog r z.re) *
            (B.constant * Real.exp (-B.joinPrecision * J)) := hsc
      _ = B.constant * Real.exp (D * P.referenceLog r z.re - B.joinPrecision * J) := hExp
      _ ≤ B.constant * Real.exp (-(B.joinPrecision / 2) * J) := by
        apply mul_le_mul_of_nonneg_left _ B.constant_positive.le
        apply Real.exp_le_exp.mpr
        have h := hdiff_exp r hr
        nlinarith
  have hscaleBase (r : Fin m) (hr : next ≤ r) :
      |((G.determination sign j).scale r z).re| ≤ δ * J := by
    have hjnext : j < next := by
      change j.val < j.val + 1
      exact Nat.lt_succ_self _
    have h := G.later_join_cost sign j r z (hjnext.trans_le hr) hz
    exact h.trans (mul_le_mul_of_nonneg_right herror (by exact hJnonneg))
  have hscaleNextNonneg (r : Fin m) (hr : next ≤ r) :
      0 ≤ ((G.determination sign next).scale r z).re := by
    have hbuffer := G.retained_buffer sign next r z hr hnextDomain
    have hpos := G.reference_positive sign next r z.re hnextDomain.1
    have hbase : 0 < 1 + P.referenceLog r z.re := by linarith
    have hden : 0 < (1 + P.referenceLog r z.re) ^ G.bufferPower := by positivity
    have hfloor : 0 ≤ P.scale r z.re /
        (1 + P.referenceLog r z.re) ^ G.bufferPower :=
      div_nonneg (Real.exp_pos _).le hden.le
    exact hfloor.trans hbuffer
  refine ⟨herror.trans hδ_eta, ?_⟩
  intro l hnextl
  have hdiff := hnextUpper l hnextl
  have hupper := leaf_adjacent_scale_upper (c := B.joinPrecision / 2)
    hδ hδ_eta hJnonneg B.constant_positive.le
    (div_nonneg B.joinPrecision_positive.le (by norm_num)) hJlarge
    (hscaleBase l hnextl) hdiff
  have hcoeff : -(B.joinPrecision / 2) = -B.joinPrecision / 2 := by ring
  rw [hcoeff] at hdiff
  exact ⟨hscaleNextNonneg l hnextl, hupper, hdiff⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
