import Hilbert16.CleanRoom.Calculus.TerminalGrowthGeometryClock
import Hilbert16.Separation.Pending.UniformOldJoinErrors
/-! # The common clock of inherited joins in a child coupling -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FirstLeafTargetFamilies Hilbert16.PackageProofs.TerminalIsolation
open Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

open private leaf_log_mul_pow_le from Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.EnteringExceptionalCollar

theorem leaf_adjacent_later_scale_bound_clockWithin {R : PacketRequest m n k b}
    (A : ControlledPacketTests F b R ℕ)
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (hm : 0 < m)
    {v : ℝ} (clock : ClockValuesAtMost B.threshold v)
    {η : ℝ} (hη : 0 < η) :
    ∃ H : RateThreshold m, Hilbert16.Separation.familyGate A H ∧ ClockValuesAtMost H v ∧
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
  obtain ⟨D, hD, hmult⟩ := Hilbert16.PackageProofs.TerminalIsolation.InnerProxies.Construction.exists_band_difference_multiplier F
  let cabs : ℝ := B.joinPrecision / 8
  have hcabs : 0 < cabs := div_pos B.joinPrecision_positive (by norm_num)
  obtain ⟨Tcost, hTcost1, hTcost⟩ :=
    Hilbert16.Separation.exists_exp_half_le_scaled_exp_div_of_polylog A.commonBound cabs
      A.polylogBound A.commonBound_positive hcabs
  obtain ⟨Tlin, hTlin1, hTlin⟩ :=
    Hilbert16.Separation.exists_exp_div_pow_ge_affine 1 1 (2 * D) 0 0 one_pos one_pos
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
  have hgate : Hilbert16.Separation.familyGate A H := by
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
  refine ⟨H, hgate, ?_, ?_⟩
  · intro e he anchor
    change e ∈ B.threshold.comparisons ++ (gaps ++ logs) at he
    rcases List.mem_append.mp he with mine | rest
    · exact clock e mine anchor
    · rcases List.mem_append.mp rest with gap | log
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp gap
        cases anchor
      · rcases List.mem_append.mp log with levels | last
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp levels
          cases anchor
        · rw [List.mem_singleton] at last
          subst e
          cases anchor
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
    (Hilbert16.Separation.collar_inward_next G hj hz).1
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

set_option maxHeartbeats 1000000 in
theorem leaf_entering_exceptional_on_collar_clockFree
    {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {η : ℝ} (hη : 0 < η) :
    ∃ H : RateThreshold m, Hilbert16.Separation.familyGate A H ∧ H.ClockFree ∧
      ∀ p (hp : p.val + 1 < m) i u, H.Ready (A.test i).path u →
        ∀ sign (z : ℂ), z ∈ ((A.test i).geometry.room sign p).collar → z.re = u →
          (A.test i).path.enteringExceptional ⟨p.val + 1, hp⟩ ≤
            η * (A.test i).path.joinCost p u := by
  let c : ℝ := max 1 A.commonBound
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  let N : ℕ := A.polylogBound
  let C0 : ℝ := 2 * Real.log c + |A.startFloor| + c
  have hC0pos : 0 < C0 := by
    have hlog : 0 ≤ 2 * Real.log c := mul_nonneg (by norm_num) (Real.log_nonneg hc1)
    have hfloor : 0 ≤ |A.startFloor| := abs_nonneg _
    linarith
  obtain ⟨Tlin, hTlin⟩ := eventually_atTop.1
    ((isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (div_pos (half_pos hη) (by positivity : (0 : ℝ) < (N : ℝ) + 1)))
  obtain ⟨Tconst, hTconst⟩ := eventually_atTop.1
    ((isLittleO_pow_exp_pos_mul_atTop 0 (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (div_pos (half_pos hη) hC0pos))
  obtain ⟨T₁, hT₁, hExpHalf⟩ :=
    Hilbert16.Separation.exists_exp_half_le_scaled_exp_div_of_polylog A.commonBound (1 : ℝ)
      A.polylogBound A.commonBound_positive one_pos
  let T₀ : ℝ := max (max Tlin Tconst) (max T₁ 1)
  let logLevels : List (RateExpression m × ℝ) :=
    (Finset.univ.toList.map fun p : Fin m => (.logarithm p, T₀))
  let H : RateThreshold m := ⟨logLevels⟩
  have hgate : Hilbert16.Separation.familyGate A H := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (show e ∈ logLevels from he)
    obtain ⟨t, ht, hte⟩ := A.logarithm_comparisons p
    exact ⟨t, ht, hte.symm⟩
  have free : H.ClockFree := by
    intro e he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp (show e ∈ logLevels from he)
    trivial
  refine ⟨H, hgate, free, ?_⟩
  intro p hp i u hH sign z hz hre
  let T := A.test i
  let G := T.geometry
  let P := T.path
  let next : Fin m := ⟨p.val + 1, hp⟩
  let Dent : ℝ := P.enteringExceptional next
  let f : ℝ := P.referenceLog p u
  let J : ℝ := P.joinCost p u
  have hfge : T₀ ≤ f := by
    have hmem : (.logarithm p, T₀) ∈ H.comparisons := by
      change (.logarithm p, T₀) ∈ logLevels
      exact List.mem_map.mpr ⟨p, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
    have h := hH (.logarithm p, T₀) hmem
    simpa [RateExpression.eval, f] using h
  have hflin : Tlin ≤ f := ((le_max_left Tlin Tconst).trans (le_max_left _ _)).trans hfge
  have hfconst : Tconst ≤ f := ((le_max_right Tlin Tconst).trans (le_max_left _ _)).trans hfge
  have hfhalf : T₁ ≤ f := ((le_max_left T₁ 1).trans (le_max_right _ _)).trans hfge
  have hfOne : 1 ≤ f := ((le_max_right T₁ 1).trans (le_max_right _ _)).trans hfge
  have hfpos : 0 < f := zero_lt_one.trans_le hfOne
  have hstartp : (G.room sign p).start < u := by
    rw [← hre]
    exact hz.1.1
  have hratepos : 0 < P.rate p u := G.rates_positive sign p u hstartp
  have hrateupper : P.rate p u ≤
      A.commonBound * f * (1 + Real.log f) ^ A.polylogBound := by
    have hGconst : G.constant ≤ c := (A.geometry_bound i).trans (le_max_right _ _)
    have hGpoly : G.polylogPower ≤ N := A.polylog_bound i
    have hbase : 1 ≤ 1 + Real.log f := by linarith [Real.log_nonneg hfOne]
    have hpow : (1 + Real.log f) ^ G.polylogPower ≤
        (1 + Real.log f) ^ N := pow_le_pow_right₀ hbase hGpoly
    calc
      P.rate p u ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower :=
        (G.real_rate_bounds sign p p u hstartp).2
      _ ≤ A.commonBound * f * (1 + Real.log f) ^ G.polylogPower := by
        have hcf : G.constant * f ≤ A.commonBound * f :=
          mul_le_mul_of_nonneg_right (A.geometry_bound i) hfpos.le
        exact mul_le_mul_of_nonneg_right hcf (pow_nonneg (by linarith) _)
      _ ≤ A.commonBound * f * (1 + Real.log f) ^ N := by
        exact mul_le_mul_of_nonneg_left hpow
          (mul_nonneg A.commonBound_positive.le hfpos.le)
  have hrateupperC : P.rate p u ≤
      c * f * (1 + Real.log f) ^ N := by
    have hGconst : G.constant ≤ c := (A.geometry_bound i).trans (le_max_right 1 _)
    have hGpoly : G.polylogPower ≤ N := A.polylog_bound i
    have hbaseC : 1 ≤ 1 + Real.log f := by linarith [Real.log_nonneg hfOne]
    have hpowC : (1 + Real.log f) ^ G.polylogPower ≤
        (1 + Real.log f) ^ N := pow_le_pow_right₀ hbaseC hGpoly
    calc
      P.rate p u ≤ G.constant * f * (1 + Real.log f) ^ G.polylogPower :=
        (G.real_rate_bounds sign p p u hstartp).2
      _ ≤ c * f * (1 + Real.log f) ^ G.polylogPower := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hGconst hfpos.le)
          (pow_nonneg (by linarith [Real.log_nonneg hfOne]) _)
      _ ≤ c * f * (1 + Real.log f) ^ N :=
        mul_le_mul_of_nonneg_left hpowC (mul_nonneg hc0.le hfpos.le)
  have hExp : Real.exp (f / 2) ≤ J := by
    have h := hExpHalf f (P.rate p u) hfhalf hratepos hrateupper
    calc
      Real.exp (f / 2) ≤ 1 * (Real.exp f / P.rate p u) := h
      _ = Real.exp f / P.rate p u := by rw [one_mul]
      _ = P.scale p u / P.rate p u := by simp [FreePath.scale, f]
      _ = J := by simp [J, FreePath.joinCost]
  have hin := Hilbert16.Separation.collar_inward_next G hp hz
  have hstartNext : (G.room sign next).start < u := by
    rw [← hre]
    exact hin.1.1
  have hnextpos : 0 < next.val := Nat.succ_pos _
  have hDentAff : Dent ≤ C0 + ((N : ℝ) + 1) * f := by
    by_cases hD : Dent ≤ G.constant
    · have hDc : Dent ≤ c := hD.trans ((A.geometry_bound i).trans (le_max_right 1 _))
      have hcC0 : c ≤ C0 := by
        have hlog : 0 ≤ 2 * Real.log c := mul_nonneg (by norm_num) (Real.log_nonneg hc1)
        have hfloor : 0 ≤ |A.startFloor| := abs_nonneg _
        linarith
      have hC0 : C0 ≤ C0 + ((N : ℝ) + 1) * f := by
        have hlinear : 0 ≤ ((N : ℝ) + 1) * f := by positivity
        linarith
      exact (hDc.trans hcC0).trans hC0
    · have hlarge : G.constant < Dent := lt_of_not_ge hD
      have hspeed := G.exceptional_large_speed sign next hnextpos u hstartNext hlarge
      have hfloor := A.start_floor i sign next hnextpos
      have hpred : (⟨next.val - 1, by omega⟩ : Fin m) = p := Fin.ext (by simp [next])
      rw [hpred] at hspeed
      have hspeedMul : Real.exp Dent * Real.exp (u - P.anchor) ≤ G.constant * P.rate p u := by
        have h := (div_le_iff₀ G.constant_positive).mp hspeed
        calc
          Real.exp Dent * Real.exp (u - P.anchor) ≤ P.rate p u * G.constant := h
          _ = G.constant * P.rate p u := mul_comm _ _
      have hexpFloor : Real.exp (-A.startFloor) ≤ Real.exp (u - P.anchor) :=
        Real.exp_le_exp.mpr (by linarith)
      have hstep1 : Real.exp Dent * Real.exp (-A.startFloor) ≤ G.constant * P.rate p u :=
        (mul_le_mul_of_nonneg_left hexpFloor (Real.exp_pos _).le).trans hspeedMul
      have hstep2 : Real.exp Dent ≤ G.constant * Real.exp A.startFloor * P.rate p u := by
        have heq : Real.exp Dent * Real.exp (-A.startFloor) * Real.exp A.startFloor =
            Real.exp Dent := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        calc
          Real.exp Dent = Real.exp Dent * Real.exp (-A.startFloor) * Real.exp A.startFloor := heq.symm
          _ ≤ (G.constant * P.rate p u) * Real.exp A.startFloor :=
            mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
          _ = G.constant * Real.exp A.startFloor * P.rate p u := by ring
      have hGc : G.constant ≤ c := (A.geometry_bound i).trans (le_max_right 1 _)
      have hstep3 : Real.exp Dent ≤
          c * Real.exp A.startFloor * (c * f * (1 + Real.log f) ^ N) := by
        calc
          Real.exp Dent ≤ G.constant * Real.exp A.startFloor * P.rate p u := hstep2
          _ ≤ c * Real.exp A.startFloor * P.rate p u :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hGc (Real.exp_pos _).le) hratepos.le
          _ ≤ c * Real.exp A.startFloor * (c * f * (1 + Real.log f) ^ N) :=
            mul_le_mul_of_nonneg_left hrateupperC
              (mul_nonneg hc0.le (Real.exp_pos _).le)
      have hprod : c * Real.exp A.startFloor * (c * f * (1 + Real.log f) ^ N) =
          Real.exp A.startFloor * (c ^ 2 * f * (1 + Real.log f) ^ N) := by ring
      rw [hprod] at hstep3
      have hlogDent : Dent ≤
          Real.log (Real.exp A.startFloor * (c ^ 2 * f * (1 + Real.log f) ^ N)) := by
        rw [← Real.log_exp Dent]
        exact Real.log_le_log (Real.exp_pos _) hstep3
      have hinnerpos : 0 < c ^ 2 * f * (1 + Real.log f) ^ N := by
        exact mul_pos (mul_pos (pow_pos hc0 2) hfpos)
          (pow_pos (by linarith [Real.log_nonneg hfOne]) _)
      have hsplit :
          Real.log (Real.exp A.startFloor * (c ^ 2 * f * (1 + Real.log f) ^ N)) =
            A.startFloor + Real.log (c ^ 2 * f * (1 + Real.log f) ^ N) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hinnerpos.ne', Real.log_exp]
      rw [hsplit] at hlogDent
      have hpoly := leaf_log_mul_pow_le hc0 hfOne (N := N)
      have hfloorAbs : A.startFloor ≤ |A.startFloor| := le_abs_self _
      calc
        Dent ≤ A.startFloor + Real.log (c ^ 2 * f * (1 + Real.log f) ^ N) := hlogDent
        _ ≤ |A.startFloor| + (2 * Real.log c + ((N : ℝ) + 1) * f) :=
          add_le_add hfloorAbs hpoly
        _ ≤ C0 + ((N : ℝ) + 1) * f := by
          dsimp [C0]
          have hcNonneg : 0 ≤ c := hc0.le
          linarith
  have hconst : C0 ≤ (η / 2) * Real.exp (f / 2) := by
    have h := hTconst f hfconst
    rw [pow_zero, Real.norm_eq_abs, abs_one, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h
    have heq : η / 2 / C0 * Real.exp (1 / 2 * f) =
        ((η / 2) * Real.exp (f / 2)) / C0 := by
      have hhalf : 1 / 2 * f = f / 2 := by ring
      rw [hhalf]
      field_simp
    rw [heq] at h
    have hle := (le_div_iff₀ hC0pos).mp h
    calc
      C0 = 1 * C0 := (one_mul C0).symm
      _ ≤ (η / 2) * Real.exp (f / 2) := hle
  have hlin : ((N : ℝ) + 1) * f ≤ (η / 2) * Real.exp (f / 2) := by
    have h := hTlin f hflin
    rw [pow_one, Real.norm_eq_abs, abs_of_pos hfpos, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at h
    have hNpos : 0 < (N : ℝ) + 1 := by positivity
    have heq : η / 2 / ((N : ℝ) + 1) * Real.exp (1 / 2 * f) =
        ((η / 2) * Real.exp (f / 2)) / ((N : ℝ) + 1) := by
      have hhalf : 1 / 2 * f = f / 2 := by ring
      rw [hhalf]
      field_simp
    rw [heq] at h
    have hle := (le_div_iff₀ hNpos).mp h
    calc
      ((N : ℝ) + 1) * f = f * ((N : ℝ) + 1) := mul_comm _ _
      _ ≤ (η / 2) * Real.exp (f / 2) := hle
  have hDentExp : Dent ≤ η * Real.exp (f / 2) := by
    calc
      Dent ≤ C0 + ((N : ℝ) + 1) * f := hDentAff
      _ ≤ (η / 2) * Real.exp (f / 2) + (η / 2) * Real.exp (f / 2) := add_le_add hconst hlin
      _ = η * Real.exp (f / 2) := by ring
  have hDentJoin : Dent ≤ η * J := by
    calc Dent ≤ η * Real.exp (f / 2) := hDentExp
      _ ≤ η * J := mul_le_mul_of_nonneg_left hExp hη.le
  simpa [Dent, J] using hDentJoin

section Uniform

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

end Uniform

end Hilbert16.CleanRoom
