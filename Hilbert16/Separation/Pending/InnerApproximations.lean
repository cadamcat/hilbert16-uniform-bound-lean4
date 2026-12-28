import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BackgroundSensitivity
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.Pending.InnerFullGlue
import Hilbert16.Separation.Pending.InnerLateralGlue
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.RootNarrowing
import Hilbert16.Separation.SecondaryCosine
/-!
# The level-`q` gluing against each band determination

On a band piece below the top of the collar of band `q`, the glued scale of
index `l ∈ {q, q + 1}` (glued at level `l`) and the glued logarithm of index
`q` (glued at level `q`) are within a common vanishing error of the
determination of that band: away from collars they are that determination,
and on a collar the two adjacent determinations differ by the join error.
Source: 03-separation.tex:321–433 (in particular 412), 450–472.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Join costs dominate the exponential of half the reference logarithm, for
base controls. -/
private theorem exists_inner_joinCost_reference (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) {c : ℝ} (hc : 0 < c) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp ((A.test i).path.referenceLog j u / 2) ≤ c * (A.test i).path.joinCost j u := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    A.commonBound c I.polylogPower A.commonBound_positive hc
  let far := enlargeCoupledFarThreshold I.far T
  refine ⟨far, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i j u hready hstart
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
  have hfT := raiseComparisonThreshold_level hready he
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog j u at hfT
  have hroom := far.room_ready i u hstart hready true j
  have hrate := ((A.test i).geometry.real_rate_bounds true j j u hroom).2
  have hfpos : 0 < (A.test i).path.referenceLog j u := zero_lt_one.trans_le (hT1.trans hfT)
  have hlog := Real.log_nonneg (hT1.trans hfT)
  have hpow := pow_le_pow_right₀
    (show 1 ≤ 1 + Real.log ((A.test i).path.referenceLog j u) by linarith) (I.polylog_bound i)
  have hrate' : (A.test i).path.rate j u ≤ A.commonBound * (A.test i).path.referenceLog j u *
      (1 + Real.log ((A.test i).path.referenceLog j u)) ^ I.polylogPower := by
    calc
      _ ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^
            (A.test i).geometry.polylogPower := hrate
      _ ≤ A.commonBound * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^
            (A.test i).geometry.polylogPower :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (A.geometry_bound i) hfpos.le) (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hfpos.le)
  exact hT _ _ hfT ((A.test i).geometry.rates_positive true j u hroom) hrate'

/-- Across a selected join `j`, the logarithms and scales of every index `r ≥ j`
of the two adjacent determinations differ by `O(exp (−Re z))`: the background
join error `exp (−c V_j)` beats the triangular multiplier and, for the scale
of index `j`, the size `exp (referenceLog j)` of that scale. -/
private theorem exists_inner_join_difference (G : CoupledFamily A E p ell)
    (I : InnerProxyInputs G) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j.val + 1 < m) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).collar → j ≤ r →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).logarithm r z‖ ≤
            K * Real.exp (-z.re) ∧
        ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, hj⟩).scale r z‖ ≤
            K * Real.exp (-z.re) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  have hβ : 0 < G.bounds.joinPrecision / 4 := div_pos G.bounds.joinPrecision_positive (by norm_num)
  obtain ⟨base, hbase, herror⟩ := exists_coupled_threshold_error_and_height I.far zero_lt_one
  obtain ⟨join, hjoinBase, hjoin⟩ := exists_inner_joinCost_reference G I hβ
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine 1 1 (2 * (D + 1))
    (2 + G.bounds.constant) 0 zero_lt_one zero_lt_one
  let combined := combineCoupledFarThreshold base join
  let level := max (2 * T) 1
  have hlevel : 0 ≤ level := zero_le_one.trans (le_max_right _ _)
  let far := enlargeCoupledFarThreshold combined level
  have hCb := G.bounds.constant_positive
  refine ⟨far, 2 * G.bounds.constant, by positivity, fun i u h =>
    hbase i u (combineCoupledFarThreshold_ready (raiseComparisonThreshold_ready_base h)).1, ?_⟩
  intro i sign j hj r z hz hjr hready
  have hcombined := raiseComparisonThreshold_ready_base hready
  obtain ⟨hbaseReady, hjoinReady⟩ := combineCoupledFarThreshold_ready hcombined
  have hpacket := far.packet_ready i z.re hready
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hz.1
  let P := (A.test i).path
  let next : Fin m := ⟨j.val + 1, hj⟩
  let f := P.referenceLog j z.re
  let J := P.joinCost j z.re
  let V := (G.bounds.joinPrecision / 4) * J
  let B := G.bounds.constant * Real.exp (-G.bounds.joinPrecision * J)
  have hB : 0 ≤ B := mul_nonneg hCb.le (Real.exp_pos _).le
  -- the second adjacent room
  have hnextpos : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain := by
    apply (A.test i).geometry.entering_overlap sign next hnextpos
    simpa only [hprev] using hz
  have hbackground (l : Fin m) (_hrl : r ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).geometry.determination sign next).background z l‖ ≤ B := by
    have h := G.bounds.background_join i sign j hj l z hz hpacket
    rw [(E i).background_identity sign j l z hz.1,
      (E i).background_identity sign next l z hz'] at h
    exact h
  have horder := referenceLog_antitone_of_enlarged_ready combined hlevel hready
  have herr := (herror i z.re hbaseReady hstart).1
  obtain ⟨hlog, hscale⟩ := hmultiplier P (A.test i).geometry sign sign j next next r r z B
    hz.1 hz' (by change j.val ≤ j.val + 1; omega) le_rfl
    (by change j.val + 1 ≤ r.val + 1; have := hjr; change j.val ≤ r.val at this; omega)
    le_rfl horder herr hB hbackground
  -- the size of the reference logarithm and of the join cost
  have hfnext : P.referenceLog next z.re ≤ f := horder (show j ≤ next by
    change j.val ≤ j.val + 1; omega)
  have hclock : Real.exp z.re ≤ f := exp_le_referenceLog_of_enlarged_ready combined hlevel hready
    ((A.test i).geometry.path_start.trans_lt hstart) j
  have hf0 : 0 ≤ f := (Real.exp_pos z.re).le.trans hclock
  have hfT : 2 * T ≤ f := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact (le_max_left _ _).trans h
  have hupper : Real.exp (f / 2) ≤ V := hjoin i j z.re hjoinReady hstart
  have hpoly : (D + 1) * f + (2 + G.bounds.constant) ≤ Real.exp (f / 2) := by
    have h := hT (f / 2) (by linarith)
    norm_num at h
    linarith
  have hJ : 0 ≤ J := div_nonneg (Real.exp_pos _).le
    ((A.test i).geometry.rates_positive true j z.re (far.room_ready i z.re hstart hready true j)).le
  have hV : 0 ≤ V := mul_nonneg hβ.le hJ
  have hspare : Real.exp (-V) ≤ 2 * Real.exp (-z.re) := by
    have hcost : Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ V :=
      (Real.exp_le_exp.mpr (by change (1 / 2 : ℝ) * Real.exp z.re ≤ f / 2; linarith)).trans hupper
    have h := spare_cost_le_exp_neg_of_double_exponential zero_lt_one
      (show (0 : ℝ) < 1 / 2 by norm_num) hcost
    norm_num at h
    exact h
  have hβJ : G.bounds.joinPrecision * J = 4 * V := by dsimp only [V]; ring
  -- the common exponential bound
  have hmain : Real.exp (D * P.referenceLog next z.re) * B ≤ G.bounds.constant * Real.exp (-V) := by
    have hexp : D * P.referenceLog next z.re + -G.bounds.joinPrecision * J ≤ -V := by
      have := mul_le_mul_of_nonneg_left hfnext hD.le
      nlinarith
    calc
      _ = G.bounds.constant * Real.exp (D * P.referenceLog next z.re + -G.bounds.joinPrecision * J) := by
        dsimp only [B]; rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hCb.le
  have hK : G.bounds.constant * Real.exp (-V) ≤ 2 * G.bounds.constant * Real.exp (-z.re) := by
    calc
      _ ≤ G.bounds.constant * (2 * Real.exp (-z.re)) := mul_le_mul_of_nonneg_left hspare hCb.le
      _ = _ := by ring
  refine ⟨hlog.trans (hmain.trans hK), ?_⟩
  by_cases hnr : next ≤ r
  · exact (hscale hnr).trans (hmain.trans hK)
  · -- the scale of index `r = j` across the join `j`
    have hrj : r = j := by
      apply Fin.ext
      have h1 := hjr; have h2 := hnr
      change j.val ≤ r.val at h1
      change ¬ (j.val + 1 ≤ r.val) at h2
      omega
    subst hrj
    set a := ((A.test i).geometry.determination sign r).logarithm r z
    set c := ((A.test i).geometry.determination sign next).logarithm r z
    have hδ : ‖a - c‖ ≤ G.bounds.constant * Real.exp (-V) := hlog.trans hmain
    have hδ1 : ‖a - c‖ ≤ 1 := by
      refine hδ.trans ?_
      have hDf : 0 ≤ (D + 1) * f := mul_nonneg (by linarith) hf0
      have hVC : G.bounds.constant ≤ V := by linarith
      calc
        G.bounds.constant * Real.exp (-V) ≤ G.bounds.constant * Real.exp (-G.bounds.constant) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCb.le
        _ ≤ 1 := by
          have := Real.add_one_le_exp G.bounds.constant
          rw [Real.exp_neg]
          rw [mul_inv_le_iff₀ (Real.exp_pos _)]
          linarith
    have hare : a.re ≤ f + 1 := by
      have h := (abs_le.mp ((A.test i).geometry.angular_real sign r r z le_rfl hz.1)).2
      change a.re - f ≤ _ at h
      linarith
    have hcre : c.re ≤ f + 2 := by
      have h1 : (c - a).re ≤ ‖c - a‖ := (le_abs_self _).trans (Complex.abs_re_le_norm _)
      rw [Complex.sub_re, norm_sub_rev] at h1
      linarith
    have hexp := norm_exp_sub_exp_le_of_re_le (hare.trans (by linarith)) hcre
    change ‖Complex.exp a - Complex.exp c‖ ≤ _
    calc
      ‖Complex.exp a - Complex.exp c‖ ≤ Real.exp (f + 2) * ‖a - c‖ := hexp
      _ ≤ Real.exp (f + 2) * (Real.exp (D * P.referenceLog next z.re) * B) :=
        mul_le_mul_of_nonneg_left hlog (Real.exp_pos _).le
      _ ≤ G.bounds.constant * Real.exp (-V) := by
        have hexp2 : f + 2 + (D * P.referenceLog next z.re + -G.bounds.joinPrecision * J) ≤ -V := by
          have := mul_le_mul_of_nonneg_left hfnext hD.le
          nlinarith
        calc
          _ = G.bounds.constant * (Real.exp (f + 2) *
              (Real.exp (D * P.referenceLog next z.re) * Real.exp (-G.bounds.joinPrecision * J))) := by
            dsimp only [B]; ring
          _ = G.bounds.constant *
              Real.exp (f + 2 + (D * P.referenceLog next z.re + -G.bounds.joinPrecision * J)) := by
            rw [Real.exp_add (f + 2), Real.exp_add (D * P.referenceLog next z.re)]
          _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp2) hCb.le
      _ ≤ _ := hK

/-- At a point of the room of band `j` below the top of its collar (and, when
`j = L + 1`, below the top of the collar of band `L`), the level-`L` lateral
gluing is the band function `v j`, or differs from it by a cutoff multiple of
the difference with an adjacent band, across a collar that contains the point. -/
private theorem innerLateralGlue_cases (G : CoupledFamily A E p ell) (i : ι) (sign : Bool)
    (L : Fin m) (hL : L ≤ p) (v : Fin m → ℂ → ℂ) (j : Fin m) (z : ℂ)
    (hstart : (A.test i).geometry.commonStart < z.re)
    (hz : z ∈ ((A.test i).geometry.room sign j).domain)
    (htop : signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
      ((A.test i).geometry.room sign j).collarWidth z.re)
    (hjL : j.val ≤ L.val + 1)
    (hLtop : j.val = L.val + 1 → signedHeight sign z <
      ((A.test i).geometry.room sign L).good z.re +
        ((A.test i).geometry.room sign L).collarWidth z.re) :
    innerLateralGlue G i sign L hL v z = v j z ∨
    (∃ (_ : j < L) (hj : j.val + 1 < m) (χ : ℂ), ‖χ‖ ≤ 1 ∧
      z ∈ ((A.test i).geometry.room sign j).collar ∧
      innerLateralGlue G i sign L hL v z = v j z + χ * (v ⟨j.val + 1, hj⟩ z - v j z)) ∨
    (∃ (hj : 0 < j.val) (χ : ℂ), ‖χ‖ ≤ 1 ∧
      z ∈ ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collar ∧
      innerLateralGlue G i sign L hL v z =
        v j z + χ * (v ⟨j.val - 1, by omega⟩ z - v j z)) := by
  obtain ⟨hpiece, hcollar, -⟩ := innerLateralGlue_local G i sign L hL v
  have hrs (k : Fin m) : ((A.test i).geometry.room sign k).start < z.re := by
    rw [(A.test i).geometry.common_start]; exact hstart
  by_cases hA : ∃ h0 : 0 < j.val, signedHeight sign z ≤
      ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).good z.re +
        ((A.test i).geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re
  · obtain ⟨h0, hle⟩ := hA
    let jm : Fin m := ⟨j.val - 1, by omega⟩
    have hjmj : jm < j := by change j.val - 1 < j.val; omega
    have hent : ((A.test i).geometry.room sign j).lower z.re =
        ((A.test i).geometry.room sign jm).good z.re -
          ((A.test i).geometry.room sign jm).collarWidth z.re :=
      (A.test i).geometry.entering_boundary sign j h0 z.re hstart
    have hlowj := hz.2.1
    have hsep := collar_edges_separated (A.test i).geometry sign hstart hjmj
    have hcj := ((A.test i).geometry.room sign j).collar_positive z.re (hrs j)
    rcases eq_or_lt_of_le hle with heq | hlt
    · -- on the upper edge of the previous collar: a closed pure piece
      have hjLe : j ≤ L := by
        by_contra hcon
        have hjv : j.val = L.val + 1 := by
          have := not_le.mp hcon; change L.val < j.val at this; omega
        have hLjm : L = jm := Fin.ext (by change L.val = j.val - 1; omega)
        have h1 := hLtop hjv
        rw [hLjm] at h1
        change signedHeight sign z < ((A.test i).geometry.room sign jm).good z.re +
          ((A.test i).geometry.room sign jm).collarWidth z.re at h1
        change signedHeight sign z = ((A.test i).geometry.room sign jm).good z.re +
          ((A.test i).geometry.room sign jm).collarWidth z.re at heq
        linarith
      left
      refine (hpiece j hjLe z ⟨hz, fun _ => heq.ge, fun _ => ?_⟩).eq_of_nhds
      change signedHeight sign z = ((A.test i).geometry.room sign jm).good z.re +
        ((A.test i).geometry.room sign jm).collarWidth z.re at heq
      linarith
    · -- inside the previous collar
      have hojm := ((A.test i).geometry.room sign jm).ordered z.re (hrs jm)
      have hswm := ((A.test i).geometry.room sign jm).side_positive z.re (hrs jm)
      change signedHeight sign z < ((A.test i).geometry.room sign jm).good z.re +
        ((A.test i).geometry.room sign jm).collarWidth z.re at hlt
      have hcol : z ∈ ((A.test i).geometry.room sign jm).collar := by
        refine ⟨⟨hrs jm, ?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩
        · linarith [hojm.1]
        · linarith [hojm.2.1, hojm.2.2]
        · linarith
        · linarith
      by_cases hjmL : jm < L
      · right; right
        have hjm1 : jm.val + 1 < m := by change j.val - 1 + 1 < m; have := j.isLt; omega
        have hidx : (⟨jm.val + 1, hjm1⟩ : Fin m) = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
        have h := (hcollar jm hjmL z hcol).eq_of_nhds
        have hnorm := (join_cutoff_norms G (lt_of_lt_of_le hjmL hL) hcol).1
        refine ⟨h0, 1 - ((G.packet i sign).joinRule jm (lt_of_lt_of_le hjmL hL)).value z,
          hnorm, hcol, ?_⟩
        rw [h]
        simp only [hidx]
        change _ = v j z + _ * (v jm z - v j z)
        ring
      · right; right
        have hLjm : L = jm := by
          apply Fin.ext
          have := not_lt.mp hjmL
          change L.val ≤ j.val - 1 at this
          omega
        have hpieceL : z ∈ coupledClosedInterior (A.test i).geometry sign L L := by
          rw [hLjm]
          refine ⟨hcol.1, fun hpos => ?_, fun hlt' => absurd hlt' (lt_irrefl _)⟩
          have hprev : (⟨jm.val - 1, by omega⟩ : Fin m) < jm := by
            change jm.val - 1 < jm.val; omega
          have hsep' := collar_edges_separated (A.test i).geometry sign hstart hprev
          linarith
        have h := (hpiece L le_rfl z hpieceL).eq_of_nhds
        refine ⟨h0, 1, by simp, hcol, ?_⟩
        rw [h, hLjm]
        change v jm z = v j z + 1 * (v jm z - v j z)
        ring
  · -- above the previous collar
    push_neg at hA
    have hjLe : j ≤ L := by
      by_contra hcon
      have hjv : j.val = L.val + 1 := by
        have := not_le.mp hcon; change L.val < j.val at this; omega
      have h0 : 0 < j.val := by omega
      have hLjm : (⟨j.val - 1, by omega⟩ : Fin m) = L := Fin.ext (by change j.val - 1 = L.val; omega)
      have h1 := hA h0
      rw [hLjm] at h1
      linarith [hLtop hjv]
    by_cases hB : j < L ∧ ((A.test i).geometry.room sign j).good z.re -
        ((A.test i).geometry.room sign j).collarWidth z.re < signedHeight sign z
    · right; left
      have hj1 : j.val + 1 < m := by
        have h1 := hB.1; change j.val < L.val at h1; have := L.isLt; omega
      have hcol : z ∈ ((A.test i).geometry.room sign j).collar :=
        ⟨hz, abs_lt.mpr ⟨by linarith [hB.2], by linarith⟩⟩
      have h := (hcollar j hB.1 z hcol).eq_of_nhds
      have hnorm := (join_cutoff_norms G (lt_of_lt_of_le hB.1 hL) hcol).2
      refine ⟨hB.1, hj1, ((G.packet i sign).joinRule j (lt_of_lt_of_le hB.1 hL)).value z,
        hnorm, hcol, ?_⟩
      rw [h]
      ring
    · left
      refine (hpiece j hjLe z ⟨hz, fun h0 => (hA h0).le, fun hjL' => ?_⟩).eq_of_nhds
      by_contra hcon
      exact hB ⟨hjL', not_le.mp hcon⟩

/-- A point of the room of band `j` on the nonnegative side, below the top of
the collar of `j` (and of `L` when `j = L + 1`), lies in the root-clipped
level-`L` coupled domain of its side. -/
private theorem mem_rootClipped_level {P : FreePath F} (geometry : AngularGeometry P)
    (sign : Bool) (L j : Fin m) (z : ℂ) (hstart : geometry.commonStart < z.re)
    (hz : z ∈ (geometry.room sign j).domain) (hh : 0 ≤ signedHeight sign z)
    (htop : signedHeight sign z < (geometry.room sign j).good z.re +
      (geometry.room sign j).collarWidth z.re)
    (hjL : j.val ≤ L.val + 1)
    (hLtop : j.val = L.val + 1 → signedHeight sign z <
      (geometry.room sign L).good z.re + (geometry.room sign L).collarWidth z.re) :
    z ∈ coupledDomain (rootClippedGeometry geometry) sign L := by
  have hrs (k : Fin m) : (geometry.room sign k).start < z.re := by
    rw [geometry.common_start]; exact hstart
  have hrs' (k : Fin m) : (geometry.room (!sign) k).start < z.re := by
    rw [geometry.common_start]; exact hstart
  let root : Fin m := ⟨0, by have := j.isLt; omega⟩
  rw [rootClipped_coupledDomain_eq_inter geometry (root := root) rfl sign L]
  refine ⟨?_, ?_⟩
  · by_cases hjLe : j ≤ L
    · refine ⟨j, hjLe, hz, ?_⟩
      split_ifs with hlt
      · exact htop
      · have hjeq : j = L := le_antisymm hjLe (not_lt.mp hlt)
        have ho := (geometry.room sign j).ordered z.re (hrs j)
        have hsw := (geometry.room sign j).side_positive z.re (hrs j)
        rw [← hjeq]
        linarith [ho.2.1]
    · have hjv : j.val = L.val + 1 := by
        have := not_le.mp hjLe; change L.val < j.val at this; omega
      have h0 : 0 < j.val := by omega
      have hLm : (⟨j.val - 1, by omega⟩ : Fin m) = L := Fin.ext (by change j.val - 1 = L.val; omega)
      have hent := geometry.entering_boundary sign j h0 z.re hstart
      rw [hLm] at hent
      have hoL := (geometry.room sign L).ordered z.re (hrs L)
      have hswL := (geometry.room sign L).side_positive z.re (hrs L)
      have hLt := hLtop hjv
      refine ⟨L, le_rfl, ⟨hrs L, ?_, ?_⟩, ?_⟩
      · linarith [hz.2.1, hoL.1]
      · linarith [hoL.2.1, hoL.2.2]
      · rw [if_neg (lt_irrefl L)]
        linarith [hoL.2.1]
  · have hgood := ((geometry.room (!sign) root).collar_small z.re (hrs' root)).1
    change -(geometry.room (!sign) root).good z.re / 4 < signedHeight sign z
    linarith

theorem exists_inner_glue_approximation (G : CoupledFamily A E p ell) (I : InnerProxyInputs G) :
    ∃ (far : CoupledFarThreshold G) (error : VanishingModulus),
      (∀ i u, far.threshold.Ready (A.test i).path u → I.far.threshold.Ready (A.test i).path u) ∧
      (∀ i (q l : Fin m) (hl : l ≤ p) sign (j : Fin m) z, q < p → q ≤ l →
        l.val ≤ q.val + 1 → j.val ≤ q.val + 1 →
        z ∈ innerProxyDomain (A.test i).geometry q →
        0 ≤ signedHeight sign z →
        signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
          ((A.test i).geometry.room sign q).collarWidth z.re →
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
          ((A.test i).geometry.room sign j).collarWidth z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖innerFullScale G i l l hl z - ((A.test i).geometry.determination sign j).scale l z‖ ≤
          error.value z.re) ∧
      (∀ i (q : Fin m) (hq : q ≤ p) sign (j : Fin m) z, q < p → j ≤ q →
        z ∈ innerProxyDomain (A.test i).geometry q →
        0 ≤ signedHeight sign z →
        signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
          ((A.test i).geometry.room sign q).collarWidth z.re →
        z ∈ ((A.test i).geometry.room sign j).domain →
        signedHeight sign z < ((A.test i).geometry.room sign j).good z.re +
          ((A.test i).geometry.room sign j).collarWidth z.re →
        far.threshold.Ready (A.test i).path z.re →
        ‖innerFullLog G i q q hq z - ((A.test i).geometry.determination sign j).logarithm q z‖ ≤
          error.value z.re) := by
  obtain ⟨far, K, hK, hbase, hdiff⟩ := exists_inner_join_difference G I
  let error : VanishingModulus :=
    { value := fun u => K * Real.exp (-u)
      nonnegative := fun u => mul_nonneg hK.le (Real.exp_pos _).le
      tends_zero := by
        simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul K }
  refine ⟨far, error, hbase, ?_, ?_⟩
  · intro i q l hl sign j z hqp hql hlq hjq hzq hh0 hhq hz htop hready
    have hstart : (A.test i).geometry.commonStart < z.re := hzq.1
    have hjL : j.val ≤ l.val + 1 := by
      have := hql; change q.val ≤ l.val at this; omega
    have hLtop : j.val = l.val + 1 → signedHeight sign z <
        ((A.test i).geometry.room sign l).good z.re +
          ((A.test i).geometry.room sign l).collarWidth z.re := by
      intro hjv
      have hlq' : l = q := by
        apply Fin.ext
        have := hql; change q.val ≤ l.val at this; omega
      rw [hlq']; exact hhq
    have hmem := mem_rootClipped_level (A.test i).geometry sign l j z hstart hz hh0 htop hjL hLtop
    rw [(innerFullGlue_local G i l hl l).1 sign hmem]
    rcases innerLateralGlue_cases G i sign l hl
        (fun k => ((A.test i).geometry.determination sign k).scale l) j z hstart hz htop hjL hLtop
      with h1 | ⟨hjl, hj1, χ, hχ, hcol, h2⟩ | ⟨hj0, χ, hχ, hcol, h3⟩
    · rw [h1, sub_self, norm_zero]; exact error.nonnegative _
    · rw [h2, add_sub_cancel_left, norm_mul]
      have hd := (hdiff i sign j hj1 l z hcol hjl.le hready).2
      rw [norm_sub_rev] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _
    · rw [h3, add_sub_cancel_left, norm_mul]
      let jm : Fin m := ⟨j.val - 1, by omega⟩
      have hjm1 : jm.val + 1 < m := by change j.val - 1 + 1 < m; have := j.isLt; omega
      have hjml : jm ≤ l := by
        change j.val - 1 ≤ l.val; have := hql; change q.val ≤ l.val at this; omega
      have hidx : (⟨jm.val + 1, hjm1⟩ : Fin m) = j :=
        Fin.ext (by change j.val - 1 + 1 = j.val; omega)
      have hd := (hdiff i sign jm hjm1 l z hcol hjml hready).2
      rw [hidx] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _
  · intro i q hq sign j z hqp hjq hzq hh0 hhq hz htop hready
    have hstart : (A.test i).geometry.commonStart < z.re := hzq.1
    have hjL : j.val ≤ q.val + 1 := by have := hjq; change j.val ≤ q.val at this; omega
    have hLtop : j.val = q.val + 1 → signedHeight sign z <
        ((A.test i).geometry.room sign q).good z.re +
          ((A.test i).geometry.room sign q).collarWidth z.re := by
      intro hjv; have := hjq; change j.val ≤ q.val at this; omega
    have hmem := mem_rootClipped_level (A.test i).geometry sign q j z hstart hz hh0 htop hjL hLtop
    rw [(innerFullGlue_local G i q hq q).2.1 sign hmem]
    rcases innerLateralGlue_cases G i sign q hq
        (fun k => ((A.test i).geometry.determination sign k).logarithm q) j z hstart hz htop
        hjL hLtop
      with h1 | ⟨hjl, hj1, χ, hχ, hcol, h2⟩ | ⟨hj0, χ, hχ, hcol, h3⟩
    · rw [h1, sub_self, norm_zero]; exact error.nonnegative _
    · rw [h2, add_sub_cancel_left, norm_mul]
      have hd := (hdiff i sign j hj1 q z hcol hjl.le hready).1
      rw [norm_sub_rev] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _
    · rw [h3, add_sub_cancel_left, norm_mul]
      let jm : Fin m := ⟨j.val - 1, by omega⟩
      have hjm1 : jm.val + 1 < m := by change j.val - 1 + 1 < m; have := j.isLt; omega
      have hjmq : jm ≤ q := by
        change j.val - 1 ≤ q.val; have := hjq; change j.val ≤ q.val at this; omega
      have hidx : (⟨jm.val + 1, hjm1⟩ : Fin m) = j :=
        Fin.ext (by change j.val - 1 + 1 = j.val; omega)
      have hd := (hdiff i sign jm hjm1 q z hcol hjmq hready).1
      rw [hidx] at hd
      calc ‖χ‖ * _ ≤ 1 * (K * Real.exp (-z.re)) :=
            mul_le_mul hχ hd (norm_nonneg _) zero_le_one
        _ = error.value z.re := one_mul _

end Hilbert16.Separation
