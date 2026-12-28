import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.InnerLevels
import Hilbert16.Separation.Pending.InnerGoodBandPiece
import Hilbert16.Separation.Pending.InnerGoodProxyDomain
/-!
Real parts of the inner proxies on the closed good-contour domain far out:
`Re Ẑ_q ≥ 1` and `Re Ẑ_{q+1} ≥ 1`. Source: 03-separation.tex:321–433, 452–458.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private theorem eventually_poly_le_exp_local (C : ℝ) (N : ℕ) :
    ∀ᶠ y : ℝ in atTop, C * (1 + y) ^ N ≤ Real.exp y := by
  have h1 : Tendsto (fun y : ℝ => (1 + y) ^ N * Real.exp (-(1 + y))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
      (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 := h1.const_mul (|C| * Real.exp 1 + 1)
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (gt_mem_nhds one_pos), eventually_ge_atTop 0]
    with y hy hy0
  have hpos : 0 ≤ (1 + y) ^ N := by positivity
  have e1 : Real.exp (-(1 + y)) = Real.exp (-1) * Real.exp (-y) := by
    rw [← Real.exp_add]
    ring_nf
  have hexp : 0 < Real.exp y := Real.exp_pos y
  have key : (|C| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) ≤ Real.exp y := by
    have := hy
    rw [e1] at this
    have h3 : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
    rw [h3] at this
    have := mul_le_mul_of_nonneg_right this.le hexp.le
    rw [show (|C| * Real.exp 1 + 1) *
        ((1 + y) ^ N * (Real.exp (-1) * (Real.exp y)⁻¹)) * Real.exp y =
        (|C| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) by field_simp] at this
    linarith
  have h4 : C * (1 + y) ^ N ≤ |C| * (1 + y) ^ N :=
    mul_le_mul_of_nonneg_right (le_abs_self C) hpos
  have h5 : |C| * (1 + y) ^ N =
      (|C| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) := by
    rw [show |C| * Real.exp 1 * ((1 + y) ^ N * Real.exp (-1)) =
      |C| * (1 + y) ^ N * (Real.exp 1 * Real.exp (-1)) by ring,
      ← Real.exp_add]
    simp
  have h6 : (|C| * Real.exp 1) * ((1 + y) ^ N * Real.exp (-1)) ≤
      (|C| * Real.exp 1 + 1) * ((1 + y) ^ N * Real.exp (-1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

private theorem innerGood_proxyData_local {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geom : AngularGeometry P) (q : Fin m) {z : ℂ}
    (hstart : geom.commonStart < z.re)
    (hz : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re) :
    z ∈ innerProxyDomain geom q ∧ ∀ sign,
      signedHeight sign z < (geom.room sign q).good z.re +
        (geom.room sign q).collarWidth z.re := by
  have hroomStart (sign : Bool) : (geom.room sign q).start < z.re := by
    simpa only [geom.common_start] using hstart
  have hcollar (sign : Bool) : 0 < (geom.room sign q).collarWidth z.re :=
    (geom.room sign q).collar_positive z.re (hroomStart sign)
  have horder (sign : Bool) := (geom.room sign q).ordered z.re (hroomStart sign)
  constructor
  · change geom.commonStart < z.re ∧
      ∀ sign, signedHeight sign z < (geom.room sign q).side z.re
    exact ⟨hstart, fun sign => by
      have hwidth := (geom.room sign q).side_positive z.re (hroomStart sign)
      linarith [hz sign, hcollar sign, (horder sign).2.1]
    ⟩
  · intro sign
    exact (hz sign).trans_lt (lt_add_of_pos_right _ (hcollar sign))

private theorem innerGood_bandData_local {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geom : AngularGeometry P) (q : Fin m) {z : ℂ}
    (hstart : geom.commonStart < z.re)
    (hz : ∀ sign, signedHeight sign z ≤ (geom.room sign q).good z.re) :
    ∃ sign j, 0 ≤ signedHeight sign z ∧ j ≤ q ∧
      z ∈ (geom.room sign j).domain ∧
      signedHeight sign z < (geom.room sign j).good z.re +
        (geom.room sign j).collarWidth z.re := by
  classical
  have hfind (sign : Bool) (hheight : 0 ≤ signedHeight sign z) :
      ∃ j, j ≤ q ∧ z ∈ (geom.room sign j).domain ∧
        signedHeight sign z < (geom.room sign j).good z.re +
          (geom.room sign j).collarWidth z.re := by
    have hstartRoom (j : Fin m) : (geom.room sign j).start < z.re := by
      simpa only [geom.common_start] using hstart
    have hqcollar := (geom.room sign q).collar_positive z.re (hstartRoom q)
    have hqTop : signedHeight sign z <
        (geom.room sign q).good z.re + (geom.room sign q).collarWidth z.re := by
      exact (hz sign).trans_lt (lt_add_of_pos_right _ hqcollar)
    let root : Fin m := ⟨0, by have := q.isLt; omega⟩
    have hrootStart : (geom.room sign root).start < z.re := hstartRoom root
    have hrootRay := geom.root_ray root rfl sign z.re hrootStart
    have hrootLower : (geom.room sign root).lower z.re < 0 := by
      simpa only [signedHeight, Complex.ofReal_re, Complex.ofReal_im, mul_zero] using
        hrootRay.2.1
    let bands := Finset.univ.filter (fun j : Fin m =>
      j ≤ q ∧ (geom.room sign j).lower z.re < signedHeight sign z)
    have hbands : bands.Nonempty := by
      refine ⟨root, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      constructor
      · apply Fin.le_iff_val_le_val.mpr
        dsimp only [root]
        omega
      · exact hrootLower.trans_le hheight
    let j := bands.max' hbands
    have hjmem : j ∈ bands := Finset.max'_mem bands hbands
    obtain ⟨hjq, hlower⟩ := (Finset.mem_filter.mp hjmem).2
    have hjstart : (geom.room sign j).start < z.re := hstartRoom j
    have horder := (geom.room sign j).ordered z.re hjstart
    have hcollar := (geom.room sign j).collar_positive z.re hjstart
    by_cases hj : j < q
    · have hjnext : j.val + 1 < m := by
        change j.val < q.val at hj
        omega
      let next : Fin m := ⟨j.val + 1, hjnext⟩
      have hnextq : next ≤ q := by
        change j.val + 1 ≤ q.val
        change j.val < q.val at hj
        omega
      have hnextLower : signedHeight sign z ≤ (geom.room sign next).lower z.re := by
        by_contra h
        have hnmem : next ∈ bands := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hnextq, lt_of_not_ge h⟩
        have hnle : next ≤ j := Finset.le_max' bands next hnmem
        change j.val + 1 ≤ j.val at hnle
        omega
      have henter : (geom.room sign next).lower z.re =
          (geom.room sign j).good z.re - (geom.room sign j).collarWidth z.re := by
        simpa only [next, Nat.add_sub_cancel_right] using
          geom.entering_boundary sign next (by dsimp only [next]; omega) z.re hstart
      rw [henter] at hnextLower
      have htop : signedHeight sign z <
          (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re := by
        linarith
      refine ⟨j, hjq, ⟨?_, hlower, ?_⟩, htop⟩
      · simpa only [geom.common_start] using hstart
      · have hsideWidth := (geom.room sign j).side_positive z.re hjstart
        linarith [horder.2.1, horder.2.2]
    · have hjEq : j = q := le_antisymm hjq (le_of_not_gt hj)
      have hlowerq : (geom.room sign q).lower z.re < signedHeight sign z := by
        rw [← hjEq]
        exact hlower
      have htop := hqTop
      have hsideWidth := (geom.room sign q).side_positive z.re (hstartRoom q)
      have horderq := (geom.room sign q).ordered z.re (hstartRoom q)
      refine ⟨q, le_rfl, ⟨?_, hlowerq, ?_⟩, htop⟩
      · simpa only [geom.common_start] using hstart
      · linarith [horderq.2.1, horderq.2.2]
  by_cases him : 0 ≤ z.im
  · refine ⟨true, ?_⟩
    have hheight : 0 ≤ signedHeight true z := by simpa [signedHeight, lateralSign] using him
    rcases hfind true hheight with ⟨j, hjq, hroom, htop⟩
    exact ⟨j, hheight, hjq, hroom, htop⟩
  · refine ⟨false, ?_⟩
    have hheight : 0 ≤ signedHeight false z := by
      simpa [signedHeight, lateralSign] using neg_nonneg.mpr (le_of_lt (lt_of_not_ge him))
    rcases hfind false hheight with ⟨j, hjq, hroom, htop⟩
    exact ⟨j, hheight, hjq, hroom, htop⟩

/- Proof sketch. Let `M := Q.inner_proxies hp`. One threshold `H` over the family's expressions, read at
the point: `M.far.threshold`; the clock-free comparisons of `A.threshold` raised to `D`, which give
`M.error.value ≤ 1` (through the smallest logarithm `e^u`) and `e^f / (1 + f)^N ≥ 2` for
`f = referenceLog l`, `l ∈ {q, q+1}`, `N = Q.bufferPower` (`A.logarithm_comparisons`, `buffer_bound`). At `z`, `innerGood_band_piece` gives
`sign, j ≤ q` with the band-piece conditions, and `innerGood_mem_proxyDomain` the
proxy domain and the collar bound. For `l ∈ {q, q+1}`, `j ≤ l`, so
`retained_buffer` gives `Re Z_{l,j} ≥ scale_l / (1 + f_l)^N ≥ 2`, and
`M.scale_approximation` gives `|Ẑ_l - Z_{l,j}| ≤ 1`. -/
/-- Real parts of the inner proxies on the closed good-contour domain, at the points past the member's start
where one threshold over the family's expressions is ready. -/
theorem inner_proxy_real_parts (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i z, (A.test i).geometry.commonStart < z.re → H.Ready (A.test i).path z.re →
      (∀ sign, signedHeight sign z ≤ ((A.test i).geometry.room sign q).good z.re) →
      1 ≤ ((Q.inner_proxies hp).scale i q z).re ∧
        1 ≤ ((Q.inner_proxies hp).scale i (innerNext p q hq) z).re := by
  let M := Q.inner_proxies hp
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp_local 2 Q.bufferPower)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (M.error.tends_zero.eventually (gt_mem_nhds one_pos))
  let L : ℝ := max y₀ 1
  let D : ℝ := max L (Real.exp (max U (0 : ℝ)))
  classical
  -- D raises the clock-free comparisons only: the far threshold is one in the rate and gap
  -- inequalities (04-calculus.tex:59–68); it is read at the point itself.
  let H : RateThreshold m := ⟨M.far.threshold.comparisons ++
    (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))⟩
  have hmap : ∀ e ∈ H.comparisons,
      ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    change e ∈ M.far.threshold.comparisons ++
      (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D)) at he
    rcases List.mem_append.mp he with hfar | hbase
    · exact M.far.expressions e hfar
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp hbase
      exact ⟨e₀, (List.mem_filter.mp he₀).1, rfl⟩
  refine ⟨H, hmap, ?_⟩
  intro i z hstart hreadyAt hgood
  let P := (A.test i).path
  let geom := (A.test i).geometry
  have hstartPath : P.start < z.re := geom.path_start.trans_lt hstart
  have hfarReady : M.far.threshold.Ready P z.re := by
    intro e he
    have hem : e ∈ H.comparisons := by
      change e ∈ M.far.threshold.comparisons ++
        (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))
      exact List.mem_append_left _ he
    exact hreadyAt e hem
  have hsmallestReady : (Real.exp (max U (0 : ℝ))) ≤ P.referenceLog P.smallestNode z.re := by
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons P.smallestNode
    have hcf : e.1.ClockFree := by rw [heq]; trivial
    have hem : (e.1, max e.2 D) ∈ H.comparisons := by
      change (e.1, max e.2 D) ∈ M.far.threshold.comparisons ++
        (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩, rfl⟩)
    have hr := hreadyAt (e.1, max e.2 D) hem
    rw [heq] at hr
    change max e.2 D ≤ P.referenceLog P.smallestNode z.re at hr
    exact (le_max_right L _).trans ((le_max_right e.2 D).trans hr)
  have hUle : U ≤ z.re := by
    have hexp : Real.exp (max U 0) ≤ Real.exp z.re := by
      rw [P.smallest_log z.re hstartPath] at hsmallestReady
      exact hsmallestReady
    exact (le_max_left U (0 : ℝ)).trans (Real.exp_le_exp.mp hexp)
  have herr : M.error.value z.re ≤ 1 := (hU z.re hUle).le
  have hband := innerGood_bandData_local geom q hstart hgood
  obtain ⟨sign, j, hheight, hjq, hroom, htopj⟩ := hband
  obtain ⟨hdomain, htopq⟩ := innerGood_proxyData_local geom q hstart hgood
  have hproxy (l : Fin m) (hl : l = q ∨ l.val = q.val + 1) :
      1 ≤ (M.scale i l z).re := by
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons l
    have hcf : e.1.ClockFree := by rw [heq]; trivial
    have hem : (e.1, max e.2 D) ∈ H.comparisons := by
      change (e.1, max e.2 D) ∈ M.far.threshold.comparisons ++
        (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))
      exact List.mem_append_right _
        (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩, rfl⟩)
    have hlog := hreadyAt (e.1, max e.2 D) hem
    rw [heq] at hlog
    change max e.2 D ≤ P.referenceLog l z.re at hlog
    have hL : L ≤ P.referenceLog l z.re :=
      (le_max_left _ _).trans ((le_max_right e.2 D).trans hlog)
    have hy : y₀ ≤ P.referenceLog l z.re := (le_max_left _ _).trans hL
    have h1 : 1 ≤ P.referenceLog l z.re := (le_max_right _ _).trans hL
    let f := P.referenceLog l z.re
    have hpoly : (2 : ℝ) * (1 + f) ^ Q.bufferPower ≤ Real.exp f := hy₀ f hy
    have hbase : 0 < 1 + f := by linarith
    have hfloor : 2 ≤ Real.exp f / (1 + f) ^ Q.bufferPower :=
      (le_div_iff₀ (pow_pos hbase _)).2 hpoly
    have hden : (1 + f) ^ geom.bufferPower ≤ (1 + f) ^ Q.bufferPower :=
      pow_le_pow_right₀ (by linarith) (Q.buffer_bound i)
    have hquot : Real.exp f / (1 + f) ^ Q.bufferPower ≤
        Real.exp f / (1 + f) ^ geom.bufferPower :=
      div_le_div_of_nonneg_left (Real.exp_pos f).le (pow_pos hbase _) hden
    have hql : q ≤ l := by
      rcases hl with heq' | hval
      · subst l
        exact le_rfl
      · apply Fin.le_iff_val_le_val.mpr
        change l.val = q.val + 1 at hval
        omega
    have hjl : j ≤ l := hjq.trans hql
    have hret := geom.retained_buffer sign j l z hjl hroom
    change Real.exp f / (1 + f) ^ geom.bufferPower ≤
      ((geom.determination sign j).scale l z).re at hret
    have hdet : 2 ≤ ((geom.determination sign j).scale l z).re :=
      hfloor.trans (hquot.trans hret)
    have hjqval : j.val ≤ q.val := Fin.le_iff_val_le_val.mp hjq
    have hindex : j.val ≤ q.val + 1 := by omega
    have happrox := M.scale_approximation i q l sign j z hq hl hindex hdomain
      hheight (htopq sign) hroom htopj hfarReady
    have herrRe : |(M.scale i l z).re - ((geom.determination sign j).scale l z).re| ≤
        M.error.value z.re := by
      have := (Complex.abs_re_le_norm (M.scale i l z -
        (geom.determination sign j).scale l z)).trans happrox
      simpa only [Complex.sub_re] using this
    have hlower := (abs_le.mp herrRe).1
    linarith
  exact ⟨hproxy q (Or.inl rfl), hproxy (innerNext p q hq)
    (Or.inr (by simp [innerNext]))⟩

end Hilbert16.Separation
