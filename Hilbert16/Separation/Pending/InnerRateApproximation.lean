import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.InnerLevels
/-!
At the last inner level the proxy `Ẑ_p` approximates the coupled rate of index
`p` on the replaced inner bands up to the top of the entering collar of band
`p`, and there the outer determination's scale too.
Source: 03-separation.tex:276–294, 321–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

private theorem eventually_poly_le_exp_inner_rate (C : ℝ) (N : ℕ) :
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

private theorem norm_interpolation_le_inner_rate {a b : ℂ} {θ M : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖(1 - (θ : ℂ)) * a + (θ : ℂ) * b‖ ≤ M := by
  have hleft : ‖1 - (θ : ℂ)‖ = 1 - θ := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
  calc
    _ ≤ ‖(1 - (θ : ℂ)) * a‖ + ‖(θ : ℂ) * b‖ := norm_add_le _ _
    _ = (1 - θ) * ‖a‖ + θ * ‖b‖ := by
      rw [norm_mul, norm_mul, hleft, Complex.norm_of_nonneg hθ.1]
    _ ≤ (1 - θ) * M + θ * M := add_le_add
      (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left hb hθ.1)
    _ = M := by ring

private theorem one_le_re_interpolation {a b : ℂ} {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : 1 ≤ a.re) (hb : 1 ≤ b.re) :
    1 ≤ ((1 - (θ : ℂ)) * a + (θ : ℂ) * b).re := by
  have hreal : ((1 - (θ : ℂ)) * a + (θ : ℂ) * b).re =
      (1 - θ) * a.re + θ * b.re := by
    simp [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  have hsum : (1 - θ) * 1 + θ * 1 ≤ (1 - θ) * a.re + θ * b.re :=
    add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2))
      (mul_le_mul_of_nonneg_left hb hθ.1)
  rw [hreal]
  calc
    (1 : ℝ) = (1 - θ) * 1 + θ * 1 := by ring
    _ ≤ (1 - θ) * a.re + θ * b.re := hsum

private theorem inner_rate_collar_top_lt_succ {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geom : AngularGeometry P) (sign : Bool) {u : ℝ}
    {j : Fin m} (hj : j.val + 1 < m) (hu : geom.commonStart < u) :
    (geom.room sign j).good u + (geom.room sign j).collarWidth u <
      (geom.room sign ⟨j.val + 1, hj⟩).good u -
        (geom.room sign ⟨j.val + 1, hj⟩).collarWidth u := by
  have hstart : (geom.room sign j).start < u := by
    rw [geom.common_start]
    exact hu
  have horder := (geom.room sign j).ordered u hstart
  have hsideWidth := (geom.room sign j).side_positive u hstart
  have hnest := geom.contours_nested sign j hj u hu
  linarith [horder.2.1]

private theorem inner_rate_collar_top_strictMono {m k : ℕ} {F : FlagSignature m k}
    {P : FreePath F} (geom : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geom.commonStart < u) :
    StrictMono (fun j : Fin m =>
      (geom.room sign j).good u + (geom.room sign j).collarWidth u) := by
  cases m with
  | zero => exact fun j => Fin.elim0 j
  | succ m =>
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : j.castSucc.val + 1 < Nat.succ m := by
      exact Nat.succ_lt_succ j.isLt
    have hnext :
        (⟨j.castSucc.val + 1, hj⟩ : Fin (Nat.succ m)) = j.succ := by
      apply Fin.ext
      simp
    have hstep := inner_rate_collar_top_lt_succ geom sign hj hu
    rw [hnext] at hstep
    have hnextStart : (geom.room sign j.succ).start < u := by
      rw [geom.common_start]
      exact hu
    have hwidth := (geom.room sign j.succ).collar_positive u hnextStart
    linarith

private theorem inner_rate_collar_top_before_bottom {m k : ℕ}
    {F : FlagSignature m k} {P : FreePath F} (geom : AngularGeometry P)
    (sign : Bool) {u : ℝ} (hu : geom.commonStart < u) {j l : Fin m}
    (hjl : j < l) :
    (geom.room sign j).good u + (geom.room sign j).collarWidth u <
      (geom.room sign l).good u - (geom.room sign l).collarWidth u := by
  let prev : Fin m := ⟨l.val - 1, by have := l.isLt; omega⟩
  have hjprev : j ≤ prev := by
    apply Fin.le_iff_val_le_val.mpr
    dsimp only [prev]
    omega
  have hprevNext : prev.val + 1 < m := by
    have := l.isLt
    dsimp only [prev]
    omega
  have hnext : (⟨prev.val + 1, hprevNext⟩ : Fin m) = l := by
    apply Fin.ext
    dsimp only [prev]
    omega
  have hmono := (inner_rate_collar_top_strictMono geom sign hu).monotone hjprev
  have hstep := inner_rate_collar_top_lt_succ geom sign hprevNext hu
  rw [hnext] at hstep
  exact hmono.trans_lt hstep

/- Proof sketch. `M := Q.inner_proxies hp`. One threshold read at the point: `M.far.threshold` (then
`G.bounds.threshold` by `packet_ready`) and the clock-free comparisons of the family raised so far that
`M.error.value ≤ 1/2`. At `z`: `z ∈ innerProxyDomain geom q`
(own side: height `< good_q + collar_q < side_q` by `ordered`; other side:
height `≤ 0 < side`). By `(G.packet i sign).cover`, `z` is in a closed pure piece
`j ≤ p` (`closed_rate_local` gives `rate p z = Z_{p,j} z`) or in a collar `j < p`
(`rate_interpolation`: a convex combination, real weight in `[0,1]` by
`real_range`, of `Z_{p,j}` and `Z_{p,j+1}`). In each case the band index `j'`
used satisfies `j'.val ≤ q.val + 1`, `z ∈ room j'` and height `< good_{j'} + collar_{j'}`
(for `j' ≤ q` from the coupled-domain and collar bounds; for `j' = p = q + 1`
automatically), so `M.scale_approximation` (`l = p` as `innerNext p q hq`) bounds
`‖Ẑ_p - Z_{p,j'}‖ ≤ 1/2`, and the convex combination is within `1/2`. If moreover
`z ∈ room sign p`, the same lemma at `j' = p` gives the second claim by the
triangle inequality (`1/2 + 1/2`). For the real part, take `s` also past the
point where `e^f / (1 + f)^N ≥ 1` for `f = referenceLog p`, `N = Q.bufferPower`
(logarithm comparison of `A.threshold` for `p`, via `forward_ready`); then
`retained_buffer` (`j' ≤ p`, `buffer_bound`) gives `1 ≤ Re Z_{p,j'}` and the
convex combination keeps it. -/
/-- The last inner proxy approximates the coupled outer rate at the points where one threshold over the
family's expressions is ready. -/
theorem inner_rate_approximation (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : 0 < p.val) (q : Fin m) (hq : q < p)
    (hlast : innerNext p q hq = p) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign z, H.Ready (A.test i).path z.re →
      z ∈ coupledDomain (A.test i).geometry sign p → 0 ≤ signedHeight sign z →
      signedHeight sign z < ((A.test i).geometry.room sign q).good z.re +
        ((A.test i).geometry.room sign q).collarWidth z.re →
      1 ≤ ((G.packet i sign).rate p z).re ∧
      ‖(Q.inner_proxies hp).scale i p z - (G.packet i sign).rate p z‖ ≤ 1 / 2 ∧
        (z ∈ ((A.test i).geometry.room sign p).domain →
          ‖((A.test i).geometry.determination sign p).scale p z -
            (G.packet i sign).rate p z‖ ≤ 1) := by
  let M := Q.inner_proxies hp
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp_inner_rate 1 Q.bufferPower)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    (M.error.tends_zero.eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let L : ℝ := max y₀ 1
  let D : ℝ := max L (Real.exp (max U (0 : ℝ)))
  classical
  -- D raises the clock-free comparisons only: the far threshold is one in the rate and gap
  -- inequalities (04-calculus.tex:59–68).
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
  have hlastVal : p.val = q.val + 1 := by
    have h := congrArg Fin.val hlast
    simp [innerNext] at h
    omega
  refine ⟨H, hmap, ?_⟩
  intro i sign z hreadyAt hcoupled hheight htopq
  let P := (A.test i).path
  let geom := (A.test i).geometry
  have hstart : geom.commonStart < z.re := by
    obtain ⟨j, -, hroom, -⟩ := hcoupled
    change geom.commonStart < z.re
    rw [← geom.common_start sign j]
    exact hroom.1
  have hfarReady : M.far.threshold.Ready P z.re := by
    intro e he
    have hem : e ∈ H.comparisons := by
      change e ∈ M.far.threshold.comparisons ++
        (A.threshold.comparisons.filter (fun e => e.1.ClockFree)).map (fun e => (e.1, max e.2 D))
      exact List.mem_append_left _ he
    exact hreadyAt e hem
  have hreference (l : Fin m) : D ≤ P.referenceLog l z.re := by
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
    exact (le_max_right _ _).trans hlog
  have hsmallestReady : Real.exp (max U (0 : ℝ)) ≤
      P.referenceLog P.smallestNode z.re := by
    exact (le_max_right L _).trans (hreference P.smallestNode)
  have hstartPath : P.start < z.re := geom.path_start.trans_lt hstart
  have hexpU : Real.exp (max U (0 : ℝ)) ≤ Real.exp z.re := by
    rw [P.smallest_log z.re hstartPath] at hsmallestReady
    exact hsmallestReady
  have hUle : U ≤ z.re :=
    (le_max_left U (0 : ℝ)).trans (Real.exp_le_exp.mp hexpU)
  have herror : M.error.value z.re ≤ 1 / 2 := (hU z.re hUle).le
  have hproxyDomain : z ∈ innerProxyDomain geom q := by
    have hroomStart (j : Fin m) : (geom.room sign j).start < z.re := by
      simpa only [geom.common_start] using hstart
    have horder := (geom.room sign q).ordered z.re (hroomStart q)
    have hsideWidth := (geom.room sign q).side_positive z.re (hroomStart q)
    have htopside : (geom.room sign q).good z.re +
        (geom.room sign q).collarWidth z.re < (geom.room sign q).side z.re := by
      linarith [horder.2.1]
    change geom.commonStart < z.re ∧
      ∀ σ, signedHeight σ z < (geom.room σ q).side z.re
    refine ⟨hstart, ?_⟩
    intro σ
    by_cases hσ : σ = sign
    · subst σ
      exact htopq.trans htopside
    · have hσ' : σ = !sign := by cases sign <;> cases σ <;> simp_all
      rw [hσ']
      have hflip : signedHeight (!sign) z = - signedHeight sign z := by
        cases sign <;> simp [signedHeight, lateralSign]
      rw [hflip]
      have hroomStartOpp : (geom.room (!sign) q).start < z.re := by
        rw [geom.common_start]
        exact hstart
      have horderOpp := (geom.room (!sign) q).ordered z.re hroomStartOpp
      have hsideWidthOpp := (geom.room (!sign) q).side_positive z.re hroomStartOpp
      have hcollarOpp := (geom.room (!sign) q).collar_positive z.re hroomStartOpp
      have hgoodOpp := (geom.room (!sign) q).collar_small z.re hroomStartOpp
      have hsidepos : 0 < (geom.room (!sign) q).side z.re := by
        linarith [hgoodOpp.1, horderOpp.2.1]
      linarith
  have hlogone : 1 ≤ P.referenceLog p z.re := by
    have h1L : 1 ≤ L := le_max_right y₀ 1
    have hLD : L ≤ D := le_max_left L _
    exact h1L.trans (hLD.trans (hreference p))
  have hy₀log : y₀ ≤ P.referenceLog p z.re := by
    exact (le_max_left y₀ 1).trans ((le_max_left L _).trans (hreference p))
  have hpoly : (1 + P.referenceLog p z.re) ^ Q.bufferPower ≤
      Real.exp (P.referenceLog p z.re) := by
    simpa only [one_mul] using hy₀ _ hy₀log
  have hbase : 0 < 1 + P.referenceLog p z.re := by linarith
  have hden : 0 < (1 + P.referenceLog p z.re) ^ geom.bufferPower :=
    pow_pos hbase _
  have hpow : (1 + P.referenceLog p z.re) ^ geom.bufferPower ≤
      (1 + P.referenceLog p z.re) ^ Q.bufferPower :=
    pow_le_pow_right₀ (by linarith) (Q.buffer_bound i)
  have hfloor : 1 ≤ Real.exp (P.referenceLog p z.re) /
      (1 + P.referenceLog p z.re) ^ geom.bufferPower := by
    apply (le_div_iff₀ hden).2
    simpa only [one_mul] using hpow.trans hpoly
  have hindex : p.val ≤ q.val + 1 := by omega
  have hlastScale : p = q ∨ p.val = q.val + 1 := Or.inr hlastVal
  have hlocalApprox (j : Fin m) (hjp : j ≤ p) (hjindex : j.val ≤ q.val + 1)
      (hroom : z ∈ (geom.room sign j).domain)
      (htopj : signedHeight sign z < (geom.room sign j).good z.re +
        (geom.room sign j).collarWidth z.re) :
      1 ≤ ((geom.determination sign j).scale p z).re ∧
        ‖M.scale i p z - (geom.determination sign j).scale p z‖ ≤ 1 / 2 := by
    have hret := geom.retained_buffer sign j p z hjp hroom
    change Real.exp (P.referenceLog p z.re) /
      (1 + P.referenceLog p z.re) ^ geom.bufferPower ≤
        ((geom.determination sign j).scale p z).re at hret
    have hreal := hfloor.trans hret
    have happ := M.scale_approximation i q p sign j z hq hlastScale hjindex
      hproxyDomain hheight htopq hroom htopj hfarReady
    exact ⟨hreal, happ.trans herror⟩
  have htopMono (j l : Fin m) (hjl : j ≤ l) :
      (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re ≤
        (geom.room sign l).good z.re + (geom.room sign l).collarWidth z.re := by
    exact (inner_rate_collar_top_strictMono geom sign hstart).monotone hjl
  have hratePosApprox : 1 ≤ ((G.packet i sign).rate p z).re ∧
      ‖M.scale i p z - (G.packet i sign).rate p z‖ ≤ 1 / 2 := by
    rcases (G.packet i sign).cover z hcoupled with hpiece | hcollar
    · obtain ⟨j, hjp, hclosed⟩ := hpiece
      have hjleq : j ≤ q := by
        by_contra hnot
        have hqj : q < j := lt_of_not_ge hnot
        have hjpos : 0 < j.val := by omega
        let prev : Fin m := ⟨j.val - 1, by omega⟩
        have hqprev : q ≤ prev := by
          apply Fin.le_iff_val_le_val.mpr
          dsimp only [prev]
          omega
        have hprevj : prev < j := by
          apply Fin.lt_iff_val_lt_val.mpr
          dsimp only [prev]
          omega
        have htopLower := htopMono q prev hqprev
        have hclosedLower := hclosed.2.1 hjpos
        linarith
      have hjltp : j < p := lt_of_le_of_lt hjleq hq
      have hjindex : j.val ≤ q.val + 1 := by omega
      have hroom := hclosed.1
      have htopj : signedHeight sign z <
          (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re := by
        have hstop := hclosed.2.2 hjltp
        have hw := (geom.room sign j).collar_positive z.re
          (by simpa only [geom.common_start] using hstart)
        linarith
      obtain ⟨hreal, happ⟩ := hlocalApprox j hjp hjindex hroom htopj
      have hlocal := (G.packet i sign).closed_rate_local j hjp p z le_rfl hclosed hcoupled
      have hrate : (G.packet i sign).rate p z =
          (geom.determination sign j).scale p z := hlocal.eq_of_nhds
      rw [hrate]
      exact ⟨hreal, happ⟩
    · obtain ⟨j, hjp, hcollar⟩ := hcollar
      have hjleq : j ≤ q := by
        by_contra hnot
        have hqj : q < j := lt_of_not_ge hnot
        have hsep := inner_rate_collar_top_before_bottom geom sign hstart hqj
        have hcollarLower := (abs_lt.mp hcollar.2).1
        linarith
      let next : Fin m := ⟨j.val + 1,
        Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hjp) p.isLt⟩
      have hjnext : j.val + 1 < m := by
        have := p.isLt
        change j.val < p.val at hjp
        omega
      have hnextval : next.val = j.val + 1 := rfl
      have hnextle : next ≤ p := Nat.succ_le_of_lt hjp
      have hjlt : j < next := by
        apply Fin.lt_iff_val_lt_val.mpr
        simp [next]
      have hjindex : j.val ≤ q.val + 1 := by omega
      have hnextindex : next.val ≤ q.val + 1 := by omega
      have hroomj := hcollar.1
      have htopj : signedHeight sign z <
          (geom.room sign j).good z.re + (geom.room sign j).collarWidth z.re := by
        have hupper := (abs_lt.mp hcollar.2).2
        linarith
      have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
        apply Fin.ext
        simp [next]
      have hroomnext : z ∈ (geom.room sign next).domain := by
        apply geom.entering_overlap sign next (by simp [next])
        simpa only [hprev] using hcollar
      have hsep := inner_rate_collar_top_lt_succ geom sign hjnext hstart
      have hnextEq :
          (⟨j.val + 1, hjnext⟩ : Fin m) = next := by
        apply Fin.ext
        simp [next]
      rw [hnextEq] at hsep
      have hwidthNext := (geom.room sign next).collar_positive z.re
        (by simpa only [geom.common_start] using hstart)
      have htopnext : signedHeight sign z <
          (geom.room sign next).good z.re + (geom.room sign next).collarWidth z.re := by
        have hupper := (abs_lt.mp hcollar.2).2
        linarith
      obtain ⟨hrealj, happj⟩ := hlocalApprox j hjp.le hjindex hroomj htopj
      obtain ⟨hrealnext, happnext⟩ :=
        hlocalApprox next hnextle hnextindex hroomnext htopnext
      obtain ⟨θ, hθ, hθeq⟩ :=
        ((G.packet i sign).joinRule j hjp).real_range z hcollar
      have hrate0 := (G.packet i sign).rate_interpolation j hjp p z le_rfl
        hcollar hcoupled
      have hrate : (G.packet i sign).rate p z =
          (1 - (θ : ℂ)) * (geom.determination sign j).scale p z +
            (θ : ℂ) * (geom.determination sign next).scale p z := by
        rw [hrate0, hθeq]
      have hpos := one_le_re_interpolation hθ hrealj hrealnext
      have happ : ‖M.scale i p z - (G.packet i sign).rate p z‖ ≤ 1 / 2 := by
        have hidentity : M.scale i p z - (G.packet i sign).rate p z =
            (1 - (θ : ℂ)) * (M.scale i p z - (geom.determination sign j).scale p z) +
              (θ : ℂ) * (M.scale i p z - (geom.determination sign next).scale p z) := by
          rw [hrate]
          ring
        rw [hidentity]
        exact norm_interpolation_le_inner_rate hθ happj happnext
      exact ⟨by rw [hrate]; exact hpos, happ⟩
  obtain ⟨hrealRate, hrateApprox⟩ := hratePosApprox
  refine ⟨hrealRate, hrateApprox, ?_⟩
  intro houter
  have htopP : signedHeight sign z <
      (geom.room sign p).good z.re + (geom.room sign p).collarWidth z.re := by
    have hmono := htopMono q p (le_of_lt hq)
    exact htopq.trans_le hmono
  have houterApprox := M.scale_approximation i q p sign p z hq hlastScale hindex
    hproxyDomain hheight htopq houter htopP hfarReady
  calc
    _ = ‖((geom.determination sign p).scale p z - M.scale i p z) +
        (M.scale i p z - (G.packet i sign).rate p z)‖ := by congr 1 <;> ring
    _ ≤ ‖(geom.determination sign p).scale p z - M.scale i p z‖ +
        ‖M.scale i p z - (G.packet i sign).rate p z‖ := norm_add_le _ _
    _ ≤ 1 / 2 + 1 / 2 := add_le_add (by simpa only [norm_sub_rev] using houterApprox.trans herror)
      hrateApprox
    _ = 1 := by norm_num

end Hilbert16.Separation
