import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.InnerBarrierAngle
import Hilbert16.Separation.Pending.InnerGoodImBound
import Hilbert16.ZeroTargets.Pending.TerminalSourceExists
/-! # The free-logarithm barrier on a tail of the members

The barrier of the last free logarithm reads the family's threshold only through its logarithm and gap comparisons,
raised to one level `D` of the family (`terminal_freeLog_barrier_of_ready`). These comparisons are clock-free, so on a
tail of the members of a family with uniform clock-free forward thresholds they are ready from one unit before the cut
on, whatever the level: the barrier holds from the working anchor on, with no shift and no anchor clock. The rate is
the same explicit expression in the common bound and the angle of the control.
Source: `03-separation.tex:435–500,1065–1147,1335–1374`. -/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- On the terminal band the scale of the last free determination is the exponential of the free logarithm. -/
theorem terminal_scale_eq_exp_freeLog' {P : FreePath F} (geometry : AngularGeometry P) {sign : Bool} {j p : Fin m}
    {z : ℂ} (hroom : z ∈ (geometry.room sign j).domain) (lastFree : Fin k) (hlast : F.freeNode lastFree = p) :
    (geometry.determination sign j).scale p z = Complex.exp (P.freeLog z lastFree) := by
  have hdom := geometry.domain_inside sign j hroom
  have hid := (geometry.determination sign j).free_identity z hdom lastFree
  rw [hlast] at hid
  simp only [BandDetermination.scale, hid]

set_option maxHeartbeats 1000000 in
/-- The free-logarithm barrier of the last free node on a tail of the members, from the working anchor on.
Source: `03-separation.tex:435–500,1065–1147,1335–1374`. -/
theorem terminal_freeLog_barrier_tail {R : PacketRequest m n k b} {A : ControlledPacketTests F b R ℕ}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m} (Gfam : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl Gfam) (lastFree : Fin k) (hlast : F.freeNode lastFree = p)
    (forward : A.UniformClockFreeThresholds) :
    ∃ (a₀ : ℝ) (N : ℕ), 0 < a₀ ∧ ∀ i, N ≤ i → ∀ z : ℂ, (A.test i).workingAnchor ≤ z.re →
      (∀ sign, signedHeight sign z ≤ ((A.test i).geometry.room sign p).good z.re) →
      |((A.test i).path.freeLog z lastFree).im| < Real.pi / 2 ∧
      |((A.test i).path.freeLog z lastFree).re - (A.test i).path.referenceLog p z.re| ≤ 1 ∧
      Real.exp (a₀ * z.re) / 2 * (Complex.exp ((A.test i).path.freeLog z lastFree)).re ≤
        (Complex.exp ((A.test i).path.freeLog z lastFree) * Complex.exp ((a₀ : ℂ) * z)).re ∧
      2 ≤ (Complex.exp ((A.test i).path.freeLog z lastFree)).re := by
  classical
  obtain ⟨Cb, hCbdef⟩ : ∃ Cb : ℝ, Cb = max A.commonBound 1 := ⟨_, rfl⟩
  have hCb1 : 1 ≤ Cb := hCbdef ▸ le_max_right _ _
  have hCbpos : 0 < Cb := by linarith
  have hε : 0 < Q.epsilon p := Q.epsilon_positive p
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ,
      K = 4 * Cb / Q.epsilon p + 48 * Cb ^ 2 / Real.pi + 6 := ⟨_, rfl⟩
  obtain ⟨a₀, ha₀def⟩ : ∃ a₀ : ℝ, a₀ = min (Q.epsilon p / (4 * Real.pi))
      (min (Real.pi / (16 * Cb ^ 2)) (1 / (8 * Cb))) := ⟨_, rfl⟩
  have ha₀ : 0 < a₀ := by
    rw [ha₀def]
    exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ha₀1 : a₀ ≤ Q.epsilon p / (4 * Real.pi) := ha₀def ▸ min_le_left _ _
  have ha₀2 : a₀ ≤ Real.pi / (16 * Cb ^ 2) :=
    ha₀def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ha₀3 : a₀ ≤ 1 / (8 * Cb) := ha₀def ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨yK, hyK⟩ := Filter.eventually_atTop.1
    (Hilbert16.Separation.eventually_mul_one_add_pow_le_exp K (Q.polylogPower + 1))
  obtain ⟨y2, hy2⟩ := Filter.eventually_atTop.1
    (Hilbert16.Separation.eventually_mul_one_add_pow_le_exp 2 Q.bufferPower)
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.1
    (A.geometry_error.tends_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ,
      D = max (max (max yK y2) 3) (Real.exp (max U 0)) := ⟨_, rfl⟩
  have hD3 : 3 ≤ D := hDdef ▸ ((le_max_right _ _).trans (le_max_left _ _))
  have hDyK : yK ≤ D := hDdef ▸
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hDy2 : y2 ≤ D := hDdef ▸
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hDU : Real.exp (max U 0) ≤ D := hDdef ▸ le_max_right _ _
  -- only the clock-free comparisons are raised: the barrier reads the logarithms and the gaps
  let H : RateThreshold m :=
    ⟨(A.threshold.comparisons.filter fun e => decide e.1.ClockFree).map fun e => (e.1, max e.2 D)⟩
  have hfree : H.ClockFree := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact of_decide_eq_true (List.mem_filter.mp he₀).2
  have hmap : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
    intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    exact ⟨e₀, (List.mem_filter.mp he₀).1, rfl⟩
  obtain ⟨N, hN⟩ := forward H hfree hmap (R.backstep + 1) le_rfl
  refine ⟨a₀, N, ha₀, ?_⟩
  intro i hi z hz hgood
  let P := (A.test i).path
  let geom := (A.test i).geometry
  have hstart : geom.commonStart < z.re := (A.test i).commonStart_lt_workingAnchor.trans_le hz
  have hstartPath : P.start < z.re := geom.path_start.trans_lt hstart
  have hreadyAt : H.Ready P z.re := hN i hi z.re (by linarith [R.backstep_nonnegative])
  have hbase : ∀ e ∈ A.threshold.comparisons, e.1.ClockFree → max e.2 D ≤ e.1.eval P z.re := by
    intro e he hcf
    exact hreadyAt (e.1, max e.2 D) (List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, decide_eq_true hcf⟩, rfl⟩)
  have hlogD (l : Fin m) : D ≤ P.referenceLog l z.re := by
    obtain ⟨e, he, heq⟩ := A.logarithm_comparisons l
    have h := hbase e he (by rw [heq]; exact True.intro)
    rw [heq] at h
    exact (le_max_right _ _).trans h
  have hgapD (j l : Fin m) (hjl : j < l) :
      D ≤ P.referenceLog j z.re - P.referenceLog l z.re := by
    obtain ⟨e, he, heq⟩ := A.gap_comparisons j l hjl
    have h := hbase e he (by rw [heq]; exact ⟨True.intro, True.intro, True.intro⟩)
    rw [heq] at h
    simp only [RateExpression.eval] at h
    have h' := (le_max_right e.2 D).trans h
    linarith
  have hUle : U ≤ z.re := by
    have hs := hlogD P.smallestNode
    rw [P.smallest_log z.re hstartPath] at hs
    exact (le_max_left U (0 : ℝ)).trans (Real.exp_le_exp.mp (hDU.trans hs))
  have herr : geom.error.value z.re ≤ 1 / 2 :=
    (A.geometry_error_bound i z.re ((A.test i).geometry_backstep.ge.trans hstart.le)).trans (hU z.re hUle).le
  have hC : geom.constant ≤ Cb := (A.geometry_bound i).trans (hCbdef ▸ le_max_left _ _)
  have hf3 : 3 ≤ P.referenceLog p z.re := hD3.trans (hlogD p)
  let f := P.referenceLog p z.re
  have hpoly := hyK f (hDyK.trans (hlogD p))
  obtain ⟨hE1, hE2, hE3⟩ :=
    Hilbert16.Separation.exp_neg_budget hCbpos hε (by linarith) hKdef hpoly
  obtain ⟨sign, j, hh, hjq, hroom, htopj, -⟩ :=
    Hilbert16.ZeroTargets.terminalGood_band_piece geom p hstart hgood
  have hdom := geom.domain_inside sign j hroom
  have hid := (geom.determination sign j).free_identity z hdom lastFree
  rw [hlast] at hid
  have hreal0 := geom.angular_real sign j p z hjq hroom
  rw [hid] at hreal0
  have hreal : |(P.freeLog z lastFree).re - f| ≤ (1 : ℝ) / 2 := hreal0.trans herr
  have hzat := Hilbert16.Separation.atHeight_signedHeight sign z
  have hatroom : atHeight sign z.re (signedHeight sign z) ∈ (geom.room sign j).domain := by
    rw [hzat]
    exact hroom
  have hzim : |z.im| = signedHeight sign z :=
    Hilbert16.Separation.abs_im_eq_signedHeight hh
  have hhC : signedHeight sign z ≤ Cb ^ 2 := by
    rw [← hzim]
    have hb := Hilbert16.Separation.innerGood_im_bound geom p hstart hgood
    exact hb.trans (pow_le_pow_left₀ geom.constant_positive.le hC 2)
  let X : ℝ := Real.exp (-f)
  let B : ℝ := Cb * (1 + f) ^ (Q.polylogPower + 1)
  have hΛ : P.rate p z.re ≤ B := by
    have hrate := Hilbert16.Separation.rate_le_one_add_pow geom (sign := sign) (j := p)
      (l := p) (u := z.re) (by rw [geom.common_start]; exact hstart) hC
      (Q.polylog_bound i) (by linarith)
    simpa [B, f] using hrate
  obtain ⟨μ, -, hψμ, hμerr, hμtilt⟩ := Hilbert16.Separation.band_phase_margin geom hjq hstart
    hatroom hh htopj (hgood sign) herr
    (fun _ => geom.collar_width_quarter sign j z.re (by rw [geom.common_start]; exact hstart))
    (fun hjlt => by linarith [hgapD j p hjlt, hD3])
    hCb1 hC hhC hΛ (Real.exp_pos (-f)).le
    (by rw [Q.epsilon_fixed i p]; exact hE1) hE2 hE3 ha₀
    (by rw [Q.epsilon_fixed i p]; exact ha₀1) ha₀2 ha₀3
  have hψeq : Hilbert16.Separation.signedPhase geom sign j p z.re (signedHeight sign z) =
      lateralSign sign * (P.freeLog z lastFree).im := by
    rw [Hilbert16.Separation.signedPhase, Hilbert16.Separation.atHeight_signedHeight, hid]
  have hψ0 := Hilbert16.Separation.signedPhase_nonnegative geom hatroom hjq hh (herr.trans (by norm_num))
  have hangle := Hilbert16.Separation.proxy_angle_of_margin (Hilbert16.Separation.abs_lateralSign sign)
    (show Complex.exp (P.freeLog z lastFree) = Complex.exp (P.freeLog z lastFree) from rfl)
    (by
      rw [sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (Real.exp_pos (-f)).le)
    (by
      rw [sub_self, norm_zero]
      norm_num)
    hreal hψeq hψ0 hψμ hμerr (by rw [hzim]; exact hμtilt) ha₀
  have hpoly2 := hy2 f (hDy2.trans (hlogD p))
  have hbasePos : 0 < 1 + f := by linarith
  have hfloor : 2 ≤ Real.exp f / (1 + f) ^ Q.bufferPower :=
    (le_div_iff₀ (pow_pos hbasePos _)).2 hpoly2
  have hden : (1 + f) ^ geom.bufferPower ≤ (1 + f) ^ Q.bufferPower :=
    pow_le_pow_right₀ (by linarith) (Q.buffer_bound i)
  have hquot : Real.exp f / (1 + f) ^ Q.bufferPower ≤
      Real.exp f / (1 + f) ^ geom.bufferPower :=
    div_le_div_of_nonneg_left (Real.exp_pos f).le (pow_pos hbasePos _) hden
  have hret := geom.retained_buffer sign j p z hjq hroom
  have hret' : Real.exp f / (1 + f) ^ geom.bufferPower ≤
      ((geom.determination sign j).scale p z).re := by
    simpa [f, FreePath.scale] using hret
  have hscale := terminal_scale_eq_exp_freeLog' geom hroom lastFree hlast
  have hre : 2 ≤ (Complex.exp (P.freeLog z lastFree)).re := by
    rw [← hscale]
    exact hfloor.trans (hquot.trans hret')
  exact ⟨hangle.1, hangle.2.1, hangle.2.2, hre⟩

#print axioms terminal_scale_eq_exp_freeLog'
#print axioms terminal_freeLog_barrier_tail

end Hilbert16.CleanRoom
