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
import Hilbert16.Separation.BarrierAdmission
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.CollarDefects
import Hilbert16.Separation.CoupledGraphs
import Hilbert16.Separation.CutoffEnvelope
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.OuterPacket
import Hilbert16.Separation.ProxyScaleBounds
import Hilbert16.Separation.SourceGeometry
/-!
Growth on a holomorphic proxy domain from the raw coupled growth. The proxy
scale differs from the actual coupled rate by an absolute `o(1)`, which the
retained buffer of the outer scale absorbs; on a safe column every closure
point is a limit of column points of the original coupled domain, except at
a pinched start, which lies on the proxy side.
Source: §3, lines 435–500 and 799–820.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Append a permitted rate threshold whose readiness implies packet
readiness to a coupled far threshold. -/
noncomputable def appendRateThreshold (base : CoupledFarThreshold G) (H : RateThreshold m)
    (hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) :
    CoupledFarThreshold G where
  threshold := ⟨base.threshold.comparisons ++ H.comparisons⟩
  expressions := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact base.expressions e he
    · exact hH e he
  packet_ready := fun i u h => base.packet_ready i u (fun e he => h e (List.mem_append_left _ he))

theorem appendRateThreshold_ready {base : CoupledFarThreshold G} {H : RateThreshold m}
    {hH : ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1} {i : ι} {u : ℝ}
    (h : (appendRateThreshold base H hH).threshold.Ready (A.test i).path u) :
    base.threshold.Ready (A.test i).path u ∧ H.Ready (A.test i).path u :=
  ⟨fun e he => h e (List.mem_append_left _ he), fun e he => h e (List.mem_append_right _ he)⟩

/-- Closure points of a proxy domain lie after the original common start. -/
theorem commonStart_le_of_mem_closure_proxy (B : CoupledProxyFamily G) {i : ι} {z : ℂ}
    (hz : z ∈ closure (B.domain i)) : (A.test i).geometry.commonStart ≤ z.re := by
  have hsub : B.domain i ⊆ {w : ℂ | (A.test i).geometry.commonStart ≤ w.re} := by
    rintro w ⟨sign, hw⟩
    obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hw
    have := hband.1
    rw [(A.test i).geometry.common_start] at this
    exact this.le
  exact closure_minimal hsub (isClosed_le continuous_const Complex.continuous_re) hz

/-- Near a column far out, the proxy outer scale and logarithm have real
parts at least one on the closure of the proxy domain. -/
theorem proxy_scale_and_log_re_ge_one_of_mem_closure (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) {Ub T : ℝ}
    (hUb : ∀ v, Ub ≤ v → B.error.value v < 1 ∧ A.geometry_error.value v < 1 / 2)
    (hT : 3 ≤ T)
    (hTbuf : ∀ f : ℝ, T ≤ f → 0 * f + 2 ≤ 1 * Real.exp f / (1 * (1 + f) ^ Q.bufferPower))
    {i : ι} {z : ℂ} (hz : z ∈ closure (B.domain i)) (hzU : Ub < z.re)
    (hzT : T < (A.test i).path.referenceLog p z.re) :
    1 ≤ (B.scale i p z).re ∧ 1 ≤ (B.logarithm i p z).re := by
  set V : Set ℂ := {w : ℂ | Ub < w.re ∧ T < (A.test i).path.referenceLog p w.re} with hV
  have hVopen : IsOpen V := by
    have hc : Continuous fun w : ℂ => (A.test i).path.referenceLog p w.re :=
      ((A.test i).path.referenceLog_smooth p).continuous.comp Complex.continuous_re
    exact (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_const hc)
  have hzV : z ∈ V := ⟨hzU, hzT⟩
  have hcl : z ∈ closure (B.domain i ∩ V) := by
    have := hVopen.inter_closure ⟨hzV, hz⟩
    rwa [inter_comm] at this
  have hsub : closure (B.domain i ∩ V) ⊆ closure (B.domain i) := closure_mono inter_subset_left
  have hscont : ContinuousOn (fun w => (B.scale i p w).re) (closure (B.domain i)) :=
    Complex.continuous_re.comp_continuousOn (B.scale_holomorphic i p le_rfl).continuousOn
  have hlcont : ContinuousOn (fun w => (B.logarithm i p w).re) (closure (B.domain i)) :=
    Complex.continuous_re.comp_continuousOn
      (B.logarithm_holomorphic i p (Or.inl le_rfl)).continuousOn
  have hpoint : ∀ w ∈ B.domain i ∩ V, 1 ≤ (B.scale i p w).re ∧ 1 ≤ (B.logarithm i p w).re := by
    rintro w ⟨hw, hwU, hwT⟩
    obtain ⟨herrB, herrA⟩ := hUb w.re hwU.le
    set f := (A.test i).path.referenceLog p w.re with hf
    have hbuf := proxy_scale_re_ge_buffer_sub_error B le_rfl hw
    have hf1 : 0 ≤ f := by linarith
    have hpowle : (1 + f) ^ (A.test i).geometry.bufferPower ≤ (1 + f) ^ Q.bufferPower :=
      pow_le_pow_right₀ (by linarith) (Q.buffer_bound i)
    have h2 := hTbuf f hwT.le
    have h3 : Real.exp f / (1 + f) ^ Q.bufferPower ≤
        Real.exp f / (1 + f) ^ (A.test i).geometry.bufferPower :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpowle
    have hlog := proxy_logarithm_re_lower B le_rfl hw
    have hcutw : (A.test i).workingAnchor - R.backstep ≤ w.re := by
      obtain ⟨sign, hw'⟩ := hw
      obtain ⟨j, _, hband, _⟩ := (B.narrowing i).coupled_subset sign hw'
      exact (A.test i).cut_le_re_of_mem_room hband
    have herrG : (A.test i).geometry.error.value w.re ≤ 1 / 2 :=
      (A.geometry_error_bound i w.re hcutw).trans herrA.le
    constructor
    · change Real.exp f / (1 + f) ^ (A.test i).geometry.bufferPower - B.error.value w.re ≤ _ at hbuf
      simp only [zero_mul, zero_add, one_mul] at h2
      linarith
    · linarith
  constructor
  · exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const
      ((hscont z (hsub hcl)).mono (inter_subset_left.trans subset_closure)) (fun w hw => (hpoint w hw).1)
  · exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const
      ((hlcont z (hsub hcl)).mono (inter_subset_left.trans subset_closure)) (fun w hw => (hpoint w hw).2)

/-- A closure point at the height of the narrowed outer side where the proxy
barrier is continuous is a zero of its real part: it is a limit of side
points at later columns. -/
theorem proxy_x_eq_zero_of_side_height (B : CoupledProxyFamily G) {i : ι} {sign : Bool}
    {z : ℂ} (hz : z ∈ closure (coupledDomain (B.narrowing i).geometry sign p))
    (hside : signedHeight sign z = ((B.narrowing i).geometry.room sign p).side z.re)
    (hcont : ContinuousAt (B.x i) z) : B.x i z = 0 := by
  set geometry := (B.narrowing i).geometry with hgeom
  have hu : geometry.commonStart ≤ z.re := (closure_coupledDomain_subset geometry sign p hz).1
  set y : ℝ → ℂ := fun t => atHeight sign (z.re + t) ((geometry.room sign p).side (z.re + t))
    with hy
  have hyc : Continuous y := by
    have hs : Continuous fun t : ℝ => (geometry.room sign p).side (z.re + t) :=
      (geometry.room sign p).continuous_side.comp (continuous_const.add continuous_id)
    simp only [hy, atHeight]
    fun_prop
  have hy0 : y 0 = z := by
    simp only [hy, add_zero]
    rw [← hside]
    exact atHeight_signedHeight sign z
  have htend : Tendsto y (𝓝[>] 0) (𝓝 z) := by
    rw [← hy0]; exact (hyc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ), B.x i (y t) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hstart : geometry.commonStart < z.re + t := by linarith
    have hcl : y t ∈ closure (coupledDomain geometry sign p) :=
      atHeight_mem_closure_coupledDomain geometry sign p hstart
        ((lower_root_lt_side geometry sign p hstart).le) le_rfl
    have hdef := B.side_defining i sign (y t) hcl
    have heq := geometry.side_equation sign p (z.re + t)
      (by rw [geometry.common_start]; exact hstart)
    change (B.barrier i (y t)).re = 0
    unfold CoupledProxyFamily.barrier
    rw [← hdef]
    exact heq
  have hlim := hcont.tendsto.comp htend
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hzero.mono fun t ht => ht.symm))

theorem continuous_logPlusNorm : Continuous logPlusNorm := by
  unfold logPlusNorm
  exact (continuous_const.max continuous_norm).log fun z =>
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

/-- The full proxy domain is the union of its two lateral domains. -/
theorem proxy_domain_eq_union (B : CoupledProxyFamily G) (i : ι) :
    B.domain i = coupledDomain (B.narrowing i).geometry true p ∪
      coupledDomain (B.narrowing i).geometry false p := by
  ext z
  constructor
  · rintro ⟨sign, hz⟩
    cases sign
    · exact Or.inr hz
    · exact Or.inl hz
  · rintro (hz | hz)
    · exact ⟨true, hz⟩
    · exact ⟨false, hz⟩

/-- A safe column of the original coupled domain gives the proxy bound on
the entire column of the proxy closure. Column points between the narrowed
edges are original coupled points, where the proxy value and scale are the
limits of the actual ones; a pinched start lies on the proxy side.
Source: 03-separation.tex:461–500. -/
theorem proxy_column_bound (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    {Ub T Craw Cs : ℝ}
    (hUb : ∀ v, Ub ≤ v → B.error.value v < 1 ∧ A.geometry_error.value v < 1 / 2)
    (hT : 3 ≤ T)
    (hTbuf : ∀ f : ℝ, T ≤ f → 0 * f + 2 ≤ 1 * Real.exp f / (1 * (1 + f) ^ Q.bufferPower))
    (hCraw : 0 ≤ Craw) (hCs : 0 ≤ Cs) {i : ι} {u : ℝ}
    (hu : (A.test i).geometry.commonStart < u) (huU : Ub < u)
    (huT : T < (A.test i).path.referenceLog p u)
    (hwin : (A.test i).workingAnchor - R.backstep < u)
    (hBready : B.far.threshold.Ready (A.test i).path u)
    (hcol : ∀ sign z, z ∈ coupledDomain (A.test i).geometry sign p → z.re = u →
      logPlusNorm ((G.packet i sign).value z) ≤ Craw * ((G.packet i sign).rate p z).re)
    (hside : ∀ z ∈ frontier (B.domain i), B.x i z = 0 → z.re = u →
      logPlusNorm (B.value i z) ≤ Cs * (B.scale i p z).re) :
    ∀ z ∈ closure (B.domain i), z.re = u →
      logPlusNorm (B.value i z) ≤ (2 * Craw + Cs) * (B.scale i p z).re := by
  intro z hz hre
  have hone {w : ℂ} (hw : w ∈ closure (B.domain i)) (hwre : w.re = u) :=
    proxy_scale_and_log_re_ge_one_of_mem_closure Q B hUb hT hTbuf hw (by rw [hwre]; exact huU)
      (by rw [hwre]; exact huT)
  have hz1 := hone hz hre
  have hvalc : ContinuousOn (fun w => logPlusNorm (B.value i w))
      (closure (fullCoupledDomain (B.narrowing i).geometry p) ∩
        {w | (A.test i).workingAnchor - R.backstep ≤ w.re ∧
          B.far.threshold.Ready (A.test i).path w.re}) :=
    continuous_logPlusNorm.comp_continuousOn (B.value_continuous i)
  have hscont : ContinuousOn (fun w => (B.scale i p w).re) (closure (B.domain i)) :=
    Complex.continuous_re.comp_continuousOn (B.scale_holomorphic i p le_rfl).continuousOn
  set geometry := (B.narrowing i).geometry with hgeom
  rw [proxy_domain_eq_union B i, closure_union] at hz
  obtain ⟨sign, hzs⟩ : ∃ sign, z ∈ closure (coupledDomain geometry sign p) := by
    rcases hz with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  have hsubB : closure (coupledDomain geometry sign p) ⊆ closure (B.domain i) :=
    closure_mono fun w hw => ⟨sign, hw⟩
  have hstart' : geometry.commonStart ≤ u := by
    rw [← hre]; exact (closure_coupledDomain_subset geometry sign p hzs).1
  have hpos : 0 < (B.scale i p z).re := by linarith [hz1.1]
  by_cases hlt : (geometry.room sign (rootIndex p)).lower u < (geometry.room sign p).side u
  · have hzcol := closure_coupledDomain_column_subset geometry sign p hlt hzs hre
    have hslice_sub : columnSlice geometry sign p u ⊆ closure (B.domain i) :=
      (columnSlice_subset_closure geometry sign p hstart').trans hsubB
    -- the bound on the open column slice
    have hslice : ∀ w ∈ columnSlice geometry sign p u,
        logPlusNorm (B.value i w) ≤ 2 * Craw * (B.scale i p w).re := by
      intro w hw
      obtain ⟨hwre, hwlow, hwside⟩ := hw
      have hwcl : w ∈ closure (coupledDomain geometry sign p) :=
        columnSlice_subset_closure geometry sign p hstart' ⟨hwre, hwlow, hwside⟩
      -- the point is an original coupled point
      have horigcl : closure (coupledDomain geometry sign p) ⊆
          closure (coupledDomain (A.test i).geometry sign p) :=
        closure_mono ((B.narrowing i).coupled_subset sign)
      set h := signedHeight sign w with hh
      have hmid (t : ℝ) (ht1 : (geometry.room sign (rootIndex p)).lower u < t)
          (ht2 : t < (geometry.room sign p).side u) :
          ((A.test i).geometry.room sign (rootIndex p)).lower u ≤ t ∧
            t ≤ ((A.test i).geometry.room sign p).side u := by
        have hm : atHeight sign u t ∈ closure (coupledDomain (A.test i).geometry sign p) :=
          horigcl (columnSlice_subset_closure geometry sign p hstart'
            ⟨atHeight_re sign u t, by rw [signedHeight_atHeight]; exact ht1,
              by rw [signedHeight_atHeight]; exact ht2⟩)
        obtain ⟨_, h1, h2⟩ := closure_coupledDomain_subset (A.test i).geometry sign p hm
        rw [atHeight_re, signedHeight_atHeight] at h1 h2
        exact ⟨h1, h2⟩
      have hl := (hmid ((geometry.room sign (rootIndex p)).lower u / 2 + h / 2)
        (by linarith) (by linarith)).1
      have hs := (hmid (h / 2 + (geometry.room sign p).side u / 2)
        (by linarith) (by linarith)).2
      have hwu : (A.test i).geometry.commonStart < w.re := by rw [hwre]; exact hu
      have hworig : w ∈ coupledDomain (A.test i).geometry sign p := by
        rw [mem_coupledDomain_iff (A.test i).geometry hwu, hwre]
        constructor <;> linarith
      -- the proxy value is the actual value at the point
      have hopen := Q.domains_open i sign
      set W : Set ℂ := {y : ℂ | (A.test i).workingAnchor - R.backstep < y.re} with hW
      have hWopen : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
      have hwW : w ∈ W := by change _ < w.re; rw [hwre]; exact hwin
      have hwclW : w ∈ closure (coupledDomain geometry sign p ∩ W) := by
        have := hWopen.inter_closure ⟨hwW, hwcl⟩
        rwa [inter_comm] at this
      have hnebot : (𝓝[coupledDomain geometry sign p ∩ W] w).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp hwclW
      have hpacketc : ContinuousAt (G.packet i sign).value w :=
        ((G.packet i sign).smooth w hworig
          ⟨by rw [hwre]; exact hwin.le, by rw [hwre]; exact B.far.packet_ready i u hBready⟩).continuousAt
      have hBc : ContinuousWithinAt (B.value i) (coupledDomain geometry sign p ∩ W) w :=
        (B.value_continuous i w ⟨hsubB hwcl, by rw [hwre]; exact hwin.le,
          by rw [hwre]; exact hBready⟩).mono
          (fun y hy => ⟨subset_closure ⟨sign, hy.1⟩, le_of_lt hy.2, B.ready i y ⟨sign, hy.1⟩⟩)
      have hvaleq : B.value i w = (G.packet i sign).value w := by
        refine tendsto_nhds_unique hBc ?_
        exact (hpacketc.continuousWithinAt.tendsto).congr' (eventually_nhdsWithin_of_forall
          fun y hy => (B.value_on i sign hy.1).symm)
      -- the actual rate is at most the proxy scale plus one
      set V : Set ℂ := {y : ℂ | Ub < y.re} with hV
      have hVopen : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
      have hwV : w ∈ V := by change Ub < w.re; rw [hwre]; exact huU
      have hwcl' : w ∈ closure (coupledDomain geometry sign p ∩ V) := by
        have := hVopen.inter_closure ⟨hwV, hwcl⟩
        rwa [inter_comm] at this
      have hratec : ContinuousAt (fun y => ((G.packet i sign).rate p y).re) w :=
        Complex.continuous_re.continuousAt.comp
          (((G.packet i sign).rate_smooth p le_rfl).continuousOn.continuousAt
            (hopen.mem_nhds hworig))
      have hrate : ((G.packet i sign).rate p w).re ≤ (B.scale i p w).re + 1 := by
        apply ContinuousWithinAt.closure_le hwcl' hratec.continuousWithinAt
          (((hscont w (hsubB hwcl)).mono
            (fun y hy => subset_closure ⟨sign, hy.1⟩)).add continuousWithinAt_const)
        rintro y ⟨hy, hyV⟩
        show ((G.packet i sign).rate p y).re ≤ (B.scale i p y).re + 1
        have hyfull : y ∈ B.domain i := ⟨sign, hy⟩
        have happrox := B.scale_approximation i p y le_rfl hyfull
        have herr := (hUb y.re (le_of_lt hyV)).1
        rw [B.rate_on i sign p le_rfl hy] at happrox
        have hre' := (abs_le.mp ((Complex.abs_re_le_norm _).trans happrox)).1
        simp only [Complex.sub_re] at hre'
        linarith
      have hw1 := (hone (hsubB hwcl) hwre).1
      have hraw := hcol sign w hworig hwre
      rw [hvaleq]
      nlinarith
    have hbound : logPlusNorm (B.value i z) ≤ 2 * Craw * (B.scale i p z).re :=
      ContinuousWithinAt.closure_le (f := fun w => logPlusNorm (B.value i w))
        (g := fun w => 2 * Craw * (B.scale i p w).re) hzcol
        ((hvalc z ⟨hsubB hzs, by rw [hre]; exact hwin.le, by rw [hre]; exact hBready⟩).mono
          (fun w hw => ⟨hslice_sub hw, by rw [hw.1]; exact hwin.le, by rw [hw.1]; exact hBready⟩))
        (continuousWithinAt_const.mul ((hscont z (hsubB hzs)).mono hslice_sub)) hslice
    nlinarith
  · -- a pinched start lies on the proxy side
    obtain ⟨_, hzg1, hzg2⟩ := closure_coupledDomain_subset geometry sign p hzs
    rw [hre] at hzg1 hzg2
    have hzside : signedHeight sign z = (geometry.room sign p).side z.re := by
      rw [hre]; push_neg at hlt; linarith
    have hlogpos : 0 < (B.logarithm i p z).re := by linarith [hz1.2]
    have hcont : ContinuousAt (B.x i) z :=
      Complex.continuous_re.continuousAt.comp
        (differentiableAt_proxy_barrier_of_log_re_pos_of_mem_closure B (hsubB hzs)
          hlogpos).continuousAt
    have hx0 := proxy_x_eq_zero_of_side_height B hzs hzside hcont
    have hnot : z ∉ B.domain i := fun hzd => by
      have := B.positive i z hzd
      change 0 < B.x i z at this
      linarith
    have hfront : z ∈ frontier (B.domain i) := by
      have hopenD : IsOpen (B.domain i) := B.domain_open i
      rw [hopenD.frontier_eq]; exact ⟨hsubB hzs, hnot⟩
    have := hside z hfront hx0 hre
    nlinarith

/-- At the root index the coupled value is the raw root packet on the whole
coupled domain, with its actual band rate. -/
theorem root_coupled_value_rate (Q : CoupledQuantitativeControl G) (hp : p.val = 0)
    {i : ι} {sign : Bool} {z : ℂ} (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    z ∈ ((A.test i).geometry.room sign p).domain ∧
    (G.packet i sign).value z =
      ((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z ∧
    (G.packet i sign).rate p z = ((A.test i).geometry.determination sign p).scale p z := by
  obtain ⟨j, hjp, hband, _⟩ := id hz
  have hjeq : j = p := Fin.ext (by have : j.val ≤ p.val := hjp; omega)
  subst hjeq
  have hint : z ∈ coupledInterior (A.test i).geometry sign j j :=
    ⟨hband, fun h => absurd h (by omega), fun h => absurd h (lt_irrefl _)⟩
  refine ⟨hband, ?_, (G.packet i sign).rate_piece j le_rfl j z le_rfl hint hz⟩
  rw [(G.packet i sign).interior_identity j le_rfl z hint hz hwin]
  have hbelow : z ∈ ((A.test i).geometry.room sign j).belowSide :=
    ⟨hband, (coupledDomain_below_outer_side _ hz).le⟩
  have hdom : z ∈ (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
    (G.bounds.coverage i z hwin).1 sign _ (Or.inl ⟨j, _, rfl, Q.raw_labels sign j le_rfl, hbelow⟩)
  exact outer_formula_jet_nil_eq_raw (E i) sign j ell ((G.packet i sign).piece j le_rfl)
    ⟨hband, hdom⟩

/-- At the root index the raw packet bounds are already the coupled growth,
with no backstep beyond the window start. -/
noncomputable def rootCoupledGrowth (Q : CoupledQuantitativeControl G) (hp : p.val = 0) :
    CoupledGrowth G where
  constant := G.bounds.constant
  constant_positive := G.bounds.constant_positive
  backstep := 0
  backstep_nonnegative := le_rfl
  threshold := G.bounds.threshold
  threshold_expressions := G.bounds.threshold_expressions
  source_ready := fun _ _ h => h
  growth := by
    intro i sign z hstart hz hready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re := ⟨by linarith, hready⟩
    obtain ⟨hband, hval, hrate⟩ := root_coupled_value_rate Q hp hz hwin
    have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
      ⟨hband, (coupledDomain_below_outer_side _ hz).le⟩
    rw [hval, hrate]
    exact G.bounds.raw_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨⟨hbelow, hwin⟩, Or.inl ⟨p, _, rfl, Q.raw_labels sign p le_rfl, hbelow⟩⟩
  side_growth := by
    intro i sign z hstart hz hnear hready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re := ⟨by linarith, hready⟩
    obtain ⟨_, hval, hrate⟩ := root_coupled_value_rate Q hp hz hwin
    rw [hval, hrate]
    exact G.bounds.side_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨hnear, hwin⟩
      (Or.inl ⟨p, _, rfl, Q.raw_labels sign p le_rfl, BandRoom.fringe_subset_belowSide _ hnear⟩)
  safe_columns := by
    intro i a hstart hstarts hready
    have hpath : (A.test i).geometry.commonStart < a := by
      have h := hstarts true p
      rw [(A.test i).geometry.common_start] at h
      exact h
    obtain ⟨u, hu, hsafe⟩ := G.bounds.safe_columns i a hpath hready
    refine ⟨u, hu, ?_⟩
    intro sign z hz hre hzready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re :=
      ⟨by linarith [hu.1], hzready⟩
    obtain ⟨hband, hval, hrate⟩ := root_coupled_value_rate Q hp hz hwin
    have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
      ⟨hband, (coupledDomain_below_outer_side _ hz).le⟩
    rw [hval, hrate]
    exact hsafe.growth sign p (prefixCoefficients ell p) [] Q.zeroth z hbelow hre hwin
      (Or.inl ⟨p, _, rfl, Q.raw_labels sign p le_rfl, hbelow⟩)

theorem enteringExceptional_nonneg' {m k : ℕ} {F : FlagSignature m k}
    (P : FreePath F) (j : Fin m) : 0 ≤ P.enteringExceptional j := by
  unfold FreePath.enteringExceptional
  split_ifs with hj
  · unfold FreePath.exceptional
    split <;> rename_i hanchor
    · norm_num
    · exact Real.log_nonneg (by linarith [P.uncapped_positive _ _ hanchor])
  · exact le_rfl

/-- Proxy growth at positive depth from raw coupled growth and a proxy side
bound. The proxy scale differs from the actual rate by less than one, which the
outer buffer absorbs; safe columns transfer by `proxy_column_bound`. The proxy
backstep is at least one, so its columns lie strictly inside the window.
Source: 03-separation.tex:435–500, 799–820, 1376–1394. -/
theorem coupledProxyGrowth_of_raw (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
    (raw : CoupledGrowth G) (hpos : 0 < p.val)
    (farS : CoupledFarThreshold G) {Cs : ℝ} (hCs : 0 ≤ Cs)
    (hside : ∀ i z, z ∈ frontier (B.domain i) → B.x i z = 0 →
      farS.threshold.Ready (A.test i).path z.re →
      (A.test i).workingAnchor - R.backstep + raw.backstep ≤ z.re →
      (A.test i).workingAnchor - R.backstep < z.re →
      logPlusNorm (B.value i z) ≤ Cs * (B.scale i p z).re) :
    Nonempty (CoupledProxyGrowth G B) := by
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp
    ((B.error.tends_zero.eventually (gt_mem_nhds one_pos)).and
      (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  obtain ⟨T0, hT01, hT0⟩ := exists_exp_div_pow_ge_affine 1 1 0 2 Q.bufferPower one_pos one_pos
  set T := T0 + 3 with hTdef
  have hT : 3 ≤ T := by linarith
  have hTbuf : ∀ f : ℝ, T ≤ f → 0 * f + 2 ≤ 1 * Real.exp f / (1 * (1 + f) ^ Q.bufferPower) :=
    fun f hf => hT0 f (by linarith)
  let base0 := combineCoupledFarThreshold B.far farS
  let base1 := appendRateThreshold base0 raw.threshold raw.threshold_expressions
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor base1 (Ub + 1)
  let far := enlargeCoupledFarThreshold floor (T + 1)
  have hreadyFacts : ∀ i u, far.threshold.Ready (A.test i).path u →
      (B.far.threshold.Ready (A.test i).path u ∧ farS.threshold.Ready (A.test i).path u ∧
        raw.threshold.Ready (A.test i).path u) ∧
      ((A.test i).path.start ≤ u → Ub + 1 < u) ∧
      T + 1 ≤ (A.test i).path.referenceLog p u := by
    intro i u h
    have hfl := raiseComparisonThreshold_ready_base h
    have h1 := appendRateThreshold_ready (hfloorBase i u hfl)
    have h0 := combineCoupledFarThreshold_ready h1.1
    refine ⟨⟨h0.1, h0.2, h1.2⟩, fun hs => hfloor i u hs hfl, ?_⟩
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have hl := raiseComparisonThreshold_level h he
    rw [hexpr] at hl
    exact hl
  set Craw := raw.constant with hCraw
  have hCraw0 : 0 < Craw := raw.constant_positive
  set C := 2 * Craw + Cs + 1 with hC
  have hCpos : 0 < C := by positivity
  have hUb' : ∀ v, Ub ≤ v → B.error.value v < 1 ∧ A.geometry_error.value v < 1 / 2 :=
    fun v hv => hUb v hv
  have hone : ∀ i z, z ∈ closure (B.domain i) → far.threshold.Ready (A.test i).path z.re →
      1 ≤ (B.scale i p z).re := by
    intro i z hz hready
    obtain ⟨_, hfl, hfp⟩ := hreadyFacts i z.re hready
    have hstart := commonStart_le_of_mem_closure_proxy B hz
    have hU := hfl ((A.test i).geometry.path_start.trans hstart)
    exact (proxy_scale_and_log_re_ge_one_of_mem_closure Q B hUb' hT hTbuf hz (by linarith)
      (by linarith)).1
  refine ⟨{
    far := far
    proxy_ready := fun i u h => (hreadyFacts i u h).1.1
    backstep := max raw.backstep 1
    backstep_nonnegative := le_max_of_le_left raw.backstep_nonnegative
    backstep_root := fun h => absurd h (by omega)
    backstep_pos := fun _ => le_max_right _ _
    constant := C
    constant_positive := hCpos
    growth := ?_
    side_growth := ?_
    safe_columns := ?_ }⟩
  · intro i z hz hready hb
    obtain ⟨sign, hzs⟩ := id hz
    have hzo := (B.narrowing i).coupled_subset sign hzs
    obtain ⟨⟨_, _, hraw⟩, hfl, _⟩ := hreadyFacts i z.re hready
    have hb' : (A.test i).workingAnchor - R.backstep + raw.backstep ≤ z.re := by
      linarith [le_max_left raw.backstep 1]
    have hgrowth := raw.growth i sign z hb' hzo hraw
    rw [← B.value_on i sign hzs] at hgrowth
    have hstart := commonStart_le_of_mem_closure_proxy B (subset_closure hz)
    have hU := hfl ((A.test i).geometry.path_start.trans hstart)
    have happrox := B.scale_approximation i p z le_rfl hz
    rw [B.rate_on i sign p le_rfl hzs] at happrox
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans happrox)).1
    simp only [Complex.sub_re] at hre
    have herr := (hUb' z.re (by linarith)).1
    have h1 := hone i z (subset_closure hz) hready
    have hD := enteringExceptional_nonneg' (A.test i).path p
    have hrate : ((G.packet i sign).rate p z).re ≤ (B.scale i p z).re + 1 := by linarith
    calc logPlusNorm (B.value i z) ≤ Craw * ((G.packet i sign).rate p z).re +
          Craw * (A.test i).path.enteringExceptional p := hgrowth
      _ ≤ C * (B.scale i p z).re + C * (A.test i).path.enteringExceptional p := by
          nlinarith
  · intro i z hzf hx hready hb
    have hbound := hside i z hzf hx (hreadyFacts i z.re hready).1.2.1
      (by linarith [le_max_left raw.backstep 1])
      (by linarith [le_max_right raw.backstep 1])
    have h1 := hone i z (frontier_subset_closure hzf) hready
    nlinarith
  · intro i a ha hreadyI
    have hab : (A.test i).workingAnchor - R.backstep + raw.backstep ≤ a := by
      linarith [le_max_left raw.backstep 1]
    have hwa : (A.test i).workingAnchor - R.backstep + 1 ≤ a := by
      linarith [le_max_right raw.backstep 1]
    have chosen : ∃ u ∈ Set.Icc a (a + R.safeIntervalLength),
        (A.test i).geometry.commonStart < u ∧
        ∀ sign z, z ∈ coupledDomain (A.test i).geometry sign p → z.re = u →
          raw.threshold.Ready (A.test i).path z.re →
          logPlusNorm ((G.packet i sign).value z) ≤ raw.constant * ((G.packet i sign).rate p z).re := by
      by_cases hp : p.val = 0
      · -- The first band has no entering cost, so ordinary growth suffices at the right endpoint.
        have hl := R.safeIntervalLength_positive
        refine ⟨a + R.safeIntervalLength, ⟨by linarith, le_rfl⟩,
          by linarith [raw.backstep_nonnegative], ?_⟩
        intro sign z hz hre hr
        have hg := raw.growth i sign z (by linarith) hz hr
        simpa [FreePath.enteringExceptional, hp] using hg
      · have hca : (A.test i).geometry.commonStart < a := by
          linarith [(A.test i).geometry_backstep]
        obtain ⟨u, hu, hcol⟩ := raw.safe_columns i a hab
          (fun sign j => by rw [(A.test i).geometry.common_start]; exact hca)
          (fun v hv => (hreadyFacts i v (hreadyI v hv)).1.2.2)
        exact ⟨u, hu, hca.trans_le hu.1, hcol⟩
    obtain ⟨u, hu, hcu, hcol⟩ := chosen
    refine ⟨u, hu, ?_⟩
    have hreadyu := hreadyI u hu
    obtain ⟨⟨_, hS, hrawu⟩, hfl, hfp⟩ := hreadyFacts i u hreadyu
    have hU := hfl ((A.test i).geometry.path_start.trans hcu.le)
    have hbound := proxy_column_bound Q B hUb' hT hTbuf hCraw0.le hCs hcu (by linarith)
      (by linarith) (by linarith [hu.1]) (hreadyFacts i u hreadyu).1.1
      (fun sign z hz hre => hcol sign z hz hre (by rw [hre]; exact hrawu))
      (fun z hzf hx hre => hside i z hzf hx (by rw [hre]; exact hS)
        (by rw [hre]; linarith [hu.1]) (by rw [hre]; linarith [hu.1]))
    intro z hz hre
    have h1 := hone i z hz (by rw [hre]; exact hreadyu)
    have := hbound z hz hre
    nlinarith

/-- At the root index the growth bound carries no exceptional term, so it
extends from the proxy domain to its closure strictly inside the window, in
particular to the proxy side there. Every proxy point is far ready, hence packet
ready. Source: 03-separation.tex:435–500,1376–1394. -/
theorem exists_root_proxy_side_growth (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) (hp : p.val = 0) :
    ∃ (farS : CoupledFarThreshold G) (Cs : ℝ), 0 ≤ Cs ∧
      ∀ i z, z ∈ frontier (B.domain i) → B.x i z = 0 →
        farS.threshold.Ready (A.test i).path z.re →
        (A.test i).workingAnchor - R.backstep < z.re →
        logPlusNorm (B.value i z) ≤ Cs * (B.scale i p z).re := by
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp
    ((B.error.tends_zero.eventually (gt_mem_nhds one_pos)).and
      (A.geometry_error.tends_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  obtain ⟨T0, hT01, hT0⟩ := exists_exp_div_pow_ge_affine 1 1 0 2 Q.bufferPower one_pos one_pos
  set T := T0 + 3 with hTdef
  have hT : 3 ≤ T := by linarith
  have hTbuf : ∀ f : ℝ, T ≤ f → 0 * f + 2 ≤ 1 * Real.exp f / (1 * (1 + f) ^ Q.bufferPower) :=
    fun f hf => hT0 f (by linarith)
  obtain ⟨floor, hfloorBase, hfloor⟩ := exists_coupled_threshold_real_floor B.far (Ub + 1)
  set K := G.bounds.constant with hK
  have hK0 : 0 < K := G.bounds.constant_positive
  refine ⟨enlargeCoupledFarThreshold floor (T + 1), 2 * K, by positivity, ?_⟩
  intro i z hzf _ hready hzw
  have hz := frontier_subset_closure hzf
  have hfl := raiseComparisonThreshold_ready_base hready
  have hstart := commonStart_le_of_mem_closure_proxy B hz
  have hU := hfloor i z.re ((A.test i).geometry.path_start.trans hstart) hfl
  have hfp : T + 1 ≤ (A.test i).path.referenceLog p z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have hl := raiseComparisonThreshold_level hready he
    rw [hexpr] at hl
    exact hl
  set V : Set ℂ := {w : ℂ | (Ub < w.re ∧ T < (A.test i).path.referenceLog p w.re) ∧
    (A.test i).workingAnchor - R.backstep < w.re} with hV
  have hVopen : IsOpen V := by
    have hc : Continuous fun w : ℂ => (A.test i).path.referenceLog p w.re :=
      ((A.test i).path.referenceLog_smooth p).continuous.comp Complex.continuous_re
    exact ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const hc)).inter (isOpen_lt continuous_const Complex.continuous_re)
  have hzV : z ∈ V := ⟨⟨by linarith, by linarith⟩, hzw⟩
  have hcl : z ∈ closure (B.domain i ∩ V) := by
    have := hVopen.inter_closure ⟨hzV, hz⟩
    rwa [inter_comm] at this
  have hsub : B.domain i ∩ V ⊆ closure (B.domain i) := inter_subset_left.trans subset_closure
  have hsubW : B.domain i ∩ V ⊆ closure (fullCoupledDomain (B.narrowing i).geometry p) ∩
      {w | (A.test i).workingAnchor - R.backstep ≤ w.re ∧
        B.far.threshold.Ready (A.test i).path w.re} :=
    fun w hw => ⟨subset_closure hw.1, le_of_lt hw.2.2, B.ready i w hw.1⟩
  have hvalc := continuous_logPlusNorm.comp_continuousOn (B.value_continuous i)
  have hscont : ContinuousOn (fun w => (B.scale i p w).re) (closure (B.domain i)) :=
    Complex.continuous_re.comp_continuousOn (B.scale_holomorphic i p le_rfl).continuousOn
  have hUb' : ∀ v, Ub ≤ v → B.error.value v < 1 ∧ A.geometry_error.value v < 1 / 2 :=
    fun v hv => hUb v hv
  refine ContinuousWithinAt.closure_le (f := fun w => logPlusNorm (B.value i w))
    (g := fun w => 2 * K * (B.scale i p w).re) hcl
    ((hvalc z ⟨hz, le_of_lt hzw, hfloorBase i z.re (raiseComparisonThreshold_ready_base hready)⟩).mono
      hsubW)
    (continuousWithinAt_const.mul ((hscont z hz).mono hsub)) ?_
  rintro w ⟨hw, ⟨hwU, hwT⟩, hwW⟩
  obtain ⟨sign, hws⟩ := id hw
  have hwo := (B.narrowing i).coupled_subset sign hws
  have hgrowth := (rootCoupledGrowth Q hp).growth i sign w
    (by change _ - _ + 0 ≤ _; linarith) hwo
    ((B.far).packet_ready i w.re (B.ready i w hw))
  rw [← B.value_on i sign hws] at hgrowth
  have hD : (A.test i).path.enteringExceptional p = 0 := by
    unfold FreePath.enteringExceptional
    rw [dif_neg (by omega)]
  rw [hD, mul_zero, add_zero] at hgrowth
  have happrox := B.scale_approximation i p w le_rfl hw
  rw [B.rate_on i sign p le_rfl hws] at happrox
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans happrox)).1
  simp only [Complex.sub_re] at hre
  have herr := (hUb' w.re hwU.le).1
  have h1 := (proxy_scale_and_log_re_ge_one_of_mem_closure Q B hUb' hT hTbuf
    (subset_closure hw) hwU hwT).1
  show logPlusNorm (B.value i w) ≤ 2 * K * (B.scale i p w).re
  change logPlusNorm (B.value i w) ≤ K * ((G.packet i sign).rate p w).re at hgrowth
  nlinarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.proxy_scale_and_log_re_ge_one_of_mem_closure
#print axioms Hilbert16.Separation.proxy_x_eq_zero_of_side_height
#print axioms Hilbert16.Separation.proxy_column_bound
#print axioms Hilbert16.Separation.coupledProxyGrowth_of_raw
#print axioms Hilbert16.Separation.exists_root_proxy_side_growth
