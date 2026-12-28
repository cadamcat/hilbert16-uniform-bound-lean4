import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.EndpointDensity
import Hilbert16.Separation.JoinEnvelope
/-!
Branch avoidance for the corrected logarithms on forward coupled domains.
The real-part comparison is first proved on the named pieces and then
extended vertically across their finitely many endpoint heights. This
justifies the holomorphic proxy barrier on forward tails in §3, lines 321–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

/-- The physical imaginary heights of the two edges of every collar at
one fixed real coordinate, on both lateral determinations. -/
def collarEndpointHeights {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (u : ℝ) : Set ℝ :=
  Set.range (fun t : Bool × Fin m × Bool => lateralSign t.1 *
    ((geometry.room t.1 t.2.1).good u +
      if t.2.2 then (geometry.room t.1 t.2.1).collarWidth u
      else -(geometry.room t.1 t.2.1).collarWidth u))

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- On each named piece the corrected lifted logarithm retains its reference
real part, up to the two stated absolute errors. -/
theorem proxy_logarithm_re_lower_on_named (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} {r : Fin m} {z : ℂ} (hpr : p ≤ r)
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hnamed : (∃ j : Fin m, j ≤ p ∧ z ∈ coupledInterior (A.test i).geometry sign j p) ∨
      ∃ j : Fin m, j < p ∧ z ∈ ((A.test i).geometry.room sign j).collar) :
    (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re - B.error.value z.re ≤
      (B.logarithm i r z).re := by
  have hdom : z ∈ B.domain i := ⟨sign, hz⟩
  have happrox := B.logarithm_approximation i r z (Or.inl hpr) hdom
  have herr : |(B.logarithm i r z).re - (B.rawLog i r z).re| ≤ B.error.value z.re := by
    simpa only [Complex.sub_re] using (Complex.abs_re_le_norm _).trans happrox
  have hband (j : Fin m) (hjp : j ≤ p)
      (hmem : z ∈ ((A.test i).geometry.room sign j).domain) :
      (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re ≤
        (((A.test i).geometry.determination sign j).logarithm r z).re := by
    have h := (abs_le.mp ((A.test i).geometry.angular_real sign j r z (hjp.trans hpr) hmem)).1
    linarith
  have hraw : (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re ≤
      (B.rawLog i r z).re := by
    rcases hnamed with ⟨j, hjp, hpiece⟩ | ⟨j, hjp, hcollar⟩
    · rw [B.raw_log_piece i sign j r z hjp hpiece hz]
      exact hband j hjp hpiece.1
    · have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hjp; omega
      let next : Fin m := ⟨j.val + 1, hjnext⟩
      have hnext : 0 < next.val := by dsimp only [next]; omega
      have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = j := by
        apply Fin.ext
        dsimp only [next]
        omega
      have hnextBand : z ∈ ((A.test i).geometry.room sign next).domain := by
        apply (A.test i).geometry.entering_overlap sign next hnext
        simpa only [hprev] using hcollar
      have hnextp : next ≤ p := by change j.val + 1 ≤ p.val; exact Nat.succ_le_of_lt hjp
      have ha := hband j hjp.le hcollar.1
      have hb := hband next hnextp hnextBand
      obtain ⟨θ, hθ, heq⟩ := ((G.packet i sign).joinRule j hjp).real_range z hcollar
      rw [B.raw_log_join i sign j hjp r z hcollar hz, ← heq]
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.ofReal_re, Complex.one_im, Complex.ofReal_im, sub_self, zero_mul, sub_zero]
      have hfirst := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hθ.2)
      have hsecond := mul_le_mul_of_nonneg_left hb hθ.1
      nlinarith
  linarith [(abs_le.mp herr).1]

/-- Vertical continuity extends the logarithm's real-part comparison to
all coupled points, including the omitted strict collar endpoints. -/
theorem proxy_logarithm_re_lower (B : CoupledProxyFamily G)
    {i : ι} {r : Fin m} {z : ℂ} (hpr : p ≤ r) (hz : z ∈ B.domain i) :
    (A.test i).path.referenceLog r z.re - (A.test i).geometry.error.value z.re - B.error.value z.re ≤
      (B.logarithm i r z).re := by
  have hcont : ContinuousOn (fun w => (B.logarithm i r w).re) (B.domain i) :=
    Complex.continuous_re.comp_continuousOn
      ((B.logarithm_holomorphic i r (Or.inl hpr)).continuousOn.mono subset_closure)
  apply le_of_vertical_compl_finite (B.domain_open i) hcont hz
    (collarEndpointHeights (A.test i).geometry z.re) (Set.finite_range _)
  intro w hw hreal hnot
  obtain ⟨sign, hsign⟩ := hw
  have hne (j : Fin m) (_hjp : j < p) :
      signedHeight sign w ≠ ((A.test i).geometry.room sign j).good w.re -
          ((A.test i).geometry.room sign j).collarWidth w.re ∧
      signedHeight sign w ≠ ((A.test i).geometry.room sign j).good w.re +
          ((A.test i).geometry.room sign j).collarWidth w.re := by
    constructor
    · intro heq
      apply hnot
      refine ⟨(sign, j, false), ?_⟩
      rw [← hreal]
      cases sign <;> simp [signedHeight, lateralSign] at heq ⊢ <;> linarith
    · intro heq
      apply hnot
      refine ⟨(sign, j, true), ?_⟩
      rw [← hreal]
      cases sign <;> simp [signedHeight, lateralSign] at heq ⊢ <;> linarith
  have hnamed := coupledDomain_cover_away_endpoints (A.test i).geometry
    ((B.narrowing i).coupled_subset sign hsign) hne
  have h := proxy_logarithm_re_lower_on_named B hpr hsign hnamed
  rwa [hreal] at h

/-- A permitted common numerical threshold places every retained proxy
logarithm in the positive real half-plane. -/
theorem exists_proxy_logarithm_positive_threshold (G : CoupledFamily A E p ell)
    (B : CoupledProxyFamily G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → B.far.threshold.Ready (A.test i).path u) ∧
      ∀ i r z, p ≤ r → z ∈ B.domain i → far.threshold.Ready (A.test i).path z.re →
        1 ≤ (B.logarithm i r z).re := by
  obtain ⟨base, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height B.far zero_lt_one
  obtain ⟨U, hU⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds zero_lt_one))
  let level := max 4 (Real.exp U)
  let far := enlargeCoupledFarThreshold base level
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i r z hpr hz hready
  obtain ⟨sign, hsign⟩ := hz
  have hdom : z ∈ B.domain i := ⟨sign, hsign⟩
  have hpath := path_start_lt_of_coupledDomain_mem (B.narrowing i).geometry hsign
  have hgeom := (hgeometry i z.re (raiseComparisonThreshold_ready_base hready)
    ((A.test i).geometry.commonStart_lt_of_mem_coupledDomain ((B.narrowing i).coupled_subset sign hsign))).1
  let P := (A.test i).path
  have hu : U ≤ z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons P.smallestNode
    have hclock := raiseComparisonThreshold_level hready he
    rw [hexpr] at hclock
    change level ≤ P.referenceLog P.smallestNode z.re at hclock
    rw [P.smallest_log z.re hpath] at hclock
    exact Real.exp_le_exp.mp ((le_max_right _ _).trans hclock)
  have herr := (hU z.re hu).le
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons r
  have href := raiseComparisonThreshold_level hready he
  rw [hexpr] at href
  change level ≤ P.referenceLog r z.re at href
  have hf : 4 ≤ P.referenceLog r z.re := (le_max_left _ _).trans href
  have hlog := proxy_logarithm_re_lower B hpr hdom
  linarith

/-- A positive-real proxy logarithm makes the principal-log barrier
holomorphic at the given coupled point. -/
theorem differentiableAt_proxy_barrier_of_log_re_pos (B : CoupledProxyFamily G)
    {i : ι} {z : ℂ} (hz : z ∈ B.domain i) (hpos : 0 < (B.logarithm i p z).re) :
    DifferentiableAt ℂ (B.barrier i) z := by
  have hscale (l : Fin m) (hl : p ≤ l) :=
    (B.scale_holomorphic i l hl z (subset_closure hz)).differentiableAt
  have hlog := (B.logarithm_holomorphic i p (Or.inl le_rfl) z (subset_closure hz)).differentiableAt
  have hslit : B.logarithm i p z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hpos)
  have hden := ((hlog.clog hslit).const_mul ((B.narrowing i).geometry.sidePower : ℂ)).cexp
  have hsum : DifferentiableAt ℂ
      (fun w => ∑ l ∈ Finset.univ.filter (p < ·), B.scale i l w) z :=
    DifferentiableAt.fun_sum (fun l hl => hscale l (Finset.mem_filter.mp hl).2.le)
  exact ((hscale p le_rfl).sub (hsum.const_mul ((B.narrowing i).geometry.sideWeight : ℂ))).sub
    ((hscale p le_rfl).div hden (Complex.exp_ne_zero _))

/-- Each sufficiently far forward cut has a holomorphic actual proxy
barrier, without assuming a strict named-piece cover at collar endpoints. -/
theorem exists_proxy_barrier_holomorphic_tail (G : CoupledFamily A E p ell)
    (B : CoupledProxyFamily G) :
    ∀ i, ∃ start : ℝ, ∀ left : ℝ, start ≤ left →
      DifferentiableOn ℂ (B.barrier i) (B.domain i ∩ {w : ℂ | left < w.re}) := by
  obtain ⟨far, _, hpositive⟩ := exists_proxy_logarithm_positive_threshold G B
  intro i
  obtain ⟨start, hstart⟩ := eventually_atTop.mp (eventually_ready_coupledFarThreshold far i)
  refine ⟨start, ?_⟩
  intro left hleft z hz
  apply (differentiableAt_proxy_barrier_of_log_re_pos B hz.1 ?_).differentiableWithinAt
  exact zero_lt_one.trans_le (hpositive i p z le_rfl hz.1 (hstart z.re (hleft.trans hz.2.le)))

end Hilbert16.Separation

#print axioms Hilbert16.Separation.proxy_logarithm_re_lower_on_named
#print axioms Hilbert16.Separation.proxy_logarithm_re_lower
#print axioms Hilbert16.Separation.exists_proxy_logarithm_positive_threshold
#print axioms Hilbert16.Separation.differentiableAt_proxy_barrier_of_log_re_pos
#print axioms Hilbert16.Separation.exists_proxy_barrier_holomorphic_tail
