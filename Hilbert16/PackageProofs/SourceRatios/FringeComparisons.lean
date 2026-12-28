import Mathlib.Analysis.Real.Pi.Bounds
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.ComparisonThresholds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.LaterScaleSpeeds
import Hilbert16.PackageProofs.HolomorphicProxies.Top.OuterPhase
import Hilbert16.PackageProofs.HolomorphicProxies.Top.SignedPhase
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.CutoffFringe
import Hilbert16.PackageProofs.SourceEnvelope.Top.JoinEnvelope
import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.PackageProofs.SourceRatios.BandComparisons
import Hilbert16.PackageProofs.SourceRatios.CentralComparisons
import Hilbert16.PackageProofs.SourceRatios.PrecedingTargets
import Hilbert16.PackageProofs.SourceRatios.ProxyLogarithms
import Hilbert16.PackageProofs.SourceRatios.ScalarThresholds
/-!
Target comparisons on the preceding fringe: there the positive proxy barrier
is comparable with `Re Z_p` and with `e^{f_p} r/(1+r)`, where `r` is the
preceding slope. Source: §3, lines 529–534 and 556–573.
-/

noncomputable section

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.SourceEnvelope
open scoped BigOperators

namespace Hilbert16.PackageProofs.SourceRatios

section Phase

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

theorem cos_signedPhase (geometry : AngularGeometry P) (sign : Bool) (j l : Fin m) (u v : ℝ) :
    Real.cos (Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v) =
      Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) := by
  cases sign <;> simp [Hilbert16.PackageProofs.HolomorphicProxies.signedPhase, lateralSign, Real.cos_neg]

/-- The later phase follows the vertical height times its rate. -/
theorem signedPhase_bounds (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j ≤ l) (hvpos : 0 ≤ v) :
    v * P.rate l u * (1 - geometry.error.value u) ≤ Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v ∧
      Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v ≤ v * P.rate l u * (1 + geometry.error.value u) := by
  have him := geometry.angular_imaginary sign j l (atHeight sign u v) hjl hv
  rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_im] at him
  have hstart : (geometry.room sign l).start < u := by
    have hu : (geometry.room sign j).start < u := by simpa only [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] using hv.1
    rwa [geometry.common_start] at hu ⊢
  have hrate := (geometry.rates_positive sign l u hstart).le
  cases sign <;>
    simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul, abs_neg,
      abs_of_nonneg hvpos] at him <;>
    simp only [Hilbert16.PackageProofs.HolomorphicProxies.signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
    have hle := (abs_le.mp him).1 <;> have hge := (abs_le.mp him).2 <;>
    constructor <;> nlinarith

/-- The owning phase exceeds a later phase by the height times the rate gap. -/
theorem signedPhase_gap_bounds (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hjl : j < l) (hvpos : 0 ≤ v) :
    v * (P.rate j u - P.rate l u) * (1 - geometry.error.value u) ≤
        Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j j u v - Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v ∧
      Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j j u v - Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v ≤
        v * (P.rate j u - P.rate l u) * (1 + geometry.error.value u) := by
  have hgap := geometry.angular_gap sign j j l (atHeight sign u v) le_rfl hjl hv
  have hstart : (geometry.room sign j).start < u := by simpa only [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] using hv.1
  have hrate := geometry.real_rate_order sign j j l u hstart hjl
  rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_im] at hgap
  cases sign <;>
    simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, Complex.sub_im,
      one_mul, neg_one_mul, abs_neg, abs_of_nonneg hvpos] at hgap <;>
    simp only [Hilbert16.PackageProofs.HolomorphicProxies.signedPhase, lateralSign, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] <;>
    have hle := (abs_le.mp hgap).1 <;> have hge := (abs_le.mp hgap).2 <;>
    constructor <;> nlinarith

/-- Above the owning good contour, a later cosine is comparable with the
relative rate gap `ρ = (Λ_j - Λ_l)/Λ_j`. Source: 03-separation.tex:556–573. -/
theorem later_cos_bounds_above_good (geometry : AngularGeometry P) {sign : Bool}
    {j l : Fin m} {u v : ℝ} (hjl : j < l)
    (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hgood : (geometry.room sign j).good u ≤ v)
    (herror : geometry.error.value u ≤ 1 / 2)
    (heps : 4 * geometry.epsilon j ≤ P.rate j u)
    (hgapspeed : geometry.epsilon j ≤ P.rate j u - P.rate l u) :
    (P.rate j u - P.rate l u) / P.rate j u / (2 * Real.pi) ≤
        Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) ∧
      Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) ≤
        (2 + 2 * geometry.constant) * ((P.rate j u - P.rate l u) / P.rate j u) := by
  have hu : (geometry.room sign j).start < u := by simpa only [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re] using hv.1
  have hΛ := geometry.rates_positive sign j u hu
  have hε := geometry.epsilon_positive j
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set Λ := P.rate j u with hΛdef
  set Dg := P.rate j u - P.rate l u with hDg
  have hDg0 : 0 < Dg := by linarith
  set err := geometry.error.value u with herr
  have herr0 : 0 ≤ err := geometry.error.nonnegative u
  set good := (geometry.room sign j).good u with hgooddef
  have hgoodpos : 0 < good := ((geometry.room sign j).collar_small u hu).1
  have hgoodmem := (Hilbert16.PackageProofs.HolomorphicProxies.atHeight_mem_band_iff _ _ _).mp (Hilbert16.PackageProofs.HolomorphicProxies.good_height_mem_band (geometry.room sign j) hu)
  have hvmem := (Hilbert16.PackageProofs.HolomorphicProxies.atHeight_mem_band_iff _ _ _).mp hv
  -- the good phase
  set φg := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j j u good with hφg
  have hphase := geometry.good_phase sign j u hu
  have hφgmem : 0 < φg ∧ φg < Real.pi / 2 := hphase
  have hcosg : Real.cos φg = geometry.epsilon j / Λ := by
    rw [hφg, cos_signedPhase]; exact geometry.good_equation sign j u hu
  have hsmallcos : geometry.epsilon j / Λ ≤ 1 / 4 := by
    rw [div_le_iff₀ hΛ]; linarith
  have hφg1 : 1 ≤ φg := by
    by_contra hlt
    push_neg at hlt
    have hcos1 : 1 / 2 ≤ Real.cos 1 := by
      have := Real.one_sub_sq_div_two_le_cos (x := 1); norm_num at this; linarith
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hφgmem.1.le (by linarith) hlt
    linarith
  have hgoodlow := (signedPhase_bounds geometry (Hilbert16.PackageProofs.HolomorphicProxies.good_height_mem_band (geometry.room sign j) hu)
    le_rfl hgoodpos.le).2
  have hgood_ge : 2 / (3 * Λ) ≤ good := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hy : Real.pi / 2 - φg ≤ Real.pi / 2 * (geometry.epsilon j / Λ) := by
    have hsin : Real.sin (Real.pi / 2 - φg) = geometry.epsilon j / Λ := by
      rw [Real.sin_pi_div_two_sub, hcosg]
    have h := Real.mul_le_sin (by linarith) (by linarith : Real.pi / 2 - φg ≤ Real.pi / 2)
    rw [hsin] at h
    have h2 : 2 / Real.pi * (Real.pi / 2 - φg) * (Real.pi / 2) =  Real.pi / 2 - φg := by
      field_simp
    nlinarith
  -- the owning phase at the target
  have hmono := (Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_strictMonoOn geometry hu le_rfl (by linarith)).monotoneOn
  have hφv : φg ≤ Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j j u v :=
    hmono ⟨hgoodmem.2.1, hgoodmem.2.2⟩ ⟨hvmem.2.1, hvmem.2.2⟩ hgood
  have hquad := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_mem_first_quadrant_of_ge_good geometry hu
    ⟨hgood, hvmem.2.2⟩ (by linarith)
  -- the later phase
  have hvpos : 0 ≤ v := hgoodpos.le.trans hgood
  have hψ0 := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase_nonnegative geometry hv hjl.le hvpos (by linarith)
  obtain ⟨hgaplow, hgaphigh⟩ := signedPhase_gap_bounds geometry hv hjl hvpos
  have hwidth := geometry.angular_width sign j (atHeight sign u v) hv
  rw [Hilbert16.PackageProofs.HolomorphicProxies.atHeight_re, Hilbert16.PackageProofs.HolomorphicProxies.atHeight_im] at hwidth
  have hvwidth : v ≤ geometry.constant / Λ := by
    have : |lateralSign sign * v| = v := by
      cases sign <;> simp [lateralSign, abs_of_nonneg hvpos]
    rw [this] at hwidth; exact hwidth
  set ψ := Hilbert16.PackageProofs.HolomorphicProxies.signedPhase geometry sign j l u v with hψ
  set ρ := Dg / Λ with hρ
  have hρpos : 0 < ρ := div_pos hDg0 hΛ
  have hepsρ : geometry.epsilon j / Λ ≤ ρ := div_le_div_of_nonneg_right hgapspeed hΛ.le
  have hvD : 0 ≤ v * Dg := mul_nonneg hvpos hDg0.le
  have hlower : ρ / 4 ≤ Real.pi / 2 - ψ := by
    have h0 := mul_le_mul_of_nonneg_right hgood hDg0.le
    have h0' := mul_le_mul_of_nonneg_left herror hvD
    have h1 : good * Dg / 2 ≤ v * Dg * (1 - err) := by linarith
    have h2 : 2 / (3 * Λ) * Dg / 2 ≤ good * Dg / 2 := by
      have := mul_le_mul_of_nonneg_right hgood_ge hDg0.le
      linarith
    have h3 : 2 / (3 * Λ) * Dg / 2 = ρ / 3 := by rw [hρ]; field_simp
    linarith [hquad.2]
  have hupper : Real.pi / 2 - ψ ≤ (2 + 2 * geometry.constant) * ρ := by
    have h0 := mul_le_mul_of_nonneg_right hvwidth hDg0.le
    have h0' : v * Dg * (1 + err) ≤ v * Dg * (3 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hvD
    have h1 : v * Dg * (1 + err) ≤ geometry.constant / Λ * Dg * (3 / 2) := by linarith
    have h2 : geometry.constant / Λ * Dg = geometry.constant * ρ := by rw [hρ]; ring
    have h3 : Real.pi / 2 * (geometry.epsilon j / Λ) ≤ 2 * ρ := by
      have h4 := mul_le_mul_of_nonneg_left hepsρ (by positivity : (0:ℝ) ≤ Real.pi / 2)
      have h5 := mul_le_mul_of_nonneg_right
        (by linarith [Real.pi_lt_four] : Real.pi / 2 ≤ 2) hρpos.le
      linarith
    have hCρ : 0 ≤ geometry.constant * ρ := mul_nonneg geometry.constant_positive.le hρpos.le
    linarith
  have hcos : Real.cos (((geometry.determination sign j).logarithm l (atHeight sign u v)).im) =
      Real.sin (Real.pi / 2 - ψ) := by
    rw [← cos_signedPhase, Real.sin_pi_div_two_sub]
  rw [hcos]
  constructor
  · have h := Real.mul_le_sin (by linarith : 0 ≤ Real.pi / 2 - ψ) (by linarith)
    have h2 : 2 / Real.pi * (ρ / 4) ≤ 2 / Real.pi * (Real.pi / 2 - ψ) :=
      mul_le_mul_of_nonneg_left hlower (by positivity)
    have h3 : ρ / (2 * Real.pi) = 2 / Real.pi * (ρ / 4) := by field_simp; ring
    show ρ / (2 * Real.pi) ≤ _
    linarith
  · exact (Real.sin_le (by linarith)).trans hupper

end Phase

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- On an inner fringe the two adjacent determinations differ by the fringe
background error, up to one fixed exponential multiplier in the outer
logarithm. Source: 03-separation.tex:132–147, 556–573. -/
theorem exists_adjacent_band_fringe_estimate (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ (far : CoupledFarThreshold G) (D : ℝ), 0 < D ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < p) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).fringe → p.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.fringePrecision *
                (((A.test i).geometry.determination sign j).scale j z).re) ∧
        (p ≤ r → ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r z‖ ≤
            G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
              G.bounds.fringePrecision *
                (((A.test i).geometry.determination sign j).scale j z).re)) := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  obtain ⟨base, hbase, herror⟩ := exists_coupled_threshold_error_and_height Q.far zero_lt_one
  let far := enlargeCoupledFarThreshold base 1
  refine ⟨far, D, hD, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hjnext : j.val + 1 < m := by have := p.isLt; change j.val < p.val at hj; omega
  let next : Fin m := ⟨j.val + 1, hjnext⟩
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain :=
    (A.test i).geometry.fringe_overlap sign j hjnext hz
  have hnextp : next ≤ p := by
    change j.val + 1 ≤ p.val
    exact Nat.succ_le_of_lt hj
  set K := G.bounds.constant * Real.exp (-G.bounds.fringePrecision *
    (((A.test i).geometry.determination sign j).scale j z).re) with hK
  have hbackground (l : Fin m) (_hrl : r ≤ l) :
      ‖((A.test i).geometry.determination sign j).background z l -
        ((A.test i).geometry.determination sign next).background z l‖ ≤ K := by
    have h := G.bounds.background_fringe i sign j hjnext l z hz (far.packet_ready i z.re hready)
    rw [(E i).background_identity sign j l z hz.1,
      (E i).background_identity sign next l z hz'] at h
    exact h
  obtain ⟨hlog, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign sign j next p r r z
    K hz.1 hz' hj.le hnextp hpr le_rfl
    (referenceLog_antitone_of_enlarged_ready base zero_le_one hready)
    (herror i z.re (raiseComparisonThreshold_ready_base hready)
      ((A.test i).geometry.commonStart_lt_of_mem_room hz.1)).1
    (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le) hbackground
  have heq : Real.exp (D * (A.test i).path.referenceLog p z.re) * K =
      G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
        G.bounds.fringePrecision * (((A.test i).geometry.determination sign j).scale j z).re) := by
    rw [hK, sub_eq_add_neg, Real.exp_add, neg_mul]
    ring
  exact ⟨hlog.trans_eq heq, fun h => (hscale h).trans_eq heq⟩

/-- On an inner fringe, below its own side, the two adjacent determinations
agree up to one unit on a common threshold. -/
theorem exists_adjacent_band_fringe_unit (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (j : Fin m) (hj : j < p) (r : Fin m) z,
        z ∈ ((A.test i).geometry.room sign j).fringe → p.val ≤ r.val + 1 →
        far.threshold.Ready (A.test i).path z.re →
        ‖((A.test i).geometry.determination sign j).logarithm r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).logarithm r z‖ ≤ 1 ∧
        (p ≤ r → ‖((A.test i).geometry.determination sign j).scale r z -
          ((A.test i).geometry.determination sign ⟨j.val + 1, by omega⟩).scale r z‖ ≤ 1) := by
  obtain ⟨base, D, hD, hbase, hestimate⟩ := exists_adjacent_band_fringe_estimate G Q
  have hprec := G.bounds.fringePrecision_positive
  have hK0 := G.bounds.constant_positive
  have hC0 := A.commonBound_positive
  obtain ⟨T, hT1, hT⟩ := exists_exp_div_pow_ge_affine G.bounds.fringePrecision A.commonBound D
    |Real.log G.bounds.constant| 5 hprec hC0
  let far := enlargeCoupledFarThreshold base T
  refine ⟨far, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i sign j hj r z hz hpr hready
  have hready0 := raiseComparisonThreshold_ready_base hready
  obtain ⟨hlog, hscale⟩ := hestimate i sign j hj r z hz hpr hready0
  have horder := referenceLog_antitone_of_enlarged_ready base (zero_le_one.trans hT1) hready
  have hfj : T ≤ (A.test i).path.referenceLog j z.re := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
    have h := raiseComparisonThreshold_level hready he
    rw [hexpr] at h
    exact h
  set fj := (A.test i).path.referenceLog j z.re with hfjdef
  have hfj1 : 1 ≤ fj := hT1.trans hfj
  have hfpj : (A.test i).path.referenceLog p z.re ≤ fj := horder hj.le
  -- the owning real part is large below the own side
  have hbuffer := (A.test i).geometry.inward_buffer sign j z hz.1 hz.2.2
  have hsum : 0 ≤ (A.test i).geometry.sideWeight * ∑ l ∈ Finset.univ.filter (j < ·),
      (((A.test i).geometry.determination sign j).scale l z).re := by
    apply mul_nonneg (A.test i).geometry.sideWeight_positive.le
    exact Finset.sum_nonneg fun l hl =>
      (Hilbert16.PackageProofs.HolomorphicProxies.scale_re_pos_on_band (A.test i).geometry (Finset.mem_filter.mp hl).2.le hz.1).le
  have hpow : Real.rpow fj ((A.test i).geometry.sidePower + 1) ≤ (1 + fj) ^ 5 := by
    calc Real.rpow fj ((A.test i).geometry.sidePower + 1) ≤ Real.rpow fj (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hfj1 (by linarith [(A.test i).geometry.sidePower_upper])
      _ = fj ^ 5 := by norm_num
      _ ≤ (1 + fj) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have hden : (A.test i).geometry.constant * Real.rpow fj ((A.test i).geometry.sidePower + 1) ≤
      A.commonBound * (1 + fj) ^ 5 :=
    mul_le_mul (A.geometry_bound i) hpow (Real.rpow_pos_of_pos (by linarith) _).le hC0.le
  have hlower : Real.exp fj / (A.commonBound * (1 + fj) ^ 5) ≤
      (((A.test i).geometry.determination sign j).scale j z).re := by
    have h1 : Real.exp fj / (A.commonBound * (1 + fj) ^ 5) ≤
        (A.test i).path.scale j z.re / ((A.test i).geometry.constant *
          Real.rpow fj ((A.test i).geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos (A.test i).geometry.constant_positive (Real.rpow_pos_of_pos (by linarith) _)) hden
    linarith
  have hT' := hT fj hfj
  have hexponent : D * (A.test i).path.referenceLog p z.re -
      G.bounds.fringePrecision * (((A.test i).geometry.determination sign j).scale j z).re ≤
        -Real.log G.bounds.constant := by
    have h1 := mul_le_mul_of_nonneg_left hlower hprec.le
    have h2 := mul_le_mul_of_nonneg_left hfpj hD.le
    have h3 : G.bounds.fringePrecision * (Real.exp fj / (A.commonBound * (1 + fj) ^ 5)) =
        G.bounds.fringePrecision * Real.exp fj / (A.commonBound * (1 + fj) ^ 5) := by ring
    have h4 := neg_abs_le (Real.log G.bounds.constant)
    have h5 := le_abs_self (Real.log G.bounds.constant)
    linarith
  have hunit : G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
      G.bounds.fringePrecision * (((A.test i).geometry.determination sign j).scale j z).re) ≤ 1 := by
    calc _ ≤ G.bounds.constant * Real.exp (-Real.log G.bounds.constant) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hK0.le
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hK0]; field_simp
  exact ⟨hlog.trans hunit, fun h => (hscale h).trans hunit⟩

/-- The relative preceding gap is bounded below by a polynomial-logarithmic
reciprocal of the outer reference logarithm. -/
theorem relative_gap_lower {Λq Λp c P : ℝ} (hΛp : 0 < Λp) (hlt : Λp < Λq)
    (hgap : 1 ≤ Λq - Λp) (hrate : Λp ≤ c * P) (hcP : 0 < c * P) :
    min (1 / 2) (1 / (2 * (c * P))) ≤ (Λq - Λp) / Λq := by
  have hΛq : 0 < Λq := hΛp.trans hlt
  by_cases h2 : 2 * Λp ≤ Λq
  · refine (min_le_left _ _).trans ?_
    rw [le_div_iff₀ hΛq]; linarith
  · push_neg at h2
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) hΛq]
    nlinarith

set_option maxHeartbeats 1000000 in
/-- On the preceding fringe the positive proxy barrier is comparable with
`Re Z_p` and with `e^{f_p} r/(1+r)`, where `r` is the preceding slope.
Source: 03-separation.tex:529–534, 556–573. -/
theorem exists_proxy_fringe_comparisons (Q : CoupledQuantitativeControl G)
    (B : CoupledProxyFamily G) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u →
        B.far.threshold.Ready (A.test i).path u) ∧
      ∃ comparison₀ : ℝ, 0 < comparison₀ ∧ ∀ comparison, comparison₀ ≤ comparison →
        ∀ i sign (hp : 0 < p.val) a,
          a ∈ precedingFringeTargets B i sign hp → far.threshold.Ready (A.test i).path a.re →
          let r := precedingSlope (A.test i).path p hp a.re
          let expected := (A.test i).path.scale p a.re * r / (1 + r)
          expected / comparison ≤ B.x i a ∧ B.x i a ≤ comparison * expected ∧
            (B.scale i p a).re / comparison ≤ B.x i a ∧
              B.x i a ≤ comparison * (B.scale i p a).re := by
  have hC0 := A.commonBound_positive
  set W' : ℝ := |B.sideWeight| with hW'
  have hW'0 : 0 ≤ W' := abs_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set P := Q.polylogPower
  set εs : ℝ := ∑ j, Q.epsilon j with hεs
  have hεs0 : 0 ≤ εs := Finset.sum_nonneg fun j _ => (Q.epsilon_positive j).le
  set δ : ℝ := min (1 / 2) (1 / (4 * W' * (m : ℝ) + 1)) with hδ
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  set K₁ : ℝ := 2 * A.commonBound * (16 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ))) with hK₁
  set K₂ : ℝ := 2 * A.commonBound * (64 * Real.pi * Real.exp 3) with hK₂
  obtain ⟨T₁, hT₁1, hT₁⟩ := exists_rate_polylog_le_exp K₁ P (by positivity)
  obtain ⟨T₂, hT₂1, hT₂⟩ := exists_polylog_le_self K₂ P (by positivity)
  obtain ⟨err, herrBase, herr⟩ := exists_coupled_threshold_error_and_height B.far hδpos
  obtain ⟨Ub, hUb⟩ := eventually_atTop.mp (B.error.tends_zero.eventually (gt_mem_nhds one_pos))
  obtain ⟨floor, hfloorBase, hfloor⟩ := Hilbert16.PackageProofs.HolomorphicProxies.exists_coupled_threshold_real_floor err Ub
  set level : ℝ := max (max T₁ T₂) (max (128 * Real.pi * Real.exp 3 + 4 +
    32 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)))
    (4 * A.commonBound * (εs + 1))) with hlevel
  have hlevel4 : 4 ≤ level := by
    have : (4 : ℝ) ≤ 128 * Real.pi * Real.exp 3 + 4 +
        32 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)) := by
      have := Real.exp_pos 3; have := Real.exp_pos 1; have := Real.pi_pos
      have : 0 ≤ 32 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)) := by positivity
      nlinarith
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  let main := enlargeCoupledFarThreshold floor level
  obtain ⟨unit, _, hunit⟩ := exists_adjacent_band_fringe_unit G Q
  refine ⟨combineCoupledFarThreshold main unit, fun i u h => herrBase i u
    (hfloorBase i u (raiseComparisonThreshold_ready_base (combineCoupledFarThreshold_ready h).1)),
    max (4 * Real.pi * Real.exp 1) (max (5 / 4 * Real.exp 1 * (2 + 2 * A.commonBound)) 4),
    lt_max_of_lt_left (by positivity), ?_⟩
  intro comparison hcomparison i sign hp a ha hready
  dsimp only
  have hreadyMain := (combineCoupledFarThreshold_ready hready).1
  have hreadyUnit := (combineCoupledFarThreshold_ready hready).2
  have hrFloor := raiseComparisonThreshold_ready_base hreadyMain
  have hrErr := hfloorBase i _ hrFloor
  -- membership
  set q := previousLevel p hp with hq
  have hqp : q < p := by change p.val - 1 < p.val; omega
  have hnextq : (⟨q.val + 1, by omega⟩ : Fin m) = p := by
    apply Fin.ext; change p.val - 1 + 1 = p.val; omega
  have hint := precedingFringeTargets_mem_outer_interior B hp ha
  have hzo := (B.narrowing i).coupled_subset sign ha.1
  have hfull : a ∈ B.domain i := ⟨sign, ha.1⟩
  have hfringe : a ∈ ((A.test i).geometry.room sign q).fringe := ha.2.1
  have hqdom : a ∈ ((A.test i).geometry.room sign q).domain := hfringe.1
  have hpdom : a ∈ ((A.test i).geometry.room sign p).domain := hint.1
  have hstart : (A.test i).path.start < a.re := path_start_lt_of_band_mem _ hqdom
  have hcommon : (A.test i).geometry.commonStart < a.re := by
    simpa only [(A.test i).geometry.common_start] using hqdom.1
  have hroom : ∀ s j, ((A.test i).geometry.room s j).start < a.re := by
    intro s j; rw [(A.test i).geometry.common_start]; exact hcommon
  -- numerical controls
  have heG : (A.test i).geometry.error.value a.re ≤ δ := (herr i a.re hrErr hcommon).1
  have heG0 := (A.test i).geometry.error.nonnegative a.re
  have heGhalf : (A.test i).geometry.error.value a.re ≤ 1 / 2 := heG.trans (min_le_left _ _)
  have heB : B.error.value a.re ≤ 1 := (hUb a.re (hfloor i a.re hstart.le hrFloor).le).le
  have heB0 := B.error.nonnegative a.re
  have horder := referenceLog_antitone_of_enlarged_ready floor
    (zero_le_one.trans ((by norm_num : (1:ℝ) ≤ 4).trans hlevel4)) hreadyMain
  set fp := (A.test i).path.referenceLog p a.re with hfp
  set fq := (A.test i).path.referenceLog q a.re with hfq
  have hfplevel : level ≤ fp := by
    obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons p
    have h := raiseComparisonThreshold_level hreadyMain he
    rw [hexpr] at h
    exact h
  have hgaplevel : level ≤ fq - fp := by
    obtain ⟨e, he, hexpr⟩ := A.gap_comparisons q p hqp
    have h := raiseComparisonThreshold_level hreadyMain he
    rw [hexpr] at h
    dsimp only [RateExpression.eval] at h
    linarith
  have hfp4 : 4 ≤ fp := hlevel4.trans hfplevel
  have hfpT₁ : T₁ ≤ fp := ((le_max_left _ _).trans (le_max_left _ _)).trans hfplevel
  have hfpT₂ : T₂ ≤ fp := ((le_max_right _ _).trans (le_max_left _ _)).trans hfplevel
  have hfpbig : 128 * Real.pi * Real.exp 3 + 4 +
      32 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)) ≤ fp :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hfplevel
  have hεlevel : 4 * A.commonBound * (εs + 1) ≤ level :=
    (le_max_right _ _).trans (le_max_right _ _)
  -- rates
  set Λq := (A.test i).path.rate q a.re with hΛq
  set Λp := (A.test i).path.rate p a.re with hΛp
  have hΛp0 : 0 < Λp := (A.test i).geometry.rates_positive sign p a.re (hroom sign p)
  have hΛorder : Λp < Λq := (A.test i).geometry.real_rate_order sign q q p a.re (hroom sign q) hqp
  have hconst := A.geometry_bound i
  have hgconst := (A.test i).geometry.constant_positive
  have hεq : (A.test i).geometry.epsilon q ≤ εs := by
    rw [Q.epsilon_fixed i q]
    exact Finset.single_le_sum (fun j _ => (Q.epsilon_positive j).le) (Finset.mem_univ q)
  have hgapspeed : (fq - fp) / A.commonBound ≤ Λq - Λp := by
    have h := ((A.test i).geometry.real_gap_bounds sign q q p a.re (hroom sign q) hqp).1
    calc (fq - fp) / A.commonBound ≤ (fq - fp) / (A.test i).geometry.constant :=
          div_le_div_of_nonneg_left (by linarith) hgconst hconst
      _ ≤ _ := h
  have hD4 : 4 * (εs + 1) ≤ Λq - Λp := by
    have h1 : 4 * (εs + 1) ≤ (fq - fp) / A.commonBound := by
      rw [le_div_iff₀ hC0]; nlinarith
    linarith
  have hD1 : (A.test i).geometry.epsilon q + 1 ≤ Λq - Λp := by linarith
  have hΛq4 : 4 * (A.test i).geometry.epsilon q ≤ Λq := by linarith
  -- the preceding angular comparison
  have ha_eq : atHeight sign a.re (signedHeight sign a) = a := Hilbert16.PackageProofs.HolomorphicProxies.atHeight_signedHeight sign a
  have hgoodle : ((A.test i).geometry.room sign q).good a.re ≤ signedHeight sign a := by
    have := ((A.test i).geometry.room sign q).collar_positive a.re (hroom sign q)
    linarith [ha.2.2]
  have hcosb := later_cos_bounds_above_good (A.test i).geometry (sign := sign) hqp
    (by rw [ha_eq]; exact hqdom) hgoodle heGhalf hΛq4 (by linarith)
  rw [ha_eq] at hcosb
  set ρ := (Λq - Λp) / Λq with hρ
  have hρpos : 0 < ρ := div_pos (by linarith) (hΛp0.trans hΛorder)
  have hcosgeom : (A.test i).geometry.constant ≤ A.commonBound := hconst
  set Zq := (((A.test i).geometry.determination sign q).scale p a) with hZq
  have hZqre : Zq.re = Real.exp (((A.test i).geometry.determination sign q).logarithm p a).re *
      Real.cos (((A.test i).geometry.determination sign q).logarithm p a).im := by
    rw [hZq, BandDetermination.scale, Complex.exp_re]
  have hrealq := abs_le.mp ((A.test i).geometry.angular_real sign q p a hqp.le hqdom)
  set E := Real.exp fp * ρ with hE
  have hEpos : 0 < E := mul_pos (Real.exp_pos _) hρpos
  have hZlow : E / (2 * Real.pi * Real.exp 1) ≤ Zq.re := by
    rw [hZqre]
    have h1 : Real.exp fp / Real.exp 1 ≤
        Real.exp (((A.test i).geometry.determination sign q).logarithm p a).re := by
      rw [div_le_iff₀ (Real.exp_pos 1), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h2 := mul_le_mul h1 hcosb.1 (by positivity) (Real.exp_pos _).le
    have h3 : Real.exp fp / Real.exp 1 * (ρ / (2 * Real.pi)) = E / (2 * Real.pi * Real.exp 1) := by
      rw [hE]; field_simp
    linarith
  have hZhigh : Zq.re ≤ Real.exp 1 * (2 + 2 * A.commonBound) * E := by
    rw [hZqre]
    have h1 : Real.exp (((A.test i).geometry.determination sign q).logarithm p a).re ≤
        Real.exp fp * Real.exp 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hcos2 : Real.cos (((A.test i).geometry.determination sign q).logarithm p a).im ≤
        (2 + 2 * A.commonBound) * ρ :=
      hcosb.2.trans (mul_le_mul_of_nonneg_right (by linarith) hρpos.le)
    have hcos0 : 0 ≤ Real.cos (((A.test i).geometry.determination sign q).logarithm p a).im :=
      (by positivity : (0:ℝ) ≤ ρ / (2 * Real.pi)).trans hcosb.1
    have h2 := mul_le_mul h1 hcos2 hcos0 (by positivity)
    have h3 : Real.exp fp * Real.exp 1 * ((2 + 2 * A.commonBound) * ρ) =
        Real.exp 1 * (2 + 2 * A.commonBound) * E := by rw [hE]; ring
    linarith
  -- the proxy scales are close to the preceding determination
  have hclose : ∀ l : Fin m, p ≤ l → ‖B.scale i l a -
      ((A.test i).geometry.determination sign q).scale l a‖ ≤ 2 := by
    intro l hpl
    have h1 := B.scale_approximation i l a hpl hfull
    rw [B.rate_on i sign l hpl ha.1,
      (G.packet i sign).rate_piece p le_rfl l a hpl hint hzo] at h1
    have h2 := (hunit i sign q hqp l a hfringe (by have : p.val ≤ l.val := hpl; omega)
      hreadyUnit).2 hpl
    rw [hnextq] at h2
    calc ‖B.scale i l a - ((A.test i).geometry.determination sign q).scale l a‖ ≤
        ‖B.scale i l a - ((A.test i).geometry.determination sign p).scale l a‖ +
          ‖((A.test i).geometry.determination sign q).scale l a -
            ((A.test i).geometry.determination sign p).scale l a‖ := by
          rw [norm_sub_rev (((A.test i).geometry.determination sign q).scale l a)]
          exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 + 1 := add_le_add (h1.trans heB) h2
      _ = 2 := by norm_num
  have hreclose : ∀ l : Fin m, p ≤ l → |(B.scale i l a).re -
      (((A.test i).geometry.determination sign q).scale l a).re| ≤ 2 := by
    intro l hpl
    rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (hclose l hpl)
  have hSp := abs_le.mp (hreclose p le_rfl)
  set Z := Zq.re with hZ
  have hlater : ∀ l : Fin m, p < l → -2 ≤ (B.scale i l a).re ∧
      (B.scale i l a).re ≤ (A.test i).geometry.error.value a.re * Z + 2 := by
    intro l hpl
    have h := abs_le.mp (hreclose l hpl.le)
    have hpos := Hilbert16.PackageProofs.HolomorphicProxies.scale_re_pos_on_band (A.test i).geometry (hqp.trans hpl).le hqdom
    have hratio := (A.test i).geometry.later_ratio sign q p l a hqp hpl hfringe
    constructor <;> linarith
  -- the fractional term
  have hwlow := proxy_logarithm_re_lower B le_rfl hfull
  have hwup := proxy_logarithm_re_upper B le_rfl hfull
  have hwnorm : fp / 2 ≤ ‖B.logarithm i p a‖ :=
    le_trans (by linarith) ((by linarith : fp - 2 ≤ (B.logarithm i p a).re).trans
      (Complex.re_le_norm _))
  set third := B.scale i p a / Complex.exp (((B.narrowing i).geometry.sidePower : ℂ) *
    Complex.log (B.logarithm i p a)) with hthirddef
  have hthird : ‖third‖ ≤ 4 * Real.exp 2 * Real.exp fp / fp ^ 2 := by
    have hw1 : 1 ≤ ‖B.logarithm i p a‖ := by linarith
    refine (norm_div_exp_mul_log_le (B.narrowing i).geometry.sidePower_lower hw1).trans ?_
    have hSpn : ‖B.scale i p a‖ ≤ Real.exp 2 * Real.exp fp := by
      rw [← B.lifted_identity i p a le_rfl hfull, Complex.norm_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsq : (fp / 2) ^ 2 ≤ ‖B.logarithm i p a‖ ^ 2 := pow_le_pow_left₀ (by linarith) hwnorm 2
    calc ‖B.scale i p a‖ / ‖B.logarithm i p a‖ ^ 2 ≤ ‖B.scale i p a‖ / (fp / 2) ^ 2 :=
          div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hsq
      _ ≤ Real.exp 2 * Real.exp fp / (fp / 2) ^ 2 :=
          div_le_div_of_nonneg_right hSpn (by positivity)
      _ = 4 * Real.exp 2 * Real.exp fp / fp ^ 2 := by field_simp; ring
  -- the barrier in terms of its three parts
  set W := (B.narrowing i).geometry.sideWeight with hWdef
  have hW0 : 0 ≤ W := (B.narrowing i).geometry.sideWeight_positive.le
  have hWW' : W ≤ W' := (B.side_weight_bound i).trans (le_abs_self _)
  set S := Finset.univ.filter (p < ·) with hSdef
  have hcard : (S.card : ℝ) ≤ m := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (p < ·)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hxeq : B.x i a = (B.scale i p a).re - W * ∑ l ∈ S, (B.scale i l a).re - third.re := by
    change (B.scale i p a - (W : ℂ) * ∑ l ∈ S, B.scale i l a - third).re = _
    rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  have hsumlow : -(2 * (S.card : ℝ)) ≤ ∑ l ∈ S, (B.scale i l a).re := by
    have := Finset.card_nsmul_le_sum S (fun l => (B.scale i l a).re) (-2)
      (fun l hl => (hlater l (Finset.mem_filter.mp hl).2).1)
    rw [nsmul_eq_mul] at this; linarith
  have hsumhigh : ∑ l ∈ S, (B.scale i l a).re ≤
      (S.card : ℝ) * ((A.test i).geometry.error.value a.re * Z + 2) := by
    have := Finset.sum_le_card_nsmul S (fun l => (B.scale i l a).re) _
      (fun l hl => (hlater l (Finset.mem_filter.mp hl).2).2)
    rwa [nsmul_eq_mul] at this
  have hthirdre := abs_le.mp ((Complex.abs_re_le_norm third).trans hthird)
  -- smallness of the error terms against the target size
  have hZpos : 0 < Z := (by positivity : (0:ℝ) < E / (2 * Real.pi * Real.exp 1)).trans_le hZlow
  have hrate := ((A.test i).geometry.real_rate_bounds sign p p a.re (hroom sign p)).2
  have hlog0 : 0 ≤ Real.log fp := Real.log_nonneg (by linarith)
  have hpoly : Λp ≤ A.commonBound * (fp * (1 + Real.log fp) ^ P) := by
    calc Λp ≤ (A.test i).geometry.constant * fp *
          (1 + Real.log fp) ^ (A.test i).geometry.polylogPower := hrate
      _ ≤ A.commonBound * fp * (1 + Real.log fp) ^ P := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hconst (by linarith))
            (pow_le_pow_right₀ (by linarith) (Q.polylog_bound i)) (pow_nonneg (by linarith) _)
            (mul_nonneg hC0.le (by linarith))
      _ = _ := by ring
  have hpolypos : 0 < A.commonBound * (fp * (1 + Real.log fp) ^ P) :=
    mul_pos hC0 (mul_pos (by linarith) (pow_pos (by linarith) _))
  have hρ0 := relative_gap_lower hΛp0 hΛorder (by linarith) hpoly hpolypos
  set ρ0 := min (1 / 2) (1 / (2 * (A.commonBound * (fp * (1 + Real.log fp) ^ P)))) with hρ0def
  have hexpfp : fp ≤ Real.exp fp := by linarith [Real.add_one_le_exp fp]
  have hA : 16 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)) ≤ E := by
    have hE0 : Real.exp fp * ρ0 ≤ E := mul_le_mul_of_nonneg_left hρ0 (Real.exp_pos _).le
    refine le_trans ?_ hE0
    rcases min_choice (1 / 2 : ℝ) (1 / (2 * (A.commonBound * (fp * (1 + Real.log fp) ^ P))))
      with hmin | hmin
    · rw [hρ0def, hmin]
      have : 0 ≤ 128 * Real.pi * Real.exp 3 := by positivity
      linarith
    · rw [hρ0def, hmin, mul_one_div, le_div_iff₀ (mul_pos two_pos hpolypos)]
      have h := hT₁ fp hfpT₁
      have heq : K₁ * fp * (1 + Real.log fp) ^ P = 16 * Real.pi * Real.exp 1 *
          (2 + 2 * W' * (m : ℝ)) * (2 * (A.commonBound * (fp * (1 + Real.log fp) ^ P))) := by
        rw [hK₁]; ring
      linarith
  have hB : 64 * Real.pi * Real.exp 3 ≤ ρ * fp ^ 2 := by
    have h0 : ρ0 * fp ^ 2 ≤ ρ * fp ^ 2 := mul_le_mul_of_nonneg_right hρ0 (by positivity)
    refine le_trans ?_ h0
    rcases min_choice (1 / 2 : ℝ) (1 / (2 * (A.commonBound * (fp * (1 + Real.log fp) ^ P))))
      with hmin | hmin
    · rw [hρ0def, hmin]
      have h1 : fp ≤ fp ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_left (by linarith) (by linarith)
      have : 0 ≤ 32 * Real.pi * Real.exp 1 * (2 + 2 * W' * (m : ℝ)) := by positivity
      linarith
    · rw [hρ0def, hmin]
      have h := mul_le_mul_of_nonneg_right (hT₂ fp hfpT₂) (by linarith : (0:ℝ) ≤ fp)
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (mul_pos two_pos hpolypos)]
      have heq : K₂ * (1 + Real.log fp) ^ P * fp = 64 * Real.pi * Real.exp 3 *
          (2 * (A.commonBound * (fp * (1 + Real.log fp) ^ P))) := by
        rw [hK₂]; ring
      linarith
  -- the error terms are a small fraction of the target size
  have hπ := Real.pi_pos
  have he1 := Real.exp_pos 1
  have hfp0 : 0 < fp := by linarith
  have hT3 : 4 * Real.exp 2 * Real.exp fp / fp ^ 2 ≤ E / (16 * Real.pi * Real.exp 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hBm := mul_le_mul_of_nonneg_right hB (Real.exp_pos fp).le
    have h1 : 4 * Real.exp 2 * Real.exp fp * (16 * Real.pi * Real.exp 1) =
        64 * Real.pi * Real.exp 3 * Real.exp fp := by rw [he3]; ring
    have h2 : E * fp ^ 2 = ρ * fp ^ 2 * Real.exp fp := by rw [hE]; ring
    linarith
  have hconstsmall : 2 + 2 * W' * (m : ℝ) ≤ E / (16 * Real.pi * Real.exp 1) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hsplitE : E / (16 * Real.pi * Real.exp 1) + E / (16 * Real.pi * Real.exp 1) =
      E / (8 * Real.pi * Real.exp 1) := by field_simp; ring
  have hZquarter : E / (8 * Real.pi * Real.exp 1) ≤ Z / 4 := by
    have : E / (8 * Real.pi * Real.exp 1) = E / (2 * Real.pi * Real.exp 1) / 4 := by
      field_simp; ring
    rw [this]; linarith
  have hsmall : 2 + 2 * W' * (m : ℝ) + 4 * Real.exp 2 * Real.exp fp / fp ^ 2 ≤ Z / 4 := by
    linarith
  have hN0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hWN : W * (S.card : ℝ) ≤ W' * (m : ℝ) := mul_le_mul hWW' hcard hN0 hW'0
  have hW'mδ : W' * (m : ℝ) * δ ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) (1 / (4 * W' * (m : ℝ) + 1)))
      (mul_nonneg hW'0 hm0)
    have h2 : W' * (m : ℝ) * (1 / (4 * W' * (m : ℝ) + 1)) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    linarith
  have hWNerr : W * (S.card : ℝ) * (A.test i).geometry.error.value a.re ≤ 1 / 4 :=
    (mul_le_mul hWN heG heG0 (mul_nonneg hW'0 hm0)).trans hW'mδ
  -- upper and lower bounds for the barrier
  have hxupper : B.x i a ≤ Z + Z / 4 := by
    rw [hxeq]
    have h1 : -(W * ∑ l ∈ S, (B.scale i l a).re) ≤ W * (2 * (S.card : ℝ)) := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by linarith) hW0
    have h2 : W * (2 * (S.card : ℝ)) ≤ 2 * W' * (m : ℝ) := by linarith
    linarith [hSp.2, hthirdre.1]
  have hxlower : Z / 2 ≤ B.x i a := by
    rw [hxeq]
    have h1 : W * ∑ l ∈ S, (B.scale i l a).re ≤
        W * ((S.card : ℝ) * ((A.test i).geometry.error.value a.re * Z + 2)) :=
      mul_le_mul_of_nonneg_left hsumhigh hW0
    have h2 : W * ((S.card : ℝ) * ((A.test i).geometry.error.value a.re * Z + 2)) =
        W * (S.card : ℝ) * (A.test i).geometry.error.value a.re * Z + 2 * (W * (S.card : ℝ)) := by
      ring
    have h3 : W * (S.card : ℝ) * (A.test i).geometry.error.value a.re * Z ≤ Z / 4 := by
      have := mul_le_mul_of_nonneg_right hWNerr hZpos.le
      linarith
    linarith [hSp.1, hthirdre.2]
  -- the expected size
  have hslope : precedingSlope (A.test i).path p hp a.re = (Λq - Λp) / Λp := rfl
  have hscale : (A.test i).path.scale p a.re = Real.exp fp := rfl
  have hexpected : (A.test i).path.scale p a.re * precedingSlope (A.test i).path p hp a.re /
      (1 + precedingSlope (A.test i).path p hp a.re) = E := by
    rw [hslope, hscale, hE, hρ, mul_div_assoc]
    congr 1
    have h1 : 1 + (Λq - Λp) / Λp = Λq / Λp := by field_simp; ring
    rw [h1, div_div_div_cancel_right₀ hΛp0.ne']
  rw [hexpected]
  have hc1 : 4 * Real.pi * Real.exp 1 ≤ comparison := (le_max_left _ _).trans hcomparison
  have hc2 : 5 / 4 * Real.exp 1 * (2 + 2 * A.commonBound) ≤ comparison :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hcomparison
  have hc3 : 4 ≤ comparison := ((le_max_right _ _).trans (le_max_right _ _)).trans hcomparison
  have hZ8 : 8 ≤ Z := by
    have : (0 : ℝ) ≤ 2 * W' * (m : ℝ) + 4 * Real.exp 2 * Real.exp fp / fp ^ 2 := by positivity
    linarith
  have hSpos : Z / 2 ≤ (B.scale i p a).re := by linarith [hSp.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc E / comparison ≤ E / (4 * Real.pi * Real.exp 1) :=
          div_le_div_of_nonneg_left hEpos.le (by positivity) hc1
      _ = E / (2 * Real.pi * Real.exp 1) / 2 := by field_simp; ring
      _ ≤ Z / 2 := by linarith
      _ ≤ _ := hxlower
  · calc B.x i a ≤ 5 / 4 * Z := by linarith
      _ ≤ 5 / 4 * (Real.exp 1 * (2 + 2 * A.commonBound) * E) := by linarith
      _ = 5 / 4 * Real.exp 1 * (2 + 2 * A.commonBound) * E := by ring
      _ ≤ comparison * E := mul_le_mul_of_nonneg_right hc2 hEpos.le
  · calc (B.scale i p a).re / comparison ≤ (B.scale i p a).re / 4 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) hc3
      _ ≤ Z / 2 := by linarith [hSp.2]
      _ ≤ _ := hxlower
  · calc B.x i a ≤ 4 * (B.scale i p a).re := by linarith
      _ ≤ comparison * (B.scale i p a).re :=
          mul_le_mul_of_nonneg_right hc3 (by linarith)

end Hilbert16.PackageProofs.SourceRatios
