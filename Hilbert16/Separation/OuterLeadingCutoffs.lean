import Mathlib.Analysis.Real.Pi.Bounds
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.BandComparisons
import Hilbert16.Separation.BarrierBounds
import Hilbert16.Separation.BelowGoodRatio
import Hilbert16.Separation.BelowGoodTail
import Hilbert16.Separation.BoundedWindowFacts
import Hilbert16.Separation.BranchAvoidance
import Hilbert16.Separation.CutoffLeading
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.ProxyPhaseStrip
import Hilbert16.Separation.RawLogarithms
import Hilbert16.Separation.SourceGeometry
/-!
Cutoff sources whose leading child is the outer index. The selected large
side weight absorbs the signed later coefficients, so the log-cost is at
least the leading coefficient times the band's own side expression; this
dominates both the barrier and the polynomial side buffer.
Source: §3, lines 675–712 (the case `σ = n`).
-/

open Set Filter Hilbert16.Blueprint
open scoped BigOperators

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Collar edges increase with the band index. -/
theorem collar_edges_mono {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ} (hu : geometry.commonStart < u)
    {t s : Fin m} (hts : t ≤ s) :
    (geometry.room sign t).good u + (geometry.room sign t).collarWidth u ≤
        (geometry.room sign s).good u + (geometry.room sign s).collarWidth u ∧
      (geometry.room sign t).good u - (geometry.room sign t).collarWidth u ≤
        (geometry.room sign s).good u - (geometry.room sign s).collarWidth u := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · exact ⟨le_rfl, le_rfl⟩
  · have hsep := collar_edges_separated geometry sign hu hlt
    have hcs := (geometry.room sign s).collar_positive u (by rw [geometry.common_start]; exact hu)
    have hct := (geometry.room sign t).collar_positive u (by rw [geometry.common_start]; exact hu)
    constructor <;> linarith

/-- At a point of its own band below that band's join, the actual coupled
rate differs from the band's own scale by at most an adjacent collar
difference. -/
theorem packet_rate_near_own_band {i : ι} {sign : Bool} {j l : Fin m} (hjp : j ≤ p)
    (hpl : p ≤ l) {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hband : z ∈ ((A.test i).geometry.room sign j).domain)
    (hstop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re + ((A.test i).geometry.room sign j).collarWidth z.re)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ (j' : Fin m) (hj' : j' < p), z ∈ ((A.test i).geometry.room sign j').collar →
      ‖((A.test i).geometry.determination sign
          ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj') p.isLt⟩).scale l z -
        ((A.test i).geometry.determination sign j').scale l z‖ ≤ Δ) :
    ‖(G.packet i sign).rate l z - ((A.test i).geometry.determination sign j).scale l z‖ ≤ Δ := by
  set geometry := (A.test i).geometry with hgeom
  have hcommon : geometry.commonStart < z.re := by
    simpa only [geometry.common_start] using hband.1
  set h := signedHeight sign z with hh
  -- the lower edge of the band
  have hlower (hj0 : 0 < j.val) : (geometry.room sign ⟨j.val - 1, by omega⟩).good z.re -
      (geometry.room sign ⟨j.val - 1, by omega⟩).collarWidth z.re < h := by
    have := geometry.entering_boundary sign j hj0 z.re hcommon
    rw [← this]; exact hband.2.1
  rcases (G.packet i sign).cover z hz with ⟨j', hj'p, hpiece⟩ | ⟨j', hj'p, hcol⟩
  · -- a pure piece: it is the own band
    have hjj : j' = j := by
      rcases lt_trichotomy j' j with hlt | heq | hgt
      · exfalso
        have hj0 : 0 < j.val := by have : j'.val < j.val := hlt; omega
        have hle : j' ≤ (⟨j.val - 1, by omega⟩ : Fin m) := by
          change j'.val ≤ j.val - 1; have : j'.val < j.val := hlt; omega
        have hmono := (collar_edges_mono geometry sign hcommon hle).2
        have htop := hpiece.2.2 (lt_of_lt_of_le hlt hjp)
        have := hlower hj0
        linarith
      · exact heq
      · exfalso
        have hj'0 : 0 < j'.val := by have : j.val < j'.val := hgt; omega
        have hle : j ≤ (⟨j'.val - 1, by omega⟩ : Fin m) := by
          change j.val ≤ j'.val - 1; have : j.val < j'.val := hgt; omega
        have hmono := (collar_edges_mono geometry sign hcommon hle).1
        have hbot := hpiece.2.1 hj'0
        have := hstop (lt_of_lt_of_le hgt hj'p)
        linarith
    subst hjj
    have hloc := (G.packet i sign).closed_rate_local j' hj'p l z hpl hpiece hz
    rw [hloc.eq_of_nhds, sub_self, norm_zero]
    exact hΔ0
  · -- a collar: the own band or the preceding one
    have hcolabs := abs_lt.mp hcol.2
    have hrate := (G.packet i sign).rate_interpolation j' hj'p l z hpl hcol hz
    obtain ⟨θ, hθ, hθeq⟩ := ((G.packet i sign).joinRule j' hj'p).real_range z hcol
    rw [← hθeq] at hrate
    have hdiff := hΔ j' hj'p hcol
    rcases lt_trichotomy j' j with hlt | heq | hgt
    · -- the preceding collar
      have hj0 : 0 < j.val := by have : j'.val < j.val := hlt; omega
      have hprev : (⟨j.val - 1, by omega⟩ : Fin m) = j' := by
        by_contra hne
        have hle : j' < (⟨j.val - 1, by omega⟩ : Fin m) := by
          rcases lt_or_gt_of_ne hne with h1 | h1
          · exfalso
            change j.val - 1 < j'.val at h1
            have : j'.val < j.val := hlt
            omega
          · exact h1
        have hsep := collar_edges_separated geometry sign hcommon hle
        have := hlower hj0
        linarith
      have hnext : (⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩ : Fin m) = j := by
        apply Fin.ext
        have := congrArg Fin.val hprev
        simp only at this ⊢
        omega
      rw [hrate]
      have heq' : (1 - (θ : ℂ)) * ((A.test i).geometry.determination sign j').scale l z +
          (θ : ℂ) * ((A.test i).geometry.determination sign
            ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩).scale l z -
          ((A.test i).geometry.determination sign j).scale l z =
          (1 - (θ : ℂ)) * (((A.test i).geometry.determination sign j').scale l z -
            ((A.test i).geometry.determination sign
              ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩).scale l z) := by
        rw [hnext]; ring
      rw [heq', norm_mul]
      have hdiff' : ‖((A.test i).geometry.determination sign j').scale l z -
          ((A.test i).geometry.determination sign
            ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩).scale l z‖ ≤ Δ := by
        rw [norm_sub_rev]; exact hdiff
      have hn : ‖1 - (θ : ℂ)‖ ≤ 1 := by
        rw [show (1 : ℂ) - (θ : ℂ) = ((1 - θ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (by linarith [hθ.2])]
        linarith [hθ.1]
      calc ‖1 - (θ : ℂ)‖ * _ ≤ 1 * Δ :=
            mul_le_mul hn hdiff' (norm_nonneg _) zero_le_one
        _ = Δ := one_mul Δ
    · -- the own collar
      subst heq
      rw [hrate]
      have heq' : (1 - (θ : ℂ)) * ((A.test i).geometry.determination sign j').scale l z +
          (θ : ℂ) * ((A.test i).geometry.determination sign
            ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩).scale l z -
          ((A.test i).geometry.determination sign j').scale l z =
          (θ : ℂ) * (((A.test i).geometry.determination sign
            ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj'p) p.isLt⟩).scale l z -
              ((A.test i).geometry.determination sign j').scale l z) := by ring
      rw [heq', norm_mul]
      have hn : ‖(θ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ.1]; exact hθ.2
      calc ‖(θ : ℂ)‖ * _ ≤ 1 * Δ := mul_le_mul hn hdiff (norm_nonneg _) zero_le_one
        _ = Δ := one_mul Δ
    · exfalso
      have hsep := collar_edges_separated geometry sign hcommon hgt
      have := hstop (lt_trans hgt hj'p)
      linarith

/-- On a join collar the adjacent later scales agree up to one unit once the
join cost dominates a fixed multiple of the outer logarithm; only packet
readiness at the point is used. -/
theorem exists_adjacent_later_scale_unit (G : CoupledFamily A E p ell) :
    ∃ D : ℝ, 0 < D ∧ ∀ i sign (t : Fin m) (htp : t < p) (l : Fin m), p ≤ l → ∀ z,
      z ∈ ((A.test i).geometry.room sign t).collar →
      G.bounds.threshold.Ready (A.test i).path z.re →
      Antitone (fun l => (A.test i).path.referenceLog l z.re) →
      (A.test i).geometry.error.value z.re ≤ 1 →
      D * (A.test i).path.referenceLog p z.re + |Real.log G.bounds.constant| ≤
        G.bounds.joinPrecision * (A.test i).path.joinCost t z.re →
      ‖((A.test i).geometry.determination sign
          ⟨t.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt⟩).scale l z -
        ((A.test i).geometry.determination sign t).scale l z‖ ≤ 1 := by
  obtain ⟨D, hD, hmultiplier⟩ := exists_band_difference_multiplier F
  refine ⟨D, hD, ?_⟩
  intro i sign t htp l hpl z hz hready horder herr hjoin
  have hjnext : t.val + 1 < m := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt htp) p.isLt
  let next : Fin m := ⟨t.val + 1, hjnext⟩
  have hnext : 0 < next.val := by dsimp only [next]; omega
  have hprev : (⟨next.val - 1, by omega⟩ : Fin m) = t := by
    apply Fin.ext
    dsimp only [next]
    omega
  have hz' : z ∈ ((A.test i).geometry.room sign next).domain := by
    apply (A.test i).geometry.entering_overlap sign next hnext
    simpa only [hprev] using hz
  have hnextp : next ≤ p := Nat.succ_le_of_lt htp
  set K := G.bounds.constant * Real.exp (-G.bounds.joinPrecision * (A.test i).path.joinCost t z.re)
    with hK
  have hbackground (l' : Fin m) (_hl : p ≤ l') :
      ‖((A.test i).geometry.determination sign t).background z l' -
        ((A.test i).geometry.determination sign next).background z l'‖ ≤ K := by
    have h := G.bounds.background_join i sign t hjnext l' z hz hready
    rw [(E i).background_identity sign t l' z hz.1,
      (E i).background_identity sign next l' z hz'] at h
    exact h
  obtain ⟨_, hscale⟩ := hmultiplier (A.test i).path (A.test i).geometry sign sign t next p p l z
    K hz.1 hz' htp.le hnextp (by omega) hpl horder herr
    (mul_nonneg G.bounds.constant_positive.le (Real.exp_pos _).le) hbackground
  have h := hscale hpl
  rw [norm_sub_rev] at h
  have hK0 := G.bounds.constant_positive
  calc _ ≤ Real.exp (D * (A.test i).path.referenceLog p z.re) * K := h
    _ = G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
          G.bounds.joinPrecision * (A.test i).path.joinCost t z.re) := by
        rw [hK, sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    _ ≤ G.bounds.constant * Real.exp (-Real.log G.bounds.constant) := by
        apply mul_le_mul_of_nonneg_left _ hK0.le
        apply Real.exp_le_exp.mpr
        linarith [neg_abs_le (Real.log G.bounds.constant), le_abs_self (Real.log G.bounds.constant)]
    _ = 1 := by rw [Real.exp_neg, Real.exp_log hK0]; field_simp

/-- A gap level giving any prescribed later real-part tolerance below good. -/
theorem exists_point_tail_level (Q : CoupledQuantitativeControl G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 1 ≤ T ∧
      ∀ i sign (j child l : Fin m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain → j ≤ child → child < l →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (A.test i).geometry.error.value z.re ≤ 1 / 2 →
        T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re := by
  obtain ⟨e, he, hepsilon⟩ := exists_common_epsilon_lower Q
  let K := 2 * A.commonBound / e
  have hK : 0 ≤ K := div_nonneg (mul_nonneg (by norm_num) A.commonBound_positive.le) he.le
  obtain ⟨T, hT1, hT⟩ := exists_exp_gap_polynomial_small
    A.commonBound K Q.polylogPower A.commonBound_positive hK hδ
  refine ⟨T, hT1, ?_⟩
  intro i sign j child l z hz hjchild hchildl hheight hgood herror hgap
  let P := (A.test i).path
  let geometry := (A.test i).geometry
  let g := P.referenceLog child z.re - P.referenceLog l z.re
  let r := P.rate child z.re - P.rate l z.re
  have hg : T ≤ g := hgap
  have hg1 : 1 ≤ g := hT1.trans hg
  have hg0 : 0 ≤ g := zero_le_one.trans hg1
  have hlog := Real.log_nonneg hg1
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log g by linarith) (Q.polylog_bound i)
  have hrate := (geometry.real_gap_bounds sign j child l z.re hz.1 hchildl).2
  have hrate' : r ≤ A.commonBound * g * (1 + Real.log g) ^ Q.polylogPower := by
    calc
      _ ≤ geometry.constant * g * (1 + Real.log g) ^ geometry.polylogPower := hrate
      _ ≤ A.commonBound * g * (1 + Real.log g) ^ geometry.polylogPower :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (A.geometry_bound i) hg0)
          (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hg0)
  have hscalar := hT g r hg hrate'
  have hr : 0 ≤ r := sub_nonneg.mpr (geometry.real_rate_order sign j child l z.re hz.1 hchildl).le
  have heps : e ≤ geometry.epsilon j := hepsilon i j
  have hfactor : 2 * geometry.constant / geometry.epsilon j ≤ K := by
    calc
      _ ≤ 2 * A.commonBound / geometry.epsilon j :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (A.geometry_bound i) (by norm_num))
          (geometry.epsilon_positive j).le
      _ ≤ K := div_le_div_of_nonneg_left
        (mul_nonneg (by norm_num) A.commonBound_positive.le) he heps
  have herror1 : geometry.error.value z.re < 1 := lt_of_le_of_lt herror (by norm_num)
  have hraw := realPart_le_mul_gap_factor_of_below geometry hz hjchild hchildl hheight hgood herror1
  have hcost : Real.exp (-g + 2 * geometry.error.value z.re) *
      (1 + (2 * geometry.constant / geometry.epsilon j) * r) ≤ δ := by
    calc
      _ ≤ Real.exp (-g + 2) * (1 + K * r) :=
        mul_le_mul (Real.exp_le_exp.mpr (by linarith))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hfactor hr))
          (add_nonneg zero_le_one (mul_nonneg
            (div_nonneg (mul_nonneg (by norm_num) geometry.constant_positive.le)
              (geometry.epsilon_positive j).le) hr)) (Real.exp_pos _).le
      _ ≤ δ := hscalar
  have hretained := geometry.retained_buffer sign j child z hjchild hz
  have hf := geometry.reference_positive sign j child z.re hz.1
  have hx : 0 ≤ ((geometry.determination sign j).scale child z).re :=
    (div_nonneg (Real.exp_pos _).le (pow_nonneg (by linarith) _)).trans hretained
  exact hraw.trans (mul_le_mul_of_nonneg_right hcost hx)

/-- When the leading child of a dependent node is the outer index, the selected
side weight absorbs the signed later coefficients: the dependent logarithm is
at least the leading coefficient times the band's side expression, up to the
common bounded background. -/
theorem dependent_log_ge_outer_side_expression (Q : CoupledQuantitativeControl G)
    {i : ι} {sign : Bool} {j r : Fin m} {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).domain) (hjp : j ≤ p)
    (him : |z.im| ≤ 1) (hr : r ∉ Set.range F.freeNode) (hrp : r < p)
    (hpositive : 0 < F.coefficient r p)
    (hbefore : ∀ l, l < p → F.coefficient r l = 0) :
    F.coefficient r p *
        ((((A.test i).geometry.determination sign j).scale p z).re -
          (A.test i).geometry.sideWeight * ∑ l ∈ Finset.univ.filter (p < ·),
            (((A.test i).geometry.determination sign j).scale l z).re) -
      (R.taylorOrder + 2 : ℝ) * A.commonBound ≤
      (((A.test i).geometry.determination sign j).logarithm r z).re := by
  classical
  let geometry := (A.test i).geometry
  let x : Fin m → ℝ := fun l => ((geometry.determination sign j).scale l z).re
  have hx (l : Fin m) (hpl : p < l) : 0 ≤ x l :=
    (scale_re_pos_on_band geometry (hjp.trans hpl.le) hz).le
  have hweight := Q.leading_buffer i r p hr hrp hpositive hbefore
  have hlater (l : Fin m) (_hpl : p < l) :
      -(F.coefficient r p * geometry.sideWeight) ≤ F.coefficient r l := by
    have hsum : |F.coefficient r l| ≤ ∑ t, |F.coefficient r t| :=
      Finset.single_le_sum (fun t _ => abs_nonneg (F.coefficient r t)) (Finset.mem_univ l)
    have htotal : 0 ≤ ∑ t, |F.coefficient r t| := Finset.sum_nonneg fun t _ => abs_nonneg _
    have hneg := neg_abs_le (F.coefficient r l)
    dsimp only [geometry] at *
    nlinarith
  have hsum := affine_sum_ge_inward_buffer (F.coefficient r) x p hpositive.le hbefore
    (fun l hl => hx l hl) hlater (B := x p - geometry.sideWeight *
      ∑ l ∈ Finset.univ.filter (p < ·), x l) (by linarith)
  have hbackground := controlled_background_norm_le A (r := r) hz him
  have hbound : -((R.taylorOrder + 2 : ℝ) * A.commonBound) ≤
      ((geometry.determination sign j).background z r).re :=
    (neg_le_neg hbackground).trans (neg_le_of_abs_le (Complex.abs_re_le_norm _))
  rw [dependent_real_equation (A.test i).geometry hz hr]
  change _ ≤ ∑ l, F.coefficient r l * x l +
    ((geometry.determination sign j).background z r).re
  linarith

/-- At a source point of band `j`, the positive proxy barrier is at most the
band's own outer side expression, up to the proxy and adjacent errors. -/
theorem proxy_barrier_le_own_side_expression (B : CoupledProxyFamily G) {i : ι} {sign : Bool}
    {j : Fin m} (hjp : j ≤ p) {z : ℂ}
    (hz : z ∈ coupledDomain (B.narrowing i).geometry sign p)
    (hband : z ∈ ((A.test i).geometry.room sign j).domain)
    (hstop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re + ((A.test i).geometry.room sign j).collarWidth z.re)
    (herr : (A.test i).geometry.error.value z.re ≤ 1)
    (herrB : B.error.value z.re ≤ 1) (hfp : 6 ≤ (A.test i).path.referenceLog p z.re)
    {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ (l : Fin m), p ≤ l → ∀ (j' : Fin m) (hj' : j' < p),
      z ∈ ((A.test i).geometry.room sign j').collar →
      ‖((A.test i).geometry.determination sign
          ⟨j'.val + 1, Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hj') p.isLt⟩).scale l z -
        ((A.test i).geometry.determination sign j').scale l z‖ ≤ Δ) :
    B.x i z ≤ ((((A.test i).geometry.determination sign j).scale p z).re -
        (A.test i).geometry.sideWeight * ∑ l ∈ Finset.univ.filter (p < ·),
          (((A.test i).geometry.determination sign j).scale l z).re) +
      (1 + |B.sideWeight| * (m : ℝ)) * (B.error.value z.re + Δ) := by
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  have hfull : z ∈ B.domain i := ⟨sign, hz⟩
  have hzo := (B.narrowing i).coupled_subset sign hz
  set w := B.logarithm i p z with hwdef
  have hSp : B.scale i p z = Complex.exp w := (B.lifted_identity i p z le_rfl hfull).symm
  have hwre : 4 ≤ w.re := by
    have := proxy_logarithm_re_lower B le_rfl hfull
    linarith
  have hwnorm : 4 ≤ ‖w‖ := hwre.trans (Complex.re_le_norm w)
  set K := (B.narrowing i).geometry.sidePower with hK
  have hK2 := (B.narrowing i).geometry.sidePower_lower
  have hK4 := (B.narrowing i).geometry.sidePower_upper
  have hKw : K * Real.pi / 4 ≤ ‖w‖ := by nlinarith
  have him : |w.im| ≤ Real.pi := by
    have h := abs_proxy_logarithm_im_le B le_rfl hfull herr
    have : Real.pi / 2 + 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    linarith
  have hthird := re_exp_div_exp_mul_log_ge (by linarith) hKw (by linarith) him
  rw [← hSp] at hthird
  set t := Real.exp (-(K * Real.log ‖w‖)) with ht
  have ht0 : 0 < t := Real.exp_pos _
  have ht1 : t ≤ 1 := by
    rw [ht, Real.exp_le_one_iff]
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ ‖w‖)
    nlinarith
  set WB := (B.narrowing i).geometry.sideWeight with hWBdef
  have hWB0 : 0 ≤ WB := (B.narrowing i).geometry.sideWeight_positive.le
  have hWBb : WB ≤ |B.sideWeight| := (B.side_weight_bound i).trans (le_abs_self _)
  have hWW : (A.test i).geometry.sideWeight ≤ WB := (B.narrowing i).weight
  set S := Finset.univ.filter (p < ·) with hSdef
  have hxeq : B.x i z = (B.scale i p z).re - WB * ∑ l ∈ S, (B.scale i l z).re -
      (B.scale i p z / Complex.exp ((K : ℂ) * Complex.log w)).re := by
    change (B.scale i p z - (WB : ℂ) * ∑ l ∈ S, B.scale i l z -
      B.scale i p z / Complex.exp ((K : ℂ) * Complex.log w)).re = _
    rw [Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]
  -- each proxy scale against the own band
  have hstop' : (p : Fin m) ≤ p := le_rfl
  have hnear (l : Fin m) (hpl : p ≤ l) :
      |(B.scale i l z).re - (((A.test i).geometry.determination sign j).scale l z).re| ≤
        B.error.value z.re + Δ := by
    have h1 := B.scale_approximation i l z hpl hfull
    rw [B.rate_on i sign l hpl hz] at h1
    have h2 := packet_rate_near_own_band (G := G) hjp hpl hzo hband hstop hΔ0 (hΔ l hpl)
    have h3 : ‖B.scale i l z - ((A.test i).geometry.determination sign j).scale l z‖ ≤
        B.error.value z.re + Δ := by
      calc ‖B.scale i l z - ((A.test i).geometry.determination sign j).scale l z‖ ≤
          ‖B.scale i l z - (G.packet i sign).rate l z‖ +
            ‖(G.packet i sign).rate l z - ((A.test i).geometry.determination sign j).scale l z‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add h1 h2
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans h3
  have hZp := scale_re_pos_on_band (A.test i).geometry (sign := sign) hjp hband
  have hlead : (B.scale i p z).re - t * (B.scale i p z).re ≤
      (((A.test i).geometry.determination sign j).scale p z).re + (B.error.value z.re + Δ) := by
    have h := abs_le.mp (hnear p le_rfl)
    rcases le_or_gt 0 (B.scale i p z).re with h0 | h0
    · have := mul_nonneg ht0.le h0
      linarith
    · have : (B.scale i p z).re * (1 - t) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0.le (by linarith)
      have := B.error.nonnegative z.re
      linarith
  have hsumle : ∑ l ∈ S, (((A.test i).geometry.determination sign j).scale l z).re -
      (S.card : ℝ) * (B.error.value z.re + Δ) ≤ ∑ l ∈ S, (B.scale i l z).re := by
    have : ∑ l ∈ S, ((((A.test i).geometry.determination sign j).scale l z).re -
        (B.error.value z.re + Δ)) ≤ ∑ l ∈ S, (B.scale i l z).re :=
      Finset.sum_le_sum fun l hl => by
        have := abs_le.mp (hnear l (Finset.mem_filter.mp hl).2.le)
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hcard : (S.card : ℝ) ≤ m := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (p < ·)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have hZsum0 : 0 ≤ ∑ l ∈ S, (((A.test i).geometry.determination sign j).scale l z).re :=
    Finset.sum_nonneg fun l hl =>
      (scale_re_pos_on_band (A.test i).geometry (hjp.trans (Finset.mem_filter.mp hl).2.le) hband).le
  have herrΔ : 0 ≤ B.error.value z.re + Δ := add_nonneg (B.error.nonnegative _) hΔ0
  have h1 : -(WB * ∑ l ∈ S, (B.scale i l z).re) ≤
      -(WB * ∑ l ∈ S, (((A.test i).geometry.determination sign j).scale l z).re) +
        WB * ((S.card : ℝ) * (B.error.value z.re + Δ)) := by
    have := mul_le_mul_of_nonneg_left hsumle hWB0
    linarith
  have h2 : -(WB * ∑ l ∈ S, (((A.test i).geometry.determination sign j).scale l z).re) ≤
      -((A.test i).geometry.sideWeight *
        ∑ l ∈ S, (((A.test i).geometry.determination sign j).scale l z).re) := by
    have := mul_le_mul_of_nonneg_right hWW hZsum0
    linarith
  have h3 : WB * ((S.card : ℝ) * (B.error.value z.re + Δ)) ≤
      |B.sideWeight| * ((m : ℝ) * (B.error.value z.re + Δ)) :=
    mul_le_mul hWBb (mul_le_mul_of_nonneg_right hcard herrΔ)
      (mul_nonneg (Nat.cast_nonneg _) herrΔ) (abs_nonneg _)
  rw [hxeq]
  linarith

/-- The band's outer side expression keeps a polynomial fraction of the outer
scale at a source point: by the inward buffer in the outer band, and by the
later-ratio or tail estimates in an inner band below its join. -/
theorem outer_side_expression_ge_buffer (Q : CoupledQuantitativeControl G) {δ T : ℝ}
    (htail : ∀ i sign (j child l : Fin m) (z : ℂ),
        z ∈ ((A.test i).geometry.room sign j).domain → j ≤ child → child < l →
        0 ≤ signedHeight sign z →
        signedHeight sign z ≤ ((A.test i).geometry.room sign j).good z.re →
        (A.test i).geometry.error.value z.re ≤ 1 / 2 →
        T ≤ (A.test i).path.referenceLog child z.re - (A.test i).path.referenceLog l z.re →
        (((A.test i).geometry.determination sign j).scale l z).re ≤
          δ * (((A.test i).geometry.determination sign j).scale child z).re)
    (hδ : 0 ≤ δ) (hδsmall : |Q.sideWeight| * (m : ℝ) * δ ≤ 1 / 2)
    {i : ι} {sign : Bool} {j : Fin m} (hjp : j ≤ p) (hj0 : 0 < j.val) {z : ℂ}
    (hband : z ∈ ((A.test i).geometry.room sign j).domain)
    (hside : signedHeight sign z ≤ ((A.test i).geometry.room sign j).side z.re)
    (hstop : j < p → signedHeight sign z <
      ((A.test i).geometry.room sign j).good z.re + ((A.test i).geometry.room sign j).collarWidth z.re)
    (herr : (A.test i).geometry.error.value z.re ≤ min δ (1 / 2))
    (hgaps : ∀ l, p < l →
      T ≤ (A.test i).path.referenceLog p z.re - (A.test i).path.referenceLog l z.re) :
    (A.test i).path.scale p z.re /
        (2 * (A.commonBound + 1) * (1 + (A.test i).path.referenceLog p z.re) ^ (Q.bufferPower + 5)) ≤
      (((A.test i).geometry.determination sign j).scale p z).re -
        (A.test i).geometry.sideWeight * ∑ l ∈ Finset.univ.filter (p < ·),
          (((A.test i).geometry.determination sign j).scale l z).re := by
  set geometry := (A.test i).geometry with hgeom
  have hC0 := A.commonBound_positive
  have hstart : (geometry.room sign j).start < z.re := hband.1
  have hf1 := geometry.reference_positive sign j p z.re hstart
  set f := (A.test i).path.referenceLog p z.re with hf
  have hden : 0 < 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) := by positivity
  rcases eq_or_lt_of_le hjp with hjeq | hjlt
  · -- the outer band: the inward buffer
    subst hjeq
    have hbuf := geometry.inward_buffer sign j z hband hside
    have hpow : Real.rpow f (geometry.sidePower + 1) ≤ (1 + f) ^ (Q.bufferPower + 5) := by
      calc Real.rpow f (geometry.sidePower + 1) ≤ Real.rpow f (5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hf1.le (by linarith [geometry.sidePower_upper])
        _ = f ^ 5 := by norm_num
        _ ≤ (1 + f) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ ≤ (1 + f) ^ (Q.bufferPower + 5) := pow_le_pow_right₀ (by linarith) (by omega)
    have hdenle : geometry.constant * Real.rpow f (geometry.sidePower + 1) ≤
        2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) := by
      have h1 := mul_le_mul (A.geometry_bound i) hpow (Real.rpow_pos_of_pos (by linarith) _).le hC0.le
      have h2 : A.commonBound * (1 + f) ^ (Q.bufferPower + 5) ≤
          2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have hfrac : (A.test i).path.scale j z.re / (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) ≤
        (A.test i).path.scale j z.re / (geometry.constant * Real.rpow f (geometry.sidePower + 1)) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le
        (mul_pos geometry.constant_positive (Real.rpow_pos_of_pos (by linarith) _)) hdenle
    linarith
  · -- an inner band below its join
    have hstop' := hstop hjlt
    have hratio : ∀ l ∈ Finset.univ.filter (p < ·),
        ((geometry.determination sign j).scale l z).re ≤
          δ * ((geometry.determination sign j).scale p z).re := by
      intro l hl
      have hpl := (Finset.mem_filter.mp hl).2
      by_cases hgood : signedHeight sign z ≤ (geometry.room sign j).good z.re
      · have hnonroot_or : 0 ≤ signedHeight sign z :=
          (signedHeight_positive_of_nonroot geometry hj0 hband).le
        exact htail i sign j p l z hband hjp hpl hnonroot_or hgood (herr.trans (min_le_right _ _))
          (hgaps l hpl)
      · have hfringe : z ∈ (geometry.room sign j).fringe := by
          refine ⟨hband, ?_, hside⟩
          have := (geometry.room sign j).collar_positive z.re hstart
          linarith [not_le.mp hgood]
        have := geometry.later_ratio sign j p l z hjlt hpl hfringe
        have hZp := scale_re_pos_on_band geometry (sign := sign) hjp hband
        exact this.trans (mul_le_mul_of_nonneg_right (herr.trans (min_le_left _ _)) hZp.le)
    have hZp := scale_re_pos_on_band geometry (sign := sign) hjp hband
    have hsum : ∑ l ∈ Finset.univ.filter (p < ·), ((geometry.determination sign j).scale l z).re ≤
        (m : ℝ) * (δ * ((geometry.determination sign j).scale p z).re) := by
      have := Finset.sum_le_card_nsmul _ _ _ hratio
      rw [nsmul_eq_mul] at this
      have hcard : ((Finset.univ.filter (p < ·)).card : ℝ) ≤ m := by
        have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (p < ·)
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact_mod_cast this
      exact this.trans (mul_le_mul_of_nonneg_right hcard (mul_nonneg hδ hZp.le))
    have hW : geometry.sideWeight ≤ |Q.sideWeight| := (Q.side_weight_bound i).trans (le_abs_self _)
    have hW0 : 0 ≤ geometry.sideWeight := geometry.sideWeight_positive.le
    have hhalf : geometry.sideWeight * ∑ l ∈ Finset.univ.filter (p < ·),
        ((geometry.determination sign j).scale l z).re ≤
          ((geometry.determination sign j).scale p z).re / 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsum hW0
      have h2 : geometry.sideWeight * ((m : ℝ) * (δ * ((geometry.determination sign j).scale p z).re)) ≤
          |Q.sideWeight| * (m : ℝ) * δ * ((geometry.determination sign j).scale p z).re := by
        have := mul_le_mul_of_nonneg_right hW
          (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg hδ hZp.le))
        linarith
      have h3 := mul_le_mul_of_nonneg_right hδsmall hZp.le
      linarith
    have hret := geometry.retained_buffer sign j p z hjp hband
    have hpowB : (1 + f) ^ geometry.bufferPower ≤ (1 + f) ^ (Q.bufferPower + 5) :=
      pow_le_pow_right₀ (by linarith) ((Q.buffer_bound i).trans (by omega))
    have hfrac : (A.test i).path.scale p z.re / (2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5)) ≤
        (A.test i).path.scale p z.re / (1 + f) ^ geometry.bufferPower / 2 := by
      rw [div_div]
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      have : (1 + f) ^ geometry.bufferPower * 2 ≤ 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) := by
        have h1 := mul_le_mul_of_nonneg_left hpowB (by norm_num : (0:ℝ) ≤ 2)
        have h2 : 2 * (1 + f) ^ (Q.bufferPower + 5) ≤ 2 * (A.commonBound + 1) * (1 + f) ^ (Q.bufferPower + 5) := by
          have := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 2 * (A.commonBound + 1) by linarith)
            (by positivity : (0:ℝ) ≤ (1 + f) ^ (Q.bufferPower + 5))
          linarith
        linarith
      exact this
    linarith

end Hilbert16.Separation

#print axioms Hilbert16.Separation.dependent_log_ge_outer_side_expression
#print axioms Hilbert16.Separation.packet_rate_near_own_band
