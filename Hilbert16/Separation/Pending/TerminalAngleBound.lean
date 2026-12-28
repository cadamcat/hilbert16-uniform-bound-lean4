import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagCalculus.TerminalComparison
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.Pending.TerminalFamilySlice
import Hilbert16.Separation.Pending.TerminalValueClosure
/-!
# The last logarithm's angle on terminal windows

On the closed window about a far anchor, the imaginary part of the last free logarithm is
at most `π/2` plus any fixed slack: in every band it is the height times the last rate up to
the common geometry error, and the height is below the last good contour of its side, where
the angle is below `π/2`.
Source: 03-separation.tex:1168–1186; 02-flags.tex:355–360,389–404,581–634.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {a : ℝ} {last : p.val + 1 = m}

private lemma angle_slack_ratio (δ : ℝ) (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧
      (Real.pi / 2) * (1 + e) / (1 - e) ≤ Real.pi / 2 + δ := by
  let e := min (1 / 2) (δ / (Real.pi + δ))
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdenom : 0 < Real.pi + δ := by linarith
  have hdiv_pos : 0 < δ / (Real.pi + δ) := div_pos hδ hdenom
  have he_pos : 0 < e := lt_min (by norm_num) hdiv_pos
  have he_half : e ≤ 1 / 2 := min_le_left _ _
  have he_bound : e ≤ δ / (Real.pi + δ) := min_le_right _ _
  refine ⟨e, he_pos, he_half, ?_⟩
  have he_sub : 0 < 1 - e := by linarith
  rw [div_le_iff₀ he_sub]
  have h1 : e * (Real.pi + δ) ≤ δ := (le_div_iff₀ hdenom).mp he_bound
  nlinarith

private lemma good_contour_rate_bound {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    (G : AngularGeometry P) (s : Bool) (p : Fin m) {u : ℝ}
    (hu : G.commonStart < u) :
    (G.room s p).good u * P.rate p u * (1 - G.error.value u) ≤ Real.pi / 2 := by
  have hu_start : (G.room s p).start < u := by
    rwa [G.common_start]
  have hw : atHeight s u ((G.room s p).good u) ∈ (G.room s p).domain :=
    good_height_mem_band (G.room s p) hu_start
  have hphase := (G.good_phase s p u hu_start).2
  have him := G.angular_imaginary s p p (atHeight s u ((G.room s p).good u)) le_rfl hw
  rw [atHeight_re, atHeight_im] at him
  have hgood_pos := ((G.room s p).collar_small u hu_start).1
  cases s
  · simp only [lateralSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul, abs_neg,
      abs_of_pos hgood_pos] at him hphase
    have hle := (abs_le.mp him).2
    nlinarith
  · simp only [lateralSign, ↓reduceIte, one_mul, abs_of_pos hgood_pos] at him hphase
    have hle := (abs_le.mp him).1
    nlinarith

private lemma closure_window_im_bound (A : ControlledTerminalFamily V p ell a last) (q : ℕ)
    {z : ℂ} (hz : z ∈ closure (A.window q)) :
    |z.im| ≤ max (((A.isolated q).narrowing.geometry.room true p).good z.re)
      (((A.isolated q).narrowing.geometry.room false p).good z.re) := by
  let G := (A.isolated q).narrowing.geometry
  let gT := (G.room true p).good
  let gF := (G.room false p).good
  have hcl_T : z.im ≤ gT z.re := by
    have hsub : A.window q ⊆ {w : ℂ | w.im ≤ gT w.re} := by
      intro w hw
      have hdom := (terminalFamily_domain_slice A q w).mp hw.1
      exact le_of_lt hdom.2.2
    have hclosed : IsClosed {w : ℂ | w.im ≤ gT w.re} :=
      isClosed_le Complex.continuous_im ((G.room true p).continuous_good.comp Complex.continuous_re)
    exact (closure_minimal hsub hclosed) hz
  have hcl_F : - gF z.re ≤ z.im := by
    have hsub : A.window q ⊆ {w : ℂ | - gF w.re ≤ w.im} := by
      intro w hw
      have hdom := (terminalFamily_domain_slice A q w).mp hw.1
      exact le_of_lt hdom.2.1
    have hclosed : IsClosed {w : ℂ | - gF w.re ≤ w.im} :=
      isClosed_le (((G.room false p).continuous_good.comp Complex.continuous_re).neg) Complex.continuous_im
    exact (closure_minimal hsub hclosed) hz
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hle : gF z.re ≤ max (gT z.re) (gF z.re) := le_max_right _ _
    linarith
  · have hle : gT z.re ≤ max (gT z.re) (gF z.re) := le_max_left _ _
    linarith

private lemma closure_window_re_bound (A : ControlledTerminalFamily V p ell a last) (q : ℕ)
    {z : ℂ} (hz : z ∈ closure (A.window q)) :
    |z.re - A.anchor q| ≤ 1 := by
  have hsub : A.window q ⊆ {w : ℂ | |w.re - A.anchor q| ≤ 1} := by
    intro w hw
    have hw2 : |w.re - A.anchor q| < 1 := hw.2
    exact le_of_lt hw2
  have hclosed : IsClosed {w : ℂ | |w.re - A.anchor q| ≤ 1} :=
    isClosed_le (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const
  exact (closure_minimal hsub hclosed) hz

private lemma coordinate_eq_logarithm (A : ControlledTerminalFamily V p ell a last) (q : ℕ)
    {z : ℂ} (hz : z ∈ closure (A.window q)) :
    ∃ (s : Bool) (j : Fin m) (_hj : j ≤ p),
      z ∈ ((A.isolated q).narrowing.geometry.room s j).domain ∧
      A.coordinate q z = ((A.isolated q).narrowing.geometry.determination s j).logarithm p z := by
  let I := A.isolated q
  let G := I.narrowing.geometry
  have hcl : z ∈ closure (A.domain q) :=
    closure_mono (inter_subset_left (s := A.domain q) (t := {w | |w.re - A.anchor q| < 1})) hz
  rcases (terminalFamily_value_closure A q).1 z hcl with ⟨_, s, hterm⟩
  have hcoup : z ∈ coupledDomain G s p := hterm.1
  rcases hcoup with ⟨j, hj, hroom, _⟩
  have hinside : z ∈ (G.determination s j).domain := G.domain_inside s j hroom
  have hid := (G.determination s j).free_identity z hinside I.lastFree
  rw [I.last_free] at hid
  refine ⟨s, j, hj, hroom, ?_⟩
  exact hid.symm

/-- For each angular slack, eventually the last free logarithm has imaginary part at most
`π/2 + δ` on the closed window. Source: 03-separation.tex:1168–1186; 02-flags.tex:355–360. -/
theorem terminalFamily_angle_bound (A : ControlledTerminalFamily V p ell a last) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ q in atTop,
      ∀ z ∈ closure (A.window q), |(A.coordinate q z).im| ≤ Real.pi / 2 + δ := by
  intro δ hδ
  rcases angle_slack_ratio δ hδ with ⟨e, he_pos, he_half, he_ratio⟩
  have hopen : IsOpen (Iio e) := isOpen_Iio
  have he_nhds : Iio e ∈ 𝓝 (0 : ℝ) := hopen.mem_nhds he_pos
  have hevt_err : ∀ᶠ u in atTop, A.geometryError.value u < e :=
    A.geometryError.tends_zero.eventually he_nhds
  rcases Filter.eventually_atTop.mp hevt_err with ⟨U, hU⟩
  have hevt_anchor : ∀ᶠ q in atTop, U + 1 ≤ A.anchor q :=
    (Filter.tendsto_atTop.mp A.anchors_far) (U + 1)
  filter_upwards [hevt_anchor] with q hanchor z hz
  let I := A.isolated q
  let G := I.narrowing.geometry
  let P := I.next.test.path
  rcases coordinate_eq_logarithm A q hz with ⟨s, j, hj, hroom, hcoord⟩
  have hu_start : G.commonStart < z.re := by
    have hst := hroom.1
    rwa [G.common_start] at hst
  have hrate_pos : 0 < P.rate p z.re := by
    have hsp : (G.room s p).start < z.re := by
      rw [G.common_start]; exact hu_start
    exact G.rates_positive s p z.re hsp
  have hre_bound := closure_window_re_bound A q hz
  have hu_ge_U : U ≤ z.re := by
    have hle : A.anchor q - 1 ≤ z.re := by
      have := (abs_le.mp hre_bound).1
      linarith
    linarith
  have herr_le_e : G.error.value z.re ≤ e := by
    have herr_lt := hU z.re hu_ge_U
    have hgeom_err := A.geometry_error q z.re hu_start
    linarith
  have him_coord : |(A.coordinate q z).im - z.im * P.rate p z.re| ≤
      G.error.value z.re * |z.im| * P.rate p z.re := by
    rw [hcoord]
    exact G.angular_imaginary s j p z hj hroom
  have hcoord_le : |(A.coordinate q z).im| ≤ |z.im| * P.rate p z.re * (1 + G.error.value z.re) := by
    have hsub : (A.coordinate q z).im = (z.im * P.rate p z.re) + ((A.coordinate q z).im - z.im * P.rate p z.re) := by ring
    rw [hsub]
    have htri' := abs_add_le (z.im * P.rate p z.re) ((A.coordinate q z).im - z.im * P.rate p z.re)
    have hmul_abs : |z.im * P.rate p z.re| = |z.im| * P.rate p z.re := by
      rw [abs_mul, abs_of_pos hrate_pos]
    rw [hmul_abs] at htri'
    linarith
  have hgood_T := good_contour_rate_bound G true p hu_start
  have hgood_F := good_contour_rate_bound G false p hu_start
  have him_bound := closure_window_im_bound A q hz
  have herr_nonneg : 0 ≤ G.error.value z.re := G.error.nonnegative z.re
  have h1_sub_e : 0 < 1 - e := by linarith
  have hgood_T_pos : 0 < (G.room true p).good z.re :=
    ((G.room true p).collar_small z.re (by rwa [G.common_start])).1
  have hgood_F_pos : 0 < (G.room false p).good z.re :=
    ((G.room false p).collar_small z.re (by rwa [G.common_start])).1
  have hnonneg_T : 0 ≤ (G.room true p).good z.re * P.rate p z.re :=
    mul_nonneg hgood_T_pos.le hrate_pos.le
  have hnonneg_F : 0 ≤ (G.room false p).good z.re * P.rate p z.re :=
    mul_nonneg hgood_F_pos.le hrate_pos.le
  have hT_e : (G.room true p).good z.re * P.rate p z.re * (1 - e) ≤ Real.pi / 2 := by
    nlinarith
  have hF_e : (G.room false p).good z.re * P.rate p z.re * (1 - e) ≤ Real.pi / 2 := by
    nlinarith
  have hpos_factor : 0 ≤ P.rate p z.re * (1 - e) :=
    mul_nonneg hrate_pos.le h1_sub_e.le
  have hmax_e : |z.im| * P.rate p z.re * (1 - e) ≤ Real.pi / 2 := by
    rcases le_total ((G.room true p).good z.re) ((G.room false p).good z.re) with hle | hle
    · rw [max_eq_right hle] at him_bound
      have hmul := mul_le_mul_of_nonneg_right him_bound hpos_factor
      have hring1 : |z.im| * (P.rate p z.re * (1 - e)) = |z.im| * P.rate p z.re * (1 - e) := by ring
      have hring2 : (G.room false p).good z.re * (P.rate p z.re * (1 - e)) =
          (G.room false p).good z.re * P.rate p z.re * (1 - e) := by ring
      rw [hring1, hring2] at hmul
      exact hmul.trans hF_e
    · rw [max_eq_left hle] at him_bound
      have hmul := mul_le_mul_of_nonneg_right him_bound hpos_factor
      have hring1 : |z.im| * (P.rate p z.re * (1 - e)) = |z.im| * P.rate p z.re * (1 - e) := by ring
      have hring2 : (G.room true p).good z.re * (P.rate p z.re * (1 - e)) =
          (G.room true p).good z.re * P.rate p z.re * (1 - e) := by ring
      rw [hring1, hring2] at hmul
      exact hmul.trans hT_e
  have hprod_le : |z.im| * P.rate p z.re * (1 + G.error.value z.re) ≤ (Real.pi / 2) * (1 + e) / (1 - e) := by
    rw [le_div_iff₀ h1_sub_e]
    have h1 : |z.im| * P.rate p z.re * (1 + G.error.value z.re) * (1 - e) =
        (|z.im| * P.rate p z.re * (1 - e)) * (1 + G.error.value z.re) := by ring
    rw [h1]
    have hfac : 1 + G.error.value z.re ≤ 1 + e := by linarith
    have hnonneg_fac : 0 ≤ 1 + G.error.value z.re := by linarith [herr_nonneg]
    have hpi_pos : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have h2 : (|z.im| * P.rate p z.re * (1 - e)) * (1 + G.error.value z.re) ≤
        (Real.pi / 2) * (1 + G.error.value z.re) :=
      mul_le_mul_of_nonneg_right hmax_e hnonneg_fac
    have h3 : (Real.pi / 2) * (1 + G.error.value z.re) ≤ (Real.pi / 2) * (1 + e) :=
      mul_le_mul_of_nonneg_left hfac hpi_pos
    exact h2.trans h3
  exact hcoord_le.trans (hprod_le.trans he_ratio)

end Hilbert16.Separation
