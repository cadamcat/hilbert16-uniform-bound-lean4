import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.DampedMixed.Passage
import Hilbert16.BoxKernels.PowerNozero.Family
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleZero.Covers
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixFamily
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixRep
import Hilbert16.BoxKernels.SimpleZero.MixSmall
import Hilbert16.BoxKernels.SimpleZero.MixTerminal
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.BoxKernels.SimpleZero.Readings
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Damped mixed letters cover the subarcs with small readings

Fix an orientation `κ` and a finite family of damped rooms with libraries.
The letters are indexed by a pair of literal charts, a direction, a room of
the family and a pair of balls of a finite cover of the realized arguments on
which `κ b̄ < 0`. Every actual subarc of positive clock length on which
`κ b̄ < 0` and whose realized profiles and linear states at both ends are
below every room is represented by one of them: the direction is the damped
one, `κ Δθ > 0`. The two orientations together cover every subarc of
positive clock length with small readings.
Source: 10-terminal.tex:220–252.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- A family of letters indexed by a finite type gives a cover. -/
theorem SubarcCover.of_finite {ι : Type*} [Finite ι] (letter : ι → TerminalLetter)
    {S : PolynomialVectorField → (ℝ → Plane) → ℝ → ℝ → Prop}
    (h : ∀ V curve start finish, ScalarSubarc P V curve start finish → S V curve start finish →
      ∃ t, Nonempty (TerminalSubarc (letter t) V curve start finish)) :
    SubarcCover P S := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, fun k => letter (e.symm k), fun V curve start finish hs hS => ?_⟩
  obtain ⟨t, ht⟩ := h V curve start finish hs hS
  exact ⟨e t, by simpa using ht⟩

namespace SimpleZeroForm

variable (Fm : SimpleZeroForm N)

/-- Positive clock length and realized profiles and linear states below `δ`
at both ends. -/
def SmallEnds (δ : ℝ) (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ) : Prop :=
  0 < Fm.lengthOf V curve start finish ∧
    (∀ jj, |Fm.profAt V curve start jj| < δ ∧ |Fm.profAt V curve finish jj| < δ) ∧
    |Fm.linAt V curve start| < δ ∧ |Fm.linAt V curve finish| < δ

/-- A sign of `κ b̄` at one point of a doubled ball in the reading domain
holds on the whole doubled ball. -/
theorem damp_on_ball {κ : ℝ} (hκ : κ * κ = 1) {c w0 : Space (N.factor.ordinaryCount + N.profiles.count + 1)}
    {ρ : ℝ} (hball : ball c (2 * ρ) ⊆ Fm.dom) (hw0 : w0 ∈ ball c (2 * ρ))
    (h0 : κ * Fm.bbar w0 < 0) : ∀ w ∈ ball c (2 * ρ), κ * Fm.bbar w < 0 := by
  intro w hw
  by_contra hneg
  have hcont : ContinuousOn (fun u => κ * Fm.bbar u) (ball c (2 * ρ)) :=
    continuousOn_const.mul (Fm.bbar_analytic.continuousOn.mono hball)
  have hiv := (convex_ball c (2 * ρ)).isPreconnected.intermediate_value hw0 hw hcont
  obtain ⟨u, hu, hu0⟩ := hiv ⟨h0.le, not_lt.mp hneg⟩
  have hκ0 : κ ≠ 0 := by rintro rfl; simp at hκ
  exact mul_ne_zero hκ0 (Fm.bbar_ne u (hball hu)) hu0

theorem sign_of_damp {κ b : ℝ} (hκ : κ * κ = 1) (h : κ * b < 0) : -κ * b = |b| := by
  have habs : |κ| = 1 := by
    have h1 : |κ| * |κ| = 1 := by rw [← abs_mul, hκ, abs_one]
    nlinarith [abs_nonneg κ]
  calc -κ * b = -(κ * b) := by ring
    _ = |κ * b| := (abs_of_neg h).symm
    _ = |b| := by rw [abs_mul, habs, one_mul]

end SimpleZeroForm

section Family

variable (Fm : SimpleZeroForm N) {κ : ℝ} (hκ : κ * κ = 1) (Fa : MixFamily Fm κ)
  {nb : ℕ} (c : Fin nb → Space (N.factor.ordinaryCount + N.profiles.count + 1)) (ρ : Fin nb → ℝ)
  (hρ : ∀ b, 0 < ρ b) (hball : ∀ b, ball (c b) (2 * ρ b) ⊆ Fm.dom)

/-- A ball of the cover on whose double `κ b̄ < 0`. -/
def DampBall (κ : ℝ) (b : Fin nb) : Prop :=
  ∀ w ∈ ball (c b) (2 * ρ b), κ * Fm.bbar w < 0

/-- The index of a small damped mixed letter. -/
abbrev SmallIdx (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) :=
  {t : Fin L0.count × Fin L0.count × Bool × Fin Fa.count × Fin nb × Fin nb //
    DampBall Fm c ρ κ t.2.2.2.2.1 ∧ DampBall Fm c ρ κ t.2.2.2.2.2}

include hκ hρ hball in
/-- The damped mixed letter data of an index. -/
def smallData (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (t : SmallIdx Fm Fa c ρ L0) : MixData Fm where
  κ := κ
  κ_sq := hκ
  s0 := -κ
  fwd := t.1.2.2.1
  ω0 := Fa.ω0 t.1.2.2.2.1
  hω0 := Fa.hω0 t.1.2.2.2.1
  M := Fa.M t.1.2.2.2.1
  cL := c t.1.2.2.2.2.1
  cR := c t.1.2.2.2.2.2
  ρL := ρ t.1.2.2.2.2.1
  ρR := ρ t.1.2.2.2.2.2
  ρL_pos := hρ _
  ρR_pos := hρ _
  ballL := hball _
  ballR := hball _
  damp_L := t.2.1
  damp_R := t.2.2
  sign_L := fun w hw => SimpleZeroForm.sign_of_damp hκ (t.2.1 w hw)
  sign_R := fun w hw => SimpleZeroForm.sign_of_damp hκ (t.2.2 w hw)

/-- The small damped mixed letter of an index. -/
def smallLetter (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (t : SmallIdx Fm Fa c ρ L0) : TerminalLetter :=
  (smallData Fm hκ Fa c ρ hρ hball L0 t).letter L0 t.1.1 t.1.2.1 (Fa.lib t.1.2.2.2.1)

include hκ hρ hball in
/-- Small damped mixed letters represent every actual subarc of positive
clock length with `κ b̄ < 0` and small readings. -/
theorem small_letter_subarc (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    {K : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1))}
    (hK : ∀ x ∈ Fm.supp, boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) ∈ K)
    (hcov : ∀ w ∈ K, ∃ b, w ∈ ball (c b) (ρ b))
    {δ : ℝ} (hδ : ∀ q, δ ≤ (Fa.M q).amp ∧ δ ≤ (Fa.M q).inRad)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hsupp : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp)
    (hdamp : κ * Fm.bbar (boxArg N (A.parameter V) (chartAlong P V curve start)) < 0)
    (hsmall : Fm.SmallEnds δ V curve start finish) :
    ∃ t, Nonempty (TerminalSubarc (smallLetter Fm hκ Fa c ρ hρ hball L0 t) V curve start finish) := by
  obtain ⟨hlen, hY, hvS, hvF⟩ := hsmall
  have hV := h.degree
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hregS := h.admissible start hst
  have hregF := h.admissible finish hfi
  have hsup := Fm.supp_path V hV curve start finish (fun s _ => h.solution s) h.admissible hsupp
  obtain ⟨i, hi⟩ := L0.covered V hV (curve start) hregS
  obtain ⟨j, hj⟩ := L0.covered V hV (curve finish) hregF
  set p := A.parameter V with hp
  have hwS : boxArg N p (chartAlong P V curve start) ∈ K := by
    have := hK _ (hsup start hst)
    rwa [append_castAdd_param] at this
  have hwF : boxArg N p (chartAlong P V curve finish) ∈ K := by
    have := hK _ (hsup finish hfi)
    rwa [append_castAdd_param] at this
  obtain ⟨bL, hbL⟩ := hcov _ hwS
  obtain ⟨bR, hbR⟩ := hcov _ hwF
  obtain ⟨q, hq⟩ := Fa.cover _ (hsup start hst)
  rw [append_castAdd_param] at hq
  have hbeq : Fm.bbar (boxArg N p (chartAlong P V curve finish)) =
      Fm.bbar (boxArg N p (chartAlong P V curve start)) :=
    Fm.bbar_path V hV curve start finish (fun s _ => h.solution s) hsup finish hfi
  have hgL : DampBall Fm c ρ κ bL :=
    Fm.damp_on_ball hκ (hball bL) (ball_subset_ball (by linarith [hρ bL]) hbL) hdamp
  have hgR : DampBall Fm c ρ κ bR :=
    Fm.damp_on_ball hκ (hball bR) (ball_subset_ball (by linarith [hρ bR]) hbR)
      (by rw [hbeq]; exact hdamp)
  set θS := Fm.clockAt V curve start
  set θF := Fm.clockAt V curve finish
  set fwd := decide (0 < κ * (θF - θS)) with hfwd
  set t : SmallIdx Fm Fa c ρ L0 := ⟨(i, j, fwd, q, bL, bR), hgL, hgR⟩ with ht
  refine ⟨t, ?_⟩
  set G := smallData Fm hκ Fa c ρ hρ hball L0 t with hG
  have hκ0 : κ ≠ 0 := by rintro rfl; simp at hκ
  have hlen' : 0 < G.κ * (if G.fwd then θF - θS else θS - θF) := by
    show 0 < κ * (if fwd then θF - θS else θS - θF)
    by_cases hc : 0 < κ * (θF - θS)
    · have : fwd = true := by rw [hfwd]; exact decide_eq_true hc
      rw [this, if_pos rfl]; exact hc
    · have : fwd = false := by rw [hfwd]; exact decide_eq_false hc
      rw [this]
      simp only [Bool.false_eq_true, ite_false]
      have hne : θF - θS ≠ 0 := by
        intro h0
        have : Fm.lengthOf V curve start finish = 0 := by
          show |θF - θS| = 0; rw [h0, abs_zero]
        linarith
      have hne' : κ * (θF - θS) ≠ 0 := mul_ne_zero hκ0 hne
      have hlt : κ * (θF - θS) < 0 := lt_of_le_of_ne (not_lt.mp hc) hne'
      linarith
  have hYr : ∀ jj, |Fm.profAt V curve start jj| < G.M.amp ∧
      |Fm.profAt V curve finish jj| < G.M.amp := fun jj =>
    ⟨(hY jj).1.trans_le (hδ q).1, (hY jj).2.trans_le (hδ q).1⟩
  have hvr : |if G.fwd then Fm.linAt V curve start else Fm.linAt V curve finish| < G.M.inRad := by
    show |if fwd then Fm.linAt V curve start else Fm.linAt V curve finish| < (Fa.M q).inRad
    cases fwd
    · exact hvF.trans_le (hδ q).2
    · exact hvS.trans_le (hδ q).2
  have hω : ‖N.factor.ordinary (A.parameter V) - G.ω0‖ < G.M.pSlack := hq
  have hsL : boxArg N (A.parameter V) (chartAlong P V curve start) ∈ Fm.suppDom := by
    have := Fm.supp_arg _ hsupp
    rwa [append_castAdd_param] at this
  have hb := G.base_of_actual L0 i j V curve start finish h hi hj hbL hsL hbR hlen' hYr hvr hω
  exact G.terminal_subarc L0 i j (Fa.lib q) V hV curve start finish h hb

end Family

/-- For one orientation and one finite family of rooms, the small damped
mixed letters cover every subarc of positive clock length with `κ b̄ < 0`
whose readings are below every room. -/
theorem mixed_small_cover_of_family (Fm : SimpleZeroForm N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) {κ : ℝ} (hκ : κ * κ = 1)
    (Fa : MixFamily Fm κ) {δ : ℝ} (hδ : ∀ q, δ ≤ (Fa.M q).amp ∧ δ ≤ (Fa.M q).inRad) :
    SubarcCover P (fun V curve start finish =>
      Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp ∧
      κ * Fm.bbar (boxArg N (A.parameter V) (chartAlong P V curve start)) < 0 ∧
        Fm.SmallEnds δ V curve start finish) := by
  classical
  obtain ⟨K, hKc, hKdom, hK⟩ := Fm.phys_dom
  obtain ⟨nb, c, ρ, hρ, hball, hcov⟩ := exists_dom_ball_cover hKc Fm.dom_open hKdom
  exact SubarcCover.of_finite (smallLetter Fm hκ Fa c ρ hρ hball L0)
    fun V curve start finish h hc =>
      small_letter_subarc Fm hκ Fa c ρ hρ hball L0 hK hcov hδ V curve start finish h hc.1 hc.2.1 hc.2.2

/-- Damped mixed letters cover every subarc of positive clock length whose
realized profiles and linear states at both ends are below a fixed size.
Source: 10-terminal.tex:220–252. -/
theorem simple_zero_mixed_small_cover (Fm : SimpleZeroForm N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) :
    ∃ δ > 0, SubarcCover P (fun V curve start finish =>
      Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp ∧
        Fm.SmallEnds δ V curve start finish) := by
  obtain ⟨F1⟩ := exists_mixFamily Fm 1
  obtain ⟨F2⟩ := exists_mixFamily Fm (-1)
  obtain ⟨δ1, hδ1, hδ1'⟩ := exists_pos_lower (fun q => min (F1.M q).amp (F1.M q).inRad)
    (fun q => lt_min (F1.M q).amp_pos (F1.M q).inRad_pos)
  obtain ⟨δ2, hδ2, hδ2'⟩ := exists_pos_lower (fun q => min (F2.M q).amp (F2.M q).inRad)
    (fun q => lt_min (F2.M q).amp_pos (F2.M q).inRad_pos)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, ?_⟩
  have h1 := mixed_small_cover_of_family Fm L0 (by norm_num) F1 (δ := min δ1 δ2)
    (fun q => ⟨(min_le_left _ _).trans ((hδ1' q).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((hδ1' q).trans (min_le_right _ _))⟩)
  have h2 := mixed_small_cover_of_family Fm L0 (by norm_num) F2 (δ := min δ1 δ2)
    (fun q => ⟨(min_le_right _ _).trans ((hδ2' q).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((hδ2' q).trans (min_le_right _ _))⟩)
  refine (h1.union h2).mono ?_
  intro V curve start finish h hs
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  obtain ⟨K, -, hKdom, hK⟩ := Fm.phys_dom
  have hw := hKdom (hK _ hs.1)
  rw [append_castAdd_param] at hw
  have hb0 := Fm.bbar_ne _ hw
  rcases lt_or_gt_of_ne hb0 with hneg | hpos
  · exact Or.inl ⟨hs.1, by simp only [one_mul]; exact hneg, hs.2⟩
  · exact Or.inr ⟨hs.1, by simp only [neg_mul, one_mul, neg_lt_zero]; exact hpos, hs.2⟩

end Hilbert16.BoxKernels
