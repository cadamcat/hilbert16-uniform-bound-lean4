import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Family
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Additive.LetterDef
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Pending.ActionLower
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Pending.PointMem
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Small
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Subarc
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Covers
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixSmallCover
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Damped additive letters cover the large-action subarcs

Fix a sign `σ` and a finite family of explicit damped additive rooms with
libraries. The letters are indexed by a pair of literal charts, the endpoint
of the inner action, a room of the family and a pair of balls of a finite
cover of the realized arguments on which `σ H₀ > 0`; the input endpoint is the
damped one. Every actual subarc starting on the branch with sign `σ`, inner
action above every threshold and outer value above four times the inner
action is represented by one of them.
Source: 10-terminal.tex:281–330.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace SimpleNonzeroForm

variable (Fm : SimpleNonzeroForm N)

/-- The invariant `γ` is constant along actual path segments on the branch. -/
theorem gammaAt_const (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane)
    (start finish : ℝ) (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp)
    {t s : ℝ} (ht : t ∈ Icc start finish) (hs : s ∈ Icc start finish) :
    Fm.gammaAt V curve t = Fm.gammaAt V curve s := by
  have hc := Fm.gamma_const V hV curve start finish hγ hsupp t ht s hs
  simp only at hc
  have hb := Fm.base_const V curve t s
  simp only [waAt] at hb
  unfold gammaAt
  dsimp only
  rw [hb]
  calc _ = Fm.base (boxArg N (A.parameter V) (chartAlong P V curve s)) /
          |Fm.base (boxArg N (A.parameter V) (chartAlong P V curve s))| *
        (N.amplitude (A.parameter V) * (chartAlong P V curve t).1 ^ (N.clockPower : ℝ) *
          Fm.rest (boxArg N (A.parameter V) (chartAlong P V curve t))) / (N.clockPower : ℝ) := by
        ring
    _ = _ := by rw [hc]; ring

/-- The action takes different values at the two ends of an actual subarc on
the branch: its derivative never vanishes. -/
theorem actionAt_ne (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane)
    (start finish : ℝ) (hsf : start < finish)
    (hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s)
    (hsupp : ∀ s ∈ Icc start finish,
      Fin.append (A.parameter V) (planeCoordinates (curve s)) ∈ Fm.supp) :
    Fm.actionAt V curve start ≠ Fm.actionAt V curve finish := by
  have hd : ∀ s ∈ Icc start finish, ∃ a' : ℝ, HasDerivAt (Fm.actionAt V curve) a' s ∧ a' ≠ 0 :=
    fun s hs => by
      obtain ⟨a', h1, h2, -⟩ := Fm.dynamics_action V hV curve start finish hγ hsupp s hs
      exact ⟨a', h1, h2⟩
  choose! a' ha' ha'0 using hd
  intro heq
  obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hsf
    (fun s hs => (ha' s hs).continuousAt.continuousWithinAt) heq
    (fun s hs => ha' s (Ioo_subset_Icc_self hs))
  exact ha'0 c (Ioo_subset_Icc_self hc) hc0

/-- A sign of `σ H₀` at one point of a doubled ball in the reading domain holds
on the whole doubled ball. -/
theorem sign_on_ball {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {c w0 : Space (N.factor.ordinaryCount + N.profiles.count + 1)} {ρ : ℝ}
    (hball : ball c (2 * ρ) ⊆ Fm.dom) (hw0 : w0 ∈ ball c (2 * ρ))
    (h0 : 0 < σ * Fm.base w0) : ∀ w ∈ ball c (2 * ρ), 0 < σ * Fm.base w := by
  intro w hw
  by_contra hneg
  have hcont : ContinuousOn (fun u => σ * Fm.base u) (ball c (2 * ρ)) :=
    continuousOn_const.mul (Fm.base_analytic.continuousOn.mono hball)
  have hiv := (convex_ball c (2 * ρ)).isPreconnected.intermediate_value hw hw0 hcont
  obtain ⟨u, hu, hu0⟩ := hiv ⟨not_lt.mp hneg, h0.le⟩
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  exact mul_ne_zero hσ0 (Fm.base_ne u (hball hu)) hu0

end SimpleNonzeroForm

section Family

variable (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
  (Fa : AddFamily Fm hlam σ hσ)
  {nb : ℕ} (c : Fin nb → Space (N.factor.ordinaryCount + N.profiles.count + 1)) (ρ : Fin nb → ℝ)
  (hρ : ∀ b, 0 < ρ b) (hball : ∀ b, ball (c b) (2 * ρ b) ⊆ Fm.dom)

/-- A ball of the cover on whose double `σ H₀ > 0`. -/
def SignBall (σ : ℝ) (b : Fin nb) : Prop := ∀ w ∈ ball (c b) (2 * ρ b), 0 < σ * Fm.base w

/-- The index of a damped additive letter. -/
abbrev AddIdx (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) :=
  {t : Fin L0.count × Fin L0.count × Bool × Fin Fa.count × Fin nb × Fin nb //
    SignBall Fm c ρ σ t.2.2.2.2.1 ∧ SignBall Fm c ρ σ t.2.2.2.2.2}

open Classical in
/-- The input end is the inner end for `σ = -1` and the outer end otherwise. -/
def fwdOf (σ : ℝ) (lowLeft : Bool) : Bool := if σ = -1 then lowLeft else !lowLeft

theorem fwdOf_dir {σ : ℝ} (hσ : σ = -1 ∨ σ = 1) (lowLeft : Bool) :
    (σ = -1 ∧ fwdOf σ lowLeft = lowLeft) ∨ (σ = 1 ∧ fwdOf σ lowLeft = !lowLeft) := by
  rcases hσ with h | h
  · left; exact ⟨h, by simp [fwdOf, h]⟩
  · right; refine ⟨h, ?_⟩; simp [fwdOf, h]; norm_num

include hρ hball in
/-- The damped additive letter data of an index. -/
def addData (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (t : AddIdx Fm hlam hσ Fa c ρ L0) : NzAddData Fm hlam where
  σ := σ
  hσ := hσ
  lowLeft := t.1.2.2.1
  fwd := fwdOf σ t.1.2.2.1
  dir := fwdOf_dir hσ _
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
  sign_L := t.2.1
  sign_R := t.2.2

/-- The damped additive letter of an index. -/
def addLetter (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (t : AddIdx Fm hlam hσ Fa c ρ L0) : TerminalLetter :=
  (addData Fm hlam hσ Fa c ρ hρ hball L0 t).letter L0 t.1.1 t.1.2.1 (Fa.lib t.1.2.2.2.1)

include hρ hball in
/-- Damped additive letters represent every actual subarc starting on the
branch with sign `σ`, inner action above the thresholds and outer value above
four times the inner action. -/
theorem add_letter_subarc (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    {K : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1))}
    (hK : ∀ x ∈ Fm.supp, boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) ∈ K)
    (hcov : ∀ w ∈ K, ∃ b, w ∈ ball (c b) (ρ b))
    (hamp : ∀ q, 2 * Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ (Fa.M q).amp)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hsupp : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp)
    (hsig : 0 < σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)))
    (hthr : ∀ q, (Fa.M q).thr < Fm.actionLo V curve start finish)
    (h4 : 4 * Fm.actionLo V curve start finish < Fm.outerAction V curve start finish) :
    ∃ t, Nonempty (TerminalSubarc (addLetter Fm hlam hσ Fa c ρ hρ hball L0 t) V curve start finish) := by
  have hV := h.degree
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hregS := h.admissible start hst
  have hregF := h.admissible finish hfi
  have hγ : ∀ s ∈ Icc start finish, HasDerivAt curve (V.toFun (curve s)) s := fun s _ => h.solution s
  have hsup := Fm.supp_path V hV curve start finish hγ h.admissible hsupp
  obtain ⟨i, hi⟩ := L0.covered V hV (curve start) hregS
  obtain ⟨j, hj⟩ := L0.covered V hV (curve finish) hregF
  set p := A.parameter V with hp
  have hwS : boxArg N p (chartAlong P V curve start) ∈ K := by
    have := hK _ (hsup start hst); rwa [append_castAdd_param] at this
  have hwF : boxArg N p (chartAlong P V curve finish) ∈ K := by
    have := hK _ (hsup finish hfi); rwa [append_castAdd_param] at this
  obtain ⟨bL, hbL⟩ := hcov _ hwS
  obtain ⟨bR, hbR⟩ := hcov _ hwF
  obtain ⟨q, hq⟩ := Fa.cover _ (hsup start hst)
  rw [append_castAdd_param] at hq
  have hbeq : Fm.base (boxArg N p (chartAlong P V curve finish)) =
      Fm.base (boxArg N p (chartAlong P V curve start)) := Fm.base_const V curve finish start
  have hgL : SignBall Fm c ρ σ bL :=
    Fm.sign_on_ball hσ (hball bL) (ball_subset_ball (by linarith [hρ bL]) hbL) hsig
  have hgR : SignBall Fm c ρ σ bR :=
    Fm.sign_on_ball hσ (hball bR) (ball_subset_ball (by linarith [hρ bR]) hbR)
      (by rw [hbeq]; exact hsig)
  set lowLeft := decide (Fm.actionAt V curve start < Fm.actionAt V curve finish) with hlow
  set t : AddIdx Fm hlam hσ Fa c ρ L0 := ⟨(i, j, lowLeft, q, bL, bR), hgL, hgR⟩ with ht
  refine ⟨t, ?_⟩
  set G := addData Fm hlam hσ Fa c ρ hρ hball L0 t with hG
  have hne := Fm.actionAt_ne V hV curve start finish h.ordered hγ hsup
  set tq := if G.lowLeft then start else finish with htq
  set tp := if G.lowLeft then finish else start with htp
  set ti := if G.fwd then start else finish with hti
  have hGl : G.lowLeft = lowLeft := rfl
  have htqI : tq ∈ Icc start finish := by rw [htq]; split_ifs <;> assumption
  have htpI : tp ∈ Icc start finish := by rw [htp]; split_ifs <;> assumption
  have htiI : ti ∈ Icc start finish := by rw [hti]; split_ifs <;> assumption
  have hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp := by
    rw [htq, htp, hGl, hlow]
    by_cases hc : Fm.actionAt V curve start < Fm.actionAt V curve finish
    · simpa only [hc, decide_true, ite_true] using hc
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
      exact lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hne)
  have hlo : Fm.actionLo V curve start finish = Fm.actionAt V curve tq := by
    unfold SimpleNonzeroForm.actionLo
    rw [htq, hGl, hlow]
    by_cases hc : Fm.actionAt V curve start < Fm.actionAt V curve finish
    · simp only [hc, decide_true, ite_true]; exact min_eq_left hc.le
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]; exact min_eq_right (not_lt.mp hc)
  have hhi : Fm.actionHi V curve start finish = Fm.actionAt V curve tp := by
    unfold SimpleNonzeroForm.actionHi
    rw [htp, hGl, hlow]
    by_cases hc : Fm.actionAt V curve start < Fm.actionAt V curve finish
    · simp only [hc, decide_true, ite_true]; exact max_eq_right hc.le
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]; exact max_eq_left (not_lt.mp hc)
  have hout : Fm.outerAction V curve start finish = Fm.outerAt V curve tq tp := by
    unfold SimpleNonzeroForm.outerAction SimpleNonzeroForm.outerAt
    rw [hlo, hhi, Fm.gammaAt_const V hV curve start finish hγ hsup hst htqI]
  have hmem := addPointAt_mem Fm hlam G.M V curve (ti := ti) (hsup tq htqI) (hsup tp htpI)
    (hsup ti htiI) hlt (by rw [← hlo, ← hout]; exact h4) (by rw [← hlo]; exact hthr q) (hamp q) hq
  have hb := G.base_of_actual L0 i j V curve start finish h hi hj hbL
    (by have := Fm.supp_arg _ hsupp; rwa [append_castAdd_param] at this) hbR
    (hsup start hst) (hsup finish hfi) hmem.1 hmem.2
  exact G.terminal_subarc L0 i j (Fa.lib q) V hV curve start finish h hb

end Family

/-- For one sign and one finite family of explicit rooms, damped additive
letters cover every subarc starting on the branch with that sign, inner action
above every threshold and large action ratio. -/
theorem add_cover_of_family (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    (Fa : AddFamily Fm hlam σ hσ)
    (hamp : ∀ q, 2 * Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ (Fa.M q).amp)
    {T : ℝ} (hT : ∀ q, (Fa.M q).thr < T) :
    SubarcCover P (fun V curve start finish =>
      Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp ∧
      0 < σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)) ∧
      T ≤ Fm.actionLo V curve start finish ∧
      4 * Fm.actionLo V curve start finish < Fm.outerAction V curve start finish) := by
  classical
  obtain ⟨K, hKc, hKdom, hK⟩ := Fm.phys_dom
  obtain ⟨nb, c, ρ, hρ, hball, hcov⟩ := exists_dom_ball_cover hKc Fm.dom_open hKdom
  exact SubarcCover.of_finite (addLetter Fm hlam hσ Fa c ρ hρ hball L0)
    fun V curve start finish h hc =>
      add_letter_subarc Fm hlam hσ Fa c ρ hρ hball L0 hK hcov hamp V curve start finish h hc.1
        hc.2.1 (fun q => (hT q).trans_le hc.2.2.1) hc.2.2.2

end Hilbert16.BoxKernels
