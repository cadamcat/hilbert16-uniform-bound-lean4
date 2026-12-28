import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Cover
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Family
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Family
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.LetterDef
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Pending.OuterPos
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Pending.ZoneMem
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Room
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Small
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Subarc
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Cover
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Family
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Path
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleZero.Covers
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixSmallCover
import Hilbert16.BoxKernels.SimpleZero.Ops
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalModels.ComplexActionField
/-!
# Ordinary letters cover the bounded-ratio subarcs of bounded length

Fix a sign `σ`, its damped orientation and a finite family of ordinary rooms
with kernel balls. The letters are indexed by a pair of literal charts, the
endpoint of the inner action, a room, a kernel ball of the room and a pair of
balls of a finite cover of the realized arguments on which `σ H₀ > 0`. Every
actual subarc starting on the branch with sign `σ`, outer value at most four
times the inner action and additive length below the bound is represented by
one of them.
Source: 10-terminal.tex:331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

section Family

variable (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0) {σ : ℝ}
  (hσ : σ = -1 ∨ σ = 1) {rev : Bool} (hrev : (σ = -1 ∧ rev = false) ∨ (σ = 1 ∧ rev = true))
  {S₀ : ℝ} (Fa : OrdFamily Fm hlam rev S₀)
  {nb : ℕ} (c : Fin nb → Space (N.factor.ordinaryCount + N.profiles.count + 1)) (ρ : Fin nb → ℝ)
  (hρ : ∀ b, 0 < ρ b) (hball : ∀ b, ball (c b) (2 * ρ b) ⊆ Fm.dom)

/-- The index of an ordinary letter. -/
abbrev OrdIdx (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) :=
  {t : Fin L0.count × Fin L0.count × Bool × (Σ q : Fin Fa.count, Fin (Fa.nb q)) × Fin nb × Fin nb //
    SignBall Fm c ρ σ t.2.2.2.2.1 ∧ SignBall Fm c ρ σ t.2.2.2.2.2}

include hρ hball in
/-- The ordinary letter data of an index. -/
def ordData (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (t : OrdIdx Fm hlam Fa c ρ L0 (σ := σ)) : NzOrdData Fm hlam where
  σ := σ
  hσ := hσ
  rev := rev
  hrev := hrev
  lowLeft := t.1.2.2.1
  fwd := fwdOf σ t.1.2.2.1
  dir := fwdOf_dir hσ _
  C := Fa.C t.1.2.2.2.1.1
  M := Fa.M t.1.2.2.2.1.1
  c₀ := Fa.c t.1.2.2.2.1.1 t.1.2.2.2.1.2
  r₀ := Fa.ρ t.1.2.2.2.1.1 t.1.2.2.2.1.2
  r₀_pos := Fa.hρ _ _
  ball₀ := Fa.hball _ _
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

/-- The ordinary letter of an index. -/
def ordLetter (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (t : OrdIdx Fm hlam Fa c ρ L0 (σ := σ)) : TerminalLetter :=
  (ordData Fm hlam hσ hrev Fa c ρ hρ hball L0 t).letter L0 t.1.1 t.1.2.1

include hρ hball in
/-- Ordinary letters represent every actual subarc starting on the branch with
sign `σ`, outer value at most four times the inner action and additive length
below the bound. -/
theorem ord_letter_subarc (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    {K : Set (Space (N.factor.ordinaryCount + N.profiles.count + 1))}
    (hK : ∀ x ∈ Fm.supp, boxArg N (fun i => x (Fin.castAdd 2 i)) (P.coordinate x) ∈ K)
    (hcov : ∀ w ∈ K, ∃ b, w ∈ ball (c b) (ρ b))
    (hsize : OrdSize Fm hlam)
    (V : PolynomialVectorField) (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hsupp : Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp)
    (hsig : 0 < σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)))
    (hS : Fm.outerAction V curve start finish - Fm.actionLo V curve start finish < S₀)
    (h4 : Fm.outerAction V curve start finish ≤ 4 * Fm.actionLo V curve start finish) :
    ∃ t, Nonempty (TerminalSubarc (ordLetter Fm hlam hσ hrev Fa c ρ hρ hball L0 t)
      V curve start finish) := by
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
  have hbeq : Fm.base (boxArg N p (chartAlong P V curve finish)) =
      Fm.base (boxArg N p (chartAlong P V curve start)) := Fm.base_const V curve finish start
  have hgL : SignBall Fm c ρ σ bL :=
    Fm.sign_on_ball hσ (hball bL) (ball_subset_ball (by linarith [hρ bL]) hbL) hsig
  have hgR : SignBall Fm c ρ σ bR :=
    Fm.sign_on_ball hσ (hball bR) (ball_subset_ball (by linarith [hρ bR]) hbR)
      (by rw [hbeq]; exact hsig)
  set lowLeft := decide (Fm.actionAt V curve start < Fm.actionAt V curve finish) with hlow
  have hne := Fm.actionAt_ne V hV curve start finish h.ordered hγ hsup
  set tq := if lowLeft then start else finish with htq
  set tp := if lowLeft then finish else start with htp
  set ti := if fwdOf σ lowLeft then start else finish with hti
  have htqI : tq ∈ Icc start finish := by rw [htq]; split_ifs <;> assumption
  have htpI : tp ∈ Icc start finish := by rw [htp]; split_ifs <;> assumption
  have htiI : ti ∈ Icc start finish := by rw [hti]; split_ifs <;> assumption
  have hlt : Fm.actionAt V curve tq < Fm.actionAt V curve tp := by
    rw [htq, htp, hlow]
    by_cases hc : Fm.actionAt V curve start < Fm.actionAt V curve finish
    · simpa only [hc, decide_true, ite_true] using hc
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
      exact lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hne)
  have hlo : Fm.actionLo V curve start finish = Fm.actionAt V curve tq := by
    unfold SimpleNonzeroForm.actionLo
    rw [htq, hlow]
    by_cases hc : Fm.actionAt V curve start < Fm.actionAt V curve finish
    · simp only [hc, decide_true, ite_true]; exact min_eq_left hc.le
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]; exact min_eq_right (not_lt.mp hc)
  have hhi : Fm.actionHi V curve start finish = Fm.actionAt V curve tp := by
    unfold SimpleNonzeroForm.actionHi
    rw [htp, hlow]
    by_cases hc : Fm.actionAt V curve start < Fm.actionAt V curve finish
    · simp only [hc, decide_true, ite_true]; exact max_eq_right hc.le
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]; exact max_eq_left (not_lt.mp hc)
  have hout : Fm.outerAction V curve start finish = Fm.outerAt V curve tq tp := by
    unfold SimpleNonzeroForm.outerAction SimpleNonzeroForm.outerAt
    rw [hlo, hhi, Fm.gammaAt_const V hV curve start finish hγ hsup hst htqI]
  have h4' : Fm.outerAt V curve tq tp ≤ 4 * Fm.actionAt V curve tq := by
    rw [← hout, ← hlo]; exact h4
  obtain ⟨hω, hχ, hδ, hM, hrat⟩ :=
    ordTuple_zone Fm hlam V curve (hsup tq htqI) (hsup tp htpI) hlt h4' hsize
  have hsz := OrdSize.size_le Fm hlam hsize
  have hzone : (N.factor.ordinary (A.parameter V), Fm.ampAt V curve tq tp,
      Fm.gammaAt V curve tq / Fm.actionAt V curve tq,
      (Fm.outerAt V curve tq tp - Fm.actionAt V curve tq) / Fm.actionAt V curve tq) ∈
      ordZone Fm hlam :=
    ⟨hω, mem_closedBall_zero_iff.mpr hχ, abs_le.mp (hδ.trans (by linarith)), hM⟩
  obtain ⟨q, hq⟩ := Fa.cover_zone _ hzone
  have hq0 := Fm.actionAt_pos V curve (hsup tq htqI)
  have hSnn : 0 ≤ Fm.outerAt V curve tq tp - Fm.actionAt V curve tq := by
    have := hM.1
    rw [div_nonneg_iff] at this
    rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact h1
    · linarith
  have hSlt : Fm.outerAt V curve tq tp - Fm.actionAt V curve tq ≤ S₀ := by
    rw [← hout, ← hlo]; exact hS.le
  obtain ⟨b, hb⟩ := Fa.cover_box q _ ⟨hSnn, hSlt⟩ (Fm.vAt V curve ti)
    (Fm.vAt_le V curve (hsup ti htiI)) _ hq.le
  have hb' : Fm.stPointAt V curve tq tp ti ∈ ball (Fa.c q b) (Fa.ρ q b) := by
    rw [Fm.stPointAt_eq]; exact hb
  set t : OrdIdx Fm hlam Fa c ρ L0 (σ := σ) := ⟨(i, j, lowLeft, ⟨q, b⟩, bL, bR), hgL, hgR⟩ with ht
  refine ⟨t, ?_⟩
  set G := ordData Fm hlam hσ hrev Fa c ρ hρ hball L0 t with hG
  have hSpos := outerAt_sub_pos Fm V curve (hsup tq htqI) (hsup tp htpI) hlt
    (by linarith [hδ])
  have hbase := G.base_of_actual L0 i j V curve start finish h hi hj hbL
    (by have := Fm.supp_arg _ hsupp; rwa [append_castAdd_param] at this) hbR
    (hsup start hst) (hsup finish hfi) hb' hlt hSpos hrat
  exact G.terminal_subarc L0 i j V hV curve start finish h hbase

end Family

/-- For one sign and one finite family of ordinary rooms, ordinary letters cover
every subarc starting on the branch with that sign, bounded action ratio and
additive length below the bound. -/
theorem ord_cover_of_family (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) {σ : ℝ} (hσ : σ = -1 ∨ σ = 1)
    {rev : Bool} (hrev : (σ = -1 ∧ rev = false) ∨ (σ = 1 ∧ rev = true)) {S₀ : ℝ}
    (Fa : OrdFamily Fm hlam rev S₀) (hsize : OrdSize Fm hlam) :
    SubarcCover P (fun V curve start finish =>
      Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp ∧
      0 < σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)) ∧
      Fm.outerAction V curve start finish - Fm.actionLo V curve start finish < S₀ ∧
      Fm.outerAction V curve start finish ≤ 4 * Fm.actionLo V curve start finish) := by
  classical
  obtain ⟨K, hKc, hKdom, hK⟩ := Fm.phys_dom
  obtain ⟨nb, c, ρ, hρ, hball, hcov⟩ := exists_dom_ball_cover hKc Fm.dom_open hKdom
  exact SubarcCover.of_finite (ordLetter Fm hlam hσ hrev Fa c ρ hρ hball L0)
    fun V curve start finish h hc =>
      ord_letter_subarc Fm hlam hσ hrev Fa c ρ hρ hball L0 hK hcov hsize V curve start finish h
        hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

end Hilbert16.BoxKernels
