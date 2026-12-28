import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Actual
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Path
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Pending.OuterPos
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Room
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Actual
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Center
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Path
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Raw
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
import Hilbert16.TerminalModels.ComplexActionField
/-!
# Ordinary letters along actual paths

Along an actual path segment with admitted ends the mismatch of an ordinary
letter vanishes by the ordinary transfer of actual linear states.
Source: 10-terminal.tex:331–349.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace NzOrdData

open NzAddData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (G : NzOrdData Fm hlam)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

/-- The sign of the branch at a point of a ball of the letter. -/
theorem sigAt_of_sign (V : PolynomialVectorField) (curve : ℝ → Plane) {s : ℝ}
    (h : 0 < G.σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V curve s))) :
    Fm.sigAt V curve s = G.σ := by
  unfold SimpleNonzeroForm.sigAt
  set b := Fm.base (boxArg N (A.parameter V) (chartAlong P V curve s))
  rcases G.hσ with h1 | h1
  · rw [h1] at h ⊢
    have hb : b < 0 := by linarith
    rw [abs_of_neg hb, div_neg, div_self hb.ne]
  · rw [h1] at h ⊢
    have hb : 0 < b := by linarith
    rw [abs_of_pos hb, div_self hb.ne']

/-- Along an actual path segment with admitted ends the mismatch vanishes. -/
theorem mismatch_path (V : PolynomialVectorField) (hV : V.DegreeLE d) (γ : ℝ → Plane) (α β : ℝ)
    (hαβ : α < β) (hγ : ∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s)
    (hreg : ∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈ P.region)
    (hb : Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β)) ∈ G.base L0 i j) :
    G.mismatch L0 i j (Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β))) = 0 := by
  set xl := Fin.append (letterParam L0 N V) (endpointPair (γ α) (γ β)) with hxl
  have hα : α ∈ Icc α β := left_mem_Icc.mpr hαβ.le
  have hβ : β ∈ Icc α β := right_mem_Icc.mpr hαβ.le
  have hpre : xl ∈ G.pre L0 i j := hb.1.1
  have hch := (chartSet_letter_iff L0 N V i j (γ α) (γ β)).mp hpre.1.1
  obtain ⟨hAL, hAR⟩ := argL_actual L0 i j V hV γ α β (hreg α hα) (hreg β hβ) hch.1 hch.2
  obtain ⟨r1, r2, r3, r4⟩ := reads_letter L0 i j V hV γ α β (hreg α hα) (hreg β hβ) hch.1 hch.2
  have hsuppα : Fin.append (A.parameter V) (planeCoordinates (γ α)) ∈ Fm.supp := by
    apply Fm.supp_dom _ (hreg α hα)
    rw [append_castAdd_param]
    have := hpre.2.1.2
    rwa [hAL] at this
  have hsup := Fm.supp_path V hV γ α β hγ hreg hsuppα
  have sL : 0 < G.σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V γ α)) := by
    have := G.signL L0 i j hpre; rwa [hAL] at this
  have sR : 0 < G.σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V γ β)) := by
    have := G.signR L0 i j hpre; rwa [hAR] at this
  set tq := if G.lowLeft then α else β with htq
  set tp := if G.lowLeft then β else α with htp
  set ti := if G.fwd then α else β with hti
  set tO := if G.fwd then β else α with hto
  have hq : tq ∈ Icc α β := by rw [htq]; split_ifs <;> assumption
  have hp : tp ∈ Icc α β := by rw [htp]; split_ifs <;> assumption
  have hi : ti ∈ Icc α β := by rw [hti]; split_ifs <;> assumption
  have sq : 0 < G.σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V γ tq)) := by
    rw [htq]; split_ifs <;> assumption
  have sp : 0 < G.σ * Fm.base (boxArg N (A.parameter V) (chartAlong P V γ tp)) := by
    rw [htp]; split_ifs <;> assumption
  obtain ⟨hk, hql, hph⟩ := stKargs_actual Fm G.hσ V γ (hsup tq hq) (hsup tp hp) (hsup ti hi) sq sp
  have hkargs : G.kargs L0 i j xl = Fm.stPointAt V γ tq tp ti := by
    rw [← hk]
    unfold kargs
    rw [rdB_letter, rdC_letter, rdO_letter, r1, r2, r3, r4, htq, htp, hti]
    cases G.lowLeft <;> cases G.fwd <;> rfl
  have hout : G.output L0 i j xl = Fm.vAt V γ tO := by
    unfold output
    rw [hto]
    cases G.fwd
    · simp only [Bool.false_eq_true, ite_false]; rw [hAL]; rfl
    · simp only [ite_true]; rw [hAR]; rfl
  have hlo : G.actLo L0 i j xl = Fm.actionAt V γ tq := by
    rw [← hql]
    unfold actLo
    rw [rdB_letter, rdC_letter, rdO_letter, r1, r2, r3, r4, htq]
    cases G.lowLeft <;> rfl
  have hhi : G.actHi L0 i j xl = Fm.actionAt V γ tp := by
    rw [← hph]
    unfold actHi
    rw [rdB_letter, rdC_letter, rdO_letter, r1, r2, r3, r4, htp]
    cases G.lowLeft <;> rfl
  have hdom : Fm.stPointAt V γ tq tp ti ∈ G.M.domain := by
    rw [← hkargs]; exact G.closedBall₀ (ball_subset_closedBall hb.2)
  have hlt : Fm.actionAt V γ tq < Fm.actionAt V γ tp := by
    have := hb.1.2.2.1
    rwa [hlo, hhi] at this
  have hdir : (G.σ = -1 ∧ G.rev = false ∧ ti = tq ∧ tO = tp) ∨
      (G.σ = 1 ∧ G.rev = true ∧ ti = tp ∧ tO = tq) := by
    rw [htq, htp, hti, hto]
    rcases G.dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      have hr : G.rev = false := by
        rcases G.hrev with ⟨-, h⟩ | ⟨h', -⟩
        · exact h
        · rw [h1] at h'; norm_num at h'
      refine ⟨h1, hr, ?_, ?_⟩ <;> rw [h2] <;> cases G.lowLeft <;> rfl
    · right
      have hr : G.rev = true := by
        rcases G.hrev with ⟨h', -⟩ | ⟨-, h⟩
        · rw [h1] at h'; norm_num at h'
        · exact h
      refine ⟨h1, hr, ?_, ?_⟩ <;> rw [h2] <;> cases G.lowLeft <;> rfl
  have hdom' := hdom
  rw [Fm.stPointAt_eq] at hdom'
  obtain ⟨-, hδ, -⟩ := G.M.mem_nz hdom'
  have hSpos := outerAt_sub_pos Fm V γ (hsup tq hq) (hsup tp hp) hlt (by linarith)
  have htr := nz_ord_transfer Fm hlam G.M V hV γ α β hγ hsup hq hp hdir hlt
    (G.sigAt_of_sign V γ sq) hSpos hdom
  show G.output L0 i j xl - G.M.sol (G.kargs L0 i j xl) 1 = 0
  rw [hkargs, htr, hout, sub_self]

end NzOrdData

end Hilbert16.BoxKernels
