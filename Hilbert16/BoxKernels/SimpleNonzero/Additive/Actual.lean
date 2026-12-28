import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.AdditiveKernel.Field
import Hilbert16.BoxKernels.AdditiveKernel.Kernel
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.BoxKernels.PowerNozero.ShortPres
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Letter
import Hilbert16.BoxKernels.SimpleNonzero.Additive.LetterDef
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Path
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Pending.KargsActual
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Raw
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Readings
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixActual
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Damped additive letters along actual paths

At actual endpoints the letter's readings are those of the branch, its kernel
arguments are the damped additive point of the passage, and along an actual
path segment with admitted ends the mismatch vanishes by the damped additive
transfer of actual linear states.
Source: 10-terminal.tex:281–330.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

namespace NzAddData

variable {Fm : SimpleNonzeroForm N} {hlam : N.clockPower ≠ 0} (G : NzAddData Fm hlam)
variable (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)

theorem reads_letter (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane)
    (α β : ℝ)
    (hL : Fin.append (A.parameter V) (planeCoordinates (curve α)) ∈ P.region)
    (hR : Fin.append (A.parameter V) (planeCoordinates (curve β)) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates (curve α)) ∈ (L0.chart i).graph.base)
    (hdR : Fin.append (L0.param V) (planeCoordinates (curve β)) ∈ (L0.chart j).graph.base) :
    lgL L0 i (Fin.append (letterParam L0 N V) (endpointPair (curve α) (curve β))) =
        Real.log (chartAlong P V curve α).1 ∧
      zL L0 i (Fin.append (letterParam L0 N V) (endpointPair (curve α) (curve β))) =
        (chartAlong P V curve α).2 ∧
      lgR L0 j (Fin.append (letterParam L0 N V) (endpointPair (curve α) (curve β))) =
        Real.log (chartAlong P V curve β).1 ∧
      zR L0 j (Fin.append (letterParam L0 N V) (endpointPair (curve α) (curve β))) =
        (chartAlong P V curve β).2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lgL; rw [rdClockL_letter L0 N V i _ _ hV hL hdL]; rfl
  · unfold zL; rw [rdStateL_letter L0 N V i _ _ hV hL hdL]; rfl
  · unfold lgR; rw [rdClockR_letter L0 N V j _ _ hV hR hdR]; rfl
  · unfold zR; rw [rdStateR_letter L0 N V j _ _ hV hR hdR]; rfl

theorem argL_actual (V : PolynomialVectorField) (hV : V.DegreeLE d) (curve : ℝ → Plane)
    (α β : ℝ)
    (hL : Fin.append (A.parameter V) (planeCoordinates (curve α)) ∈ P.region)
    (hR : Fin.append (A.parameter V) (planeCoordinates (curve β)) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates (curve α)) ∈ (L0.chart i).graph.base)
    (hdR : Fin.append (L0.param V) (planeCoordinates (curve β)) ∈ (L0.chart j).graph.base) :
    argL L0 i (Fin.append (letterParam L0 N V) (endpointPair (curve α) (curve β))) =
        boxArg N (A.parameter V) (chartAlong P V curve α) ∧
      argR L0 j (Fin.append (letterParam L0 N V) (endpointPair (curve α) (curve β))) =
        boxArg N (A.parameter V) (chartAlong P V curve β) := by
  obtain ⟨h1, h2, h3, h4⟩ := reads_letter L0 i j V hV curve α β hL hR hdL hdR
  constructor
  · unfold argL
    rw [rdC_letter, rdO_letter, h1, h2, ← zArgAt_eq_lg]
    exact zArgAt_actual _ _ (P.positive_clock _ hL)
  · unfold argR
    rw [rdC_letter, rdO_letter, h3, h4, ← zArgAt_eq_lg]
    exact zArgAt_actual _ _ (P.positive_clock _ hR)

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
  obtain ⟨hk, hph⟩ := nzKargs_actual Fm G.hσ V γ (hsup tq hq) (hsup tp hp) (hsup ti hi) sq sp
  have hkargs : G.kargs L0 i j xl = Fm.addPointAt V γ tq tp ti := by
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
  have hhi : G.actHi L0 i j xl = Fm.actionAt V γ tp := by
    rw [← hph]
    unfold actHi
    rw [rdB_letter, rdC_letter, rdO_letter, r1, r2, r3, r4, htp]
    cases G.lowLeft <;> rfl
  have hQ : G.outerVal L0 i j xl = Fm.outerAt V γ tq tp := by
    have e1 : addOuter (G.kargs L0 i j xl) = G.outerVal L0 i j xl := by
      unfold kargs nzKargs
      exact (addPoint_blocks _ _ _ _ _ _).2.1
    have e2 : addOuter (Fm.addPointAt V γ tq tp ti) = Fm.outerAt V γ tq tp :=
      (addPoint_blocks _ _ _ _ _ _).2.1
    rw [← e1, hkargs, e2]
  have hdom : Fm.addPointAt V γ tq tp ti ∈ G.M.domain := by
    rw [← hkargs]; exact hb.2
  -- the inner action is the smaller one
  have hlt : Fm.actionAt V γ tq < Fm.actionAt V γ tp := by
    have hrat : |G.outerVal L0 i j xl / G.actHi L0 i j xl - 1| < 1 / 2 := hb.1.2
    rw [hQ, hhi] at hrat
    have hp0 := Fm.actionAt_pos V γ (hsup tp hp)
    have h4 := hdom.2.1
    have e1 : addInner (s := (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0).slow.count)
        (p := N.factor.ordinaryCount) (Fm.addPointAt V γ tq tp ti) = Fm.actionAt V γ tq :=
      (addPoint_blocks _ _ _ _ _ _).1
    have e2 : addOuter (s := (nonzeroAddSpec Fm hlam G.σ G.hσ G.ω0 G.hω0).slow.count)
        (p := N.factor.ordinaryCount) (Fm.addPointAt V γ tq tp ti) = Fm.outerAt V γ tq tp :=
      (addPoint_blocks _ _ _ _ _ _).2.1
    have h4' : 4 * Fm.actionAt V γ tq < Fm.outerAt V γ tq tp := by
      rw [← e1, ← e2]; exact h4
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, div_lt_iff₀ hp0] at hrat
    linarith [hrat.2]
  have hdir : (G.σ = -1 ∧ ti = tq ∧ tO = tp) ∨ (G.σ = 1 ∧ ti = tp ∧ tO = tq) := by
    rw [htq, htp, hti, hto]
    rcases G.dir with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; refine ⟨h1, ?_, ?_⟩ <;> rw [h2] <;> cases G.lowLeft <;> rfl
    · right; refine ⟨h1, ?_, ?_⟩ <;> rw [h2] <;> cases G.lowLeft <;> rfl
  have htr := nz_additive_transfer Fm hlam G.M V hV γ α β hγ hsup hq hp hdir hlt
    (G.sigAt_of_sign V γ sq) hdom
  show G.output L0 i j xl - G.M.solution (G.kargs L0 i j xl) 1 = 0
  rw [hkargs, htr, hout, sub_self]

end NzAddData

end Hilbert16.BoxKernels
