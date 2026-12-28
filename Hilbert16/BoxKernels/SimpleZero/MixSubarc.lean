import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.DampedMixed.StateDeriv
import Hilbert16.BoxKernels.Pending.LiteralChartRegular
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.SimpleZero.MixActual
import Hilbert16.BoxKernels.SimpleZero.MixLetter
import Hilbert16.BoxKernels.SimpleZero.MixRaw
import Hilbert16.BoxKernels.SimpleZero.MixedPath
import Hilbert16.BoxKernels.SimpleZero.MixedSpec
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-!
# Actual subarcs represented by damped mixed letters

The clock and the profiles do not read the chart state, so the kernel
arguments depend on the state of an endpoint only through the input state.
Moving the right endpoint along the chart direction that fixes its clock
changes the mismatch at the rate `ψ_z` (input at the left) or
`-T'(v) ψ_z` (input at the right), which is nonzero in both cases.
Source: 10-terminal.tex:220–252, 764–844.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set Filter Metric
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

section Readings

variable (Fm : SimpleZeroForm N)

theorem zArgLg_ord (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (lg z z' : ℝ) :
    argOrd (zArgLg N C O lg z) = argOrd (zArgLg N C O lg z') := by
  funext l; simp [argOrd, zArgLg, mkArg]

theorem zArgLg_prof (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (lg z z' : ℝ) :
    argProf (zArgLg N C O lg z) = argProf (zArgLg N C O lg z') := by
  funext l; simp [argProf, zArgLg, mkArg]

theorem ratio_state (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (lg z z' : ℝ) :
    Fm.pot (zArgLg N C O lg z) / Fm.bbar (zArgLg N C O lg z) =
      Fm.pot (zArgLg N C O lg z') / Fm.bbar (zArgLg N C O lg z') := by
  rw [Fm.pot_ord_prof _ _ (zArgLg_ord C O lg z z') (zArgLg_prof C O lg z z'),
    Fm.bbar_prof _ _ (zArgLg_ord C O lg z z') (zArgLg_prof C O lg z z')]

theorem zArgLg_update (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (lg z z' : ℝ) :
    zArgLg N C O lg z' = Function.update (zArgLg N C O lg z) (Fin.last _) z' := by
  funext idx
  by_cases h : idx = Fin.last _
  · subst h
    have hl : (Fin.last (N.factor.ordinaryCount + N.profiles.count) :
        Fin (N.factor.ordinaryCount + N.profiles.count + 1)) =
        Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1) := rfl
    rw [Function.update_self, hl]
    simp [zArgLg, mkArg]
  · rw [Function.update_of_ne h]
    obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.mpr h
    subst hm
    have : (Fin.castSucc m : Fin (N.factor.ordinaryCount + N.profiles.count + 1)) =
        Fin.castAdd 1 m := rfl
    rw [this]
    simp [zArgLg, mkArg]

theorem zArgLg_last (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (lg z : ℝ) :
    zArgLg N C O lg z (Fin.last _) = z := by
  have hl : (Fin.last (N.factor.ordinaryCount + N.profiles.count) :
      Fin (N.factor.ordinaryCount + N.profiles.count + 1)) =
      Fin.natAdd (N.factor.ordinaryCount + N.profiles.count) (0 : Fin 1) := rfl
  rw [hl]; simp [zArgLg, mkArg]

/-- The linear state has nonzero state derivative at a reading point. -/
theorem lin_state_deriv (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount) (lg z : ℝ)
    (hz : zArgLg N C O lg z ∈ Fm.dom) :
    HasDerivAt (fun ζ => Fm.lin (zArgLg N C O lg ζ))
      (deriv (fun ζ => Fm.lin (Function.update (zArgLg N C O lg z) (Fin.last _) ζ)) z) z ∧
      deriv (fun ζ => Fm.lin (Function.update (zArgLg N C O lg z) (Fin.last _) ζ)) z ≠ 0 := by
  have hne := Fm.lin_regular _ hz
  rw [zArgLg_last] at hne
  have hfun : (fun ζ => Fm.lin (zArgLg N C O lg ζ)) =
      fun ζ => Fm.lin (Function.update (zArgLg N C O lg z) (Fin.last _) ζ) := by
    funext ζ; rw [zArgLg_update C O lg z ζ]
  have han : AnalyticAt ℝ (fun ζ => Fm.lin (Function.update (zArgLg N C O lg z) (Fin.last _) ζ)) z := by
    have hup : AnalyticAt ℝ (fun ζ : ℝ => Function.update (zArgLg N C O lg z) (Fin.last _) ζ) z := by
      refine AnalyticAt.pi fun idx => ?_
      by_cases h : idx = Fin.last _
      · subst h; simp only [Function.update_self]; exact analyticAt_id
      · simp only [Function.update_of_ne h]; exact analyticAt_const
    have hmem : Function.update (zArgLg N C O lg z) (Fin.last _) z ∈ Fm.dom := by
      rw [← zArgLg_update]; exact hz
    exact (Fm.lin_analytic _ hmem).comp hup
  rw [hfun]
  exact ⟨han.differentiableAt.hasDerivAt, hne⟩

end Readings

namespace MixData

variable {Fm : SimpleZeroForm N} (G : MixData Fm)

theorem kargRaw_out (B : ℝ) (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount)
    (lgI zI lgO zO zO' : ℝ) : G.kargRaw B C O lgI zI lgO zO = G.kargRaw B C O lgI zI lgO zO' := by
  unfold kargRaw thetaLg yLg
  rw [ratio_state Fm C O lgO zO zO']

theorem kargRaw_in (B : ℝ) (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount)
    (lgI zI zI' lgO zO : ℝ) :
    G.kargRaw B C O lgI zI' lgO zO =
      withInput (S := simpleZeroSpec Fm G.κ G.ω0 G.hω0) (G.kargRaw B C O lgI zI lgO zO)
        (Fm.lin (zArgLg N C O lgI zI')) := by
  set X := G.kargRaw B C O lgI zI lgO zO with hX
  apply (mixedEquiv N.profiles.count N.profiles.count N.factor.ordinaryCount).injective
  have hR := withInput_apply (S := simpleZeroSpec Fm G.κ G.ω0 G.hω0) X (Fm.lin (zArgLg N C O lgI zI'))
  refine Eq.trans ?_ hR.symm
  have hL := zeroMixedPoint_length N G.κ
    (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI)))
    (B * G.s0 * Fm.bbar (zArgLg N C O lgI zI) *
      (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI))))
    (yLg Fm C lgI (zArgLg N C O lgI zI)) (yLg Fm C lgO (zArgLg N C O lgO zO))
    (Fm.lin (zArgLg N C O lgI zI)) O
  have hW := zeroMixedPoint_slope N G.κ
    (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI)))
    (B * G.s0 * Fm.bbar (zArgLg N C O lgI zI) *
      (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI))))
    (yLg Fm C lgI (zArgLg N C O lgI zI)) (yLg Fm C lgO (zArgLg N C O lgO zO))
    (Fm.lin (zArgLg N C O lgI zI)) O
  have hE := zeroMixedPoint_left N G.κ
    (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI)))
    (B * G.s0 * Fm.bbar (zArgLg N C O lgI zI) *
      (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI))))
    (yLg Fm C lgI (zArgLg N C O lgI zI)) (yLg Fm C lgO (zArgLg N C O lgO zO))
    (Fm.lin (zArgLg N C O lgI zI)) O
  have hH := zeroMixedPoint_right N G.κ
    (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI)))
    (B * G.s0 * Fm.bbar (zArgLg N C O lgI zI) *
      (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI))))
    (yLg Fm C lgI (zArgLg N C O lgI zI)) (yLg Fm C lgO (zArgLg N C O lgO zO))
    (Fm.lin (zArgLg N C O lgI zI)) O
  have hO := zeroMixedPoint_param N G.κ
    (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI)))
    (B * G.s0 * Fm.bbar (zArgLg N C O lgI zI) *
      (G.κ * (thetaLg Fm lgO (zArgLg N C O lgO zO) - thetaLg Fm lgI (zArgLg N C O lgI zI))))
    (yLg Fm C lgI (zArgLg N C O lgI zI)) (yLg Fm C lgO (zArgLg N C O lgO zO))
    (Fm.lin (zArgLg N C O lgI zI)) O
  have hratio := ratio_state Fm C O lgI zI' zI
  have hbb := Fm.bbar_prof _ _ (zArgLg_ord C O lgI zI' zI) (zArgLg_prof C O lgI zI' zI)
  unfold kargRaw
  rw [zeroMixedPoint_apply]
  have e1 : thetaLg Fm lgI (zArgLg N C O lgI zI') = thetaLg Fm lgI (zArgLg N C O lgI zI) := by
    unfold thetaLg; rw [hratio]
  have e2 : yLg Fm C lgI (zArgLg N C O lgI zI') = yLg Fm C lgI (zArgLg N C O lgI zI) := by
    unfold yLg; rw [hratio]
  rw [e1, e2, hbb]
  exact Prod.ext hL.symm (Prod.ext hW.symm (Prod.ext hE.symm (Prod.ext hH.symm
    (Prod.ext rfl hO.symm))))

end MixData

theorem withInput_analytic {S : MixedSpec} (x : MixedPoint S) (y : ℝ) :
    AnalyticAt ℝ (withInput x) y := by
  unfold withInput
  refine ((mixedEquiv _ _ _).symm.toContinuousLinearMap.analyticAt _).comp ?_
  exact analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod
    (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))))

theorem zArgLg_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Space N.profiles.count} {O : Space N.factor.ordinaryCount} {lg z : X → ℝ} {x : X}
    (hlg : AnalyticAt ℝ lg x) (hz : AnalyticAt ℝ z x) :
    AnalyticAt ℝ (fun x => zArgLg N C O (lg x) (z x)) x := by
  refine AnalyticAt.pi fun idx => ?_
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun l => ?_) (fun jj => ?_) m
    · simp only [zArgLg, mkArg, Fin.append_left]; exact analyticAt_const
    · simp only [zArgLg, mkArg, Fin.append_left, Fin.append_right]
      exact analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul hlg))
  · simp only [zArgLg, mkArg, Fin.append_right]; exact hz

namespace MixData

variable {Fm : SimpleZeroForm N} (G : MixData Fm)

theorem kargRaw_analytic {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : ℝ) (C : Space N.profiles.count) (O : Space N.factor.ordinaryCount)
    {lgI zI lgO zO : X → ℝ} {x : X}
    (hlgI : AnalyticAt ℝ lgI x) (hzI : AnalyticAt ℝ zI x) (hlgO : AnalyticAt ℝ lgO x)
    (hzO : AnalyticAt ℝ zO x)
    (hdI : zArgLg N C O (lgI x) (zI x) ∈ Fm.dom) (hdO : zArgLg N C O (lgO x) (zO x) ∈ Fm.dom) :
    AnalyticAt ℝ (fun x => G.kargRaw B C O (lgI x) (zI x) (lgO x) (zO x)) x := by
  have haI := zArgLg_analytic (C := C) (O := O) hlgI hzI
  have haO := zArgLg_analytic (C := C) (O := O) hlgO hzO
  have cI : ∀ {g : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ},
      AnalyticOnNhd ℝ g Fm.dom → AnalyticAt ℝ (fun x => g (zArgLg N C O (lgI x) (zI x))) x :=
    fun hg => AnalyticAt.comp (g := _) (f := fun x => zArgLg N C O (lgI x) (zI x)) (hg _ hdI) haI
  have cO : ∀ {g : Space (N.factor.ordinaryCount + N.profiles.count + 1) → ℝ},
      AnalyticOnNhd ℝ g Fm.dom → AnalyticAt ℝ (fun x => g (zArgLg N C O (lgO x) (zO x))) x :=
    fun hg => AnalyticAt.comp (g := _) (f := fun x => zArgLg N C O (lgO x) (zO x)) (hg _ hdO) haO
  have hrI : AnalyticAt ℝ (fun x => Fm.pot (zArgLg N C O (lgI x) (zI x)) /
      Fm.bbar (zArgLg N C O (lgI x) (zI x))) x :=
    (cI Fm.pot_analytic).div (cI Fm.bbar_analytic) (Fm.bbar_ne _ hdI)
  have hrO : AnalyticAt ℝ (fun x => Fm.pot (zArgLg N C O (lgO x) (zO x)) /
      Fm.bbar (zArgLg N C O (lgO x) (zO x))) x :=
    (cO Fm.pot_analytic).div (cO Fm.bbar_analytic) (Fm.bbar_ne _ hdO)
  have hlen : AnalyticAt ℝ (fun x => G.κ * (thetaLg Fm (lgO x) (zArgLg N C O (lgO x) (zO x)) -
      thetaLg Fm (lgI x) (zArgLg N C O (lgI x) (zI x)))) x :=
    analyticAt_const.mul ((hlgO.add hrO).sub (hlgI.add hrI))
  have hy : ∀ (lg : X → ℝ) (zz : X → ℝ), AnalyticAt ℝ lg x →
      AnalyticAt ℝ (fun x => Fm.pot (zArgLg N C O (lg x) (zz x)) /
        Fm.bbar (zArgLg N C O (lg x) (zz x))) x →
      ∀ jj, AnalyticAt ℝ (fun x => yLg Fm C (lg x) (zArgLg N C O (lg x) (zz x)) jj) x :=
    fun lg zz hlg hr jj => (analyticAt_const.mul (analyticAt_rexp.comp
      (analyticAt_const.mul hlg))).mul (analyticAt_rexp.comp (analyticAt_const.mul hr))
  unfold kargRaw zeroMixedPoint
  refine ((mixedEquiv _ _ _).symm.toContinuousLinearMap.analyticAt _).comp ?_
  refine AnalyticAt.prod hlen (AnalyticAt.prod ?_ (AnalyticAt.prod ?_ (AnalyticAt.prod ?_
    (AnalyticAt.prod ?_ analyticAt_const))))
  · exact (analyticAt_const.mul (cI Fm.bbar_analytic)).mul hlen
  · refine AnalyticAt.pi fun m => ?_
    simp only [leftAmpK]
    split_ifs
    · exact hy lgI zI hlgI hrI m
    · exact analyticAt_const
  · refine AnalyticAt.pi fun m => ?_
    simp only [rightAmpK]
    split_ifs
    · exact analyticAt_const
    · exact hy lgO zO hlgO hrO m
  · exact cI Fm.lin_analytic

end MixData

end Hilbert16.BoxKernels
